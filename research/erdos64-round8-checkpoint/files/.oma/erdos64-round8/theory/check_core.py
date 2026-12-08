from pathlib import Path
import hashlib,json,os,subprocess,time,sys
HERE=Path(__file__).resolve().parent
WORK=Path('$WORKSPACE')
FORMAL=WORK/'open-math-agents/.oma/formal-conjectures'
LEAN=WORK/'.oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin/lean'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
manifest=json.loads((HERE/'SOURCE-MANIFEST.json').read_text())
assert 'version 4.33.1,' in subprocess.check_output([str(LEAN),'--version'],text=True)
assert subprocess.check_output(['git','-C',str(FORMAL),'rev-parse','HEAD'],text=True).strip()=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert subprocess.check_output(['git','-C',str(FORMAL/'.lake/packages/mathlib'),'rev-parse','HEAD'],text=True).strip()=='0df444a360eaa60ab8c11dca51a86af692955474'
build=HERE/'build';build.mkdir(exist_ok=True)
libraries=sorted((FORMAL/'.lake/packages').glob('*/.lake/build/lib/lean'))
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[build,*libraries,FORMAL/'.lake/build/lib/lean',LEAN.parent.parent/'lib/lean'])))
records=[]
for n in manifest['core_order']:
 source=HERE/'lean'/(n+'.lean');out=build/(n+'.olean');logpath=build/(n+'.log');stamp=build/(n+'.check.json')
 deps=[sha(build/(x+'.olean')) for x in next(x for x in manifest['modules'] if x['module']==n)['imports'] if x!='Mathlib']
 key=dict(source_sha256=sha(source),dependency_output_sha256=deps)
 old=json.loads(stamp.read_text()) if stamp.exists() else {}
 if old.get('exit_code')==0 and all(old.get(k)==v for k,v in key.items()) and out.exists() and old.get('output_sha256')==sha(out):
  records.append(old);print(json.dumps({'module':n,'status':'reused matching strict receipt','seconds':old['seconds']}),flush=True);continue
 out.unlink(missing_ok=True);start=time.monotonic()
 try:
  run=subprocess.run([str(LEAN),'-DwarningAsError=true','-R',str(HERE/'lean'),'-o',str(out),str(source)],cwd=FORMAL,env=env,text=True,capture_output=True,timeout=1200)
  log=run.stdout+run.stderr;code=run.returncode;status='passed' if code==0 else 'failed'
 except subprocess.TimeoutExpired as e:
  log=''.join(x.decode(errors='replace') if isinstance(x,bytes) else x or '' for x in [e.stdout,e.stderr]);code=None;status='timeout'
 logpath.write_text(log)
 rec=dict(module=n,status=status,exit_code=code,seconds=time.monotonic()-start,**key,log_sha256=sha(logpath),output_sha256=sha(out) if code==0 else None)
 stamp.write_text(json.dumps(rec,indent=2)+'\n');records.append(rec)
 (HERE/'CORE-CHECK-RECEIPTS.json').write_text(json.dumps({'status':'running' if code==0 else status,'modules':records},indent=2)+'\n')
 print(json.dumps(rec),flush=True)
 if code!=0:
  print(log,flush=True);sys.exit(1)
(HERE/'CORE-CHECK-RECEIPTS.json').write_text(json.dumps({'status':'all minimized core modules strictly passed','modules':records},indent=2)+'\n')
print('All minimized core modules passed strict Lean checks.',flush=True)
