from pathlib import Path
import hashlib,json,os,subprocess,time,sys
HERE=Path(__file__).resolve().parent
WORK=Path('$WORKSPACE')
FORMAL=WORK/'open-math-agents/.oma/formal-conjectures'
LEAN=WORK/'.oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin/lean'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
build=HERE/'build';build.mkdir(exist_ok=True)
libraries=sorted((FORMAL/'.lake/packages').glob('*/.lake/build/lib/lean'))
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[build,*libraries,FORMAL/'.lake/build/lib/lean',LEAN.parent.parent/'lib/lean'])))
records=[]
for n in ['R8GenericTheory','R8CoreAudit']:
 source=HERE/(n+'.lean');out=build/(n+'.olean');logpath=build/(n+'.log');out.unlink(missing_ok=True);start=time.monotonic()
 try:
  run=subprocess.run([str(LEAN),'-DwarningAsError=true','-R',str(HERE),'-o',str(out),str(source)],cwd=FORMAL,env=env,text=True,capture_output=True,timeout=1200)
  log=run.stdout+run.stderr;code=run.returncode;status='passed' if code==0 else 'failed'
 except subprocess.TimeoutExpired as e:
  log=''.join(x.decode(errors='replace') if isinstance(x,bytes) else x or '' for x in [e.stdout,e.stderr]);code=None;status='timeout'
 logpath.write_text(log)
 rec=dict(module=n,status=status,exit_code=code,seconds=time.monotonic()-start,source_bytes=source.stat().st_size,source_sha256=sha(source),log_sha256=sha(logpath),output_sha256=sha(out) if code==0 else None)
 records.append(rec);(HERE/'FLAT-CHECK-RECEIPTS.json').write_text(json.dumps({'status':status,'modules':records},indent=2)+'\n');print(json.dumps(rec),flush=True)
 if code!=0:print(log,flush=True);sys.exit(1)
print('Flat generic theory and axioms/type audit strictly passed.',flush=True)
