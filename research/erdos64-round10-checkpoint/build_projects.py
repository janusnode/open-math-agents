"""Replay a selected native project from the immutable source packet."""
from pathlib import Path
import argparse,hashlib,json,os,subprocess,time

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--project',required=True);p.add_argument('--formal-conjectures',required=True,type=Path);p.add_argument('--lean',required=True,type=Path);p.add_argument('--output',required=True,type=Path);p.add_argument('--git',default='git');p.add_argument('--timeout',type=int,default=1800);p.add_argument('--allow-unchecked',action='store_true');p.add_argument('--verify-only',action='store_true');a=p.parse_args()
 root=Path(__file__).resolve().parent;fc=a.formal_conjectures.resolve();lean=a.lean.resolve();out=a.output.resolve();assert root not in [out,*out.parents],'Output must be outside immutable packet'
 pin={'formal_conjectures':'9097e2f90e66d2f6244209cb1c07f7120d17ec53','mathlib':'0df444a360eaa60ab8c11dca51a86af692955474'}
 for path,expected in [(fc,pin['formal_conjectures']),(fc/'.lake/packages/mathlib',pin['mathlib'])]:assert subprocess.check_output([a.git,'-C',str(path),'rev-parse','HEAD'],text=True).strip()==expected
 version=subprocess.check_output([str(lean),'--version'],text=True);assert 'version 4.33.1,' in version
 prefix=Path(subprocess.check_output([str(lean),'--print-prefix'],text=True).strip());projects=json.loads((root/'PROJECTS.json').read_text())['projects'];project=next(x for x in projects if x['name']==a.project)
 assert a.allow_unchecked or project['status']=='all source-bound modules passed','Project is explicitly unfinished; inspect it before opting in'
 assert project['modules'],'No project source closure present'
 if a.verify_only:
  for row in project['modules']:assert hashlib.sha256((root/row['source']).read_bytes()).hexdigest()==row['sha256']
  print('Pinned toolchain and exact source closure verified; no Lean proof was recompiled.');return
 assert os.environ.get('OMA_NO_LOCAL_CHECKS','0')=='0','Local Lean checking disabled by environment'
 out.mkdir(parents=True,exist_ok=True);assert not list(out.glob('*.olean')),'Use fresh output'
 paths=[out,*sorted((fc/'.lake/packages').glob('*/.lake/build/lib/lean')),fc/'.lake/build/lib/lean',prefix/'lib/lean'];env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)));records=[]
 sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
 for i,row in enumerate(project['modules']):
  src=root/row['source'];assert sha(src)==row['sha256'];name=row['module'];log=out/(name+'.log');target=out/(name+'.olean');start=time.monotonic()
  with log.open('wb') as h:proc=subprocess.run([str(lean),'-DwarningAsError=true','-R',str(src.parent),'-o',str(target),str(src)],cwd=fc,env=env,stdout=h,stderr=subprocess.STDOUT,timeout=a.timeout)
  record={'module':name,'source_sha256':row['sha256'],'exit_code':proc.returncode,'seconds':time.monotonic()-start,'log_sha256':sha(log),'output_sha256':sha(target) if proc.returncode==0 else None};records.append(record);(out/'REPLAY.json').write_text(json.dumps({'project':a.project,'records':records,'complete':len(records)==len(project['modules']) and proc.returncode==0},indent=2)+'\n');print(f'{i+1}/{len(project["modules"])} {name}: '+('PASS' if proc.returncode==0 else 'FAIL'),flush=True)
  if proc.returncode:raise SystemExit(proc.returncode)
 print('Source replay complete. Site acceptance is a separate recorded result.')
if __name__=='__main__':main()
