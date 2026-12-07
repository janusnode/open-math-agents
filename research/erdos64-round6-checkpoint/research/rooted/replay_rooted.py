"""Fresh owned outputs against the fixed independently rebuilt bridge."""
from pathlib import Path
import datetime, hashlib, json, os, subprocess, time
r=Path(__file__).resolve().parent; repo=r.parents[2]
dep_path=r.parent/'initial-patch/DEPENDENCY-REPLAY.json'
b=json.loads(dep_path.read_text()); assert b['success']
fresh=r/('fresh-replay-'+datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ')); fresh.mkdir()
base=b['LEAN_PATH'].split(os.pathsep); env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(fresh),*base]))
lean=repo.parent/'.oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin/lean'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report={'strict':True,'dependency_replay_sha256':sha(dep_path),'dependency_replay':str(dep_path),
        'fresh_directory':str(fresh),'lean_version':b['lean_version'],
        'formal_conjectures':b['formal_conjectures'],'mathlib':b['mathlib'],'checks':[]}
for name in ['FullTurnRootedPatterns','FullTurnRootedStatementAudit']:
    src=fresh/(name+'.lean'); src.write_bytes((r/src.name).read_bytes()); before=sha(src)
    start=time.monotonic(); log=src.with_suffix('.log')
    p=subprocess.run([str(lean),'-DwarningAsError=true','-R',str(fresh),'-o',str(src.with_suffix('.olean')),str(src)],cwd=repo/'.oma/formal-conjectures',env=env,text=True,capture_output=True,timeout=180)
    log.write_text(p.stdout+p.stderr); assert sha(src)==before==sha(r/src.name)
    (r/log.name).write_bytes(log.read_bytes())
    rec={'module':name,'source_sha256':before,'exit_code':p.returncode,'seconds':time.monotonic()-start,
         'log':str(log),'log_sha256':sha(log)}; report['checks'].append(rec); print(json.dumps(rec),flush=True)
    if p.returncode:
        print(log.read_text()[-12000:],flush=True); break
report['success']=len(report['checks'])==2 and all(x['exit_code']==0 for x in report['checks'])
(r/'ROOTED-REPLAY.json').write_text(json.dumps(report,indent=2)+'\n')
raise SystemExit(0 if report['success'] else 1)
