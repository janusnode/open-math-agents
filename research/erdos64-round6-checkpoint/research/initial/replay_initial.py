"""Replay the new initial patch and its expanded statement audit.

Use only the independently fresh, source-bound immutable bridge replay and
Mathlib as dependencies. Rebuild ThetaTwoCoverage and both owned modules.
"""
from pathlib import Path
import datetime, hashlib, json, os, subprocess, time

r=Path(__file__).resolve().parent; repo=r.parents[2]
bridge_path=r.parent/'full-turns/BRIDGE-REPLAY.json'
bridge=json.loads(bridge_path.read_text()); assert bridge['success']
assert bridge['formal_conjectures']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert bridge['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474'
needed={'ThetaPublic','ThetaSixNoFourth','FullTurnPatchBridge',
        'FullTurnContactIntervals','FullTurnCoverageBridge','FullTurnWitnesses'}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
dep=Path(bridge['fresh_directory']); records={c['module']:c for c in bridge['checks']}
for name in needed:
    rec=records[name]; assert rec['exit_code']==0
    source=Path(rec['original_source'])
    assert sha(source)==rec['original_sha256']
    assert (dep/(name+'.olean')).is_file()
fresh=r/('fresh-replay-'+datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ'))
fresh.mkdir()
base=bridge['LEAN_PATH'].split(os.pathsep)[1:]
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(fresh),str(dep),*base]))
lean=repo.parent/'.oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin/lean'
report={'dependency_replay_sha256':sha(bridge_path),'dependency_replay':str(bridge_path),
        'fresh_directory':str(fresh),'strict':True,'lean_version':bridge['lean_version'],
        'formal_conjectures':bridge['formal_conjectures'],'mathlib':bridge['mathlib'],
        'dependency_modules':{n:records[n] for n in sorted(needed)},'checks':[]}
sources=[r.parent/'theta2/ThetaTwoCoverage.lean',r/'InitialThetaTwoPatch.lean',r/'InitialThetaTwoStatementAudit.lean']
for original in sources:
    src=fresh/original.name; src.write_bytes(original.read_bytes()); before=sha(src)
    log=src.with_suffix('.log'); start=time.monotonic()
    p=subprocess.run([str(lean),'-DwarningAsError=true','-R',str(fresh),'-o',str(src.with_suffix('.olean')),str(src)],
        cwd=repo/'.oma/formal-conjectures',env=env,text=True,capture_output=True,timeout=180)
    log.write_text(p.stdout+p.stderr); assert before==sha(original)==sha(src)
    rec={'module':src.stem,'source_sha256':before,'exit_code':p.returncode,
         'seconds':time.monotonic()-start,'log':str(log),'log_sha256':sha(log)}
    report['checks'].append(rec); print(json.dumps(rec),flush=True)
    if p.returncode:
        print(log.read_text()[-12000:],flush=True); break
report['success']=len(report['checks'])==3 and all(c['exit_code']==0 for c in report['checks'])
(r/'INITIAL-REPLAY.json').write_text(json.dumps(report,indent=2)+'\n')
raise SystemExit(0 if report['success'] else 1)
