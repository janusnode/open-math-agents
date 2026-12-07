from pathlib import Path
import datetime,hashlib,json,os,subprocess,time
r=Path(__file__).resolve().parent;repo=r.parents[2]
initial=json.loads((r.parent/'initial-patch/INITIAL-REPLAY.json').read_text());assert initial['success']
dep=r.parent/'initial-patch/DEPENDENCY-REPLAY.json';bridge=json.loads(dep.read_text());assert bridge['success']
fresh=r/('fresh-replay-'+datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ'));fresh.mkdir()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
src=fresh/'InitialThetaTwoEnumeration.lean';src.write_bytes((r/src.name).read_bytes());before=sha(src)
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(fresh),initial['fresh_directory'],*bridge['LEAN_PATH'].split(os.pathsep)]))
lean=repo.parent/'.oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin/lean';log=src.with_suffix('.log');t=time.monotonic()
p=subprocess.run([str(lean),'-DwarningAsError=true','-R',str(fresh),'-o',str(src.with_suffix('.olean')),str(src)],cwd=repo/'.oma/formal-conjectures',env=env,text=True,capture_output=True,timeout=180)
log.write_text(p.stdout+p.stderr);(r/log.name).write_bytes(log.read_bytes());assert before==sha(src)==sha(r/src.name)
report={'strict':True,'success':p.returncode==0,'fresh_directory':str(fresh),'source_sha256':before,
        'exit_code':p.returncode,'seconds':time.monotonic()-t,'log_sha256':sha(log),
        'lean_version':initial['lean_version'],'formal_conjectures':initial['formal_conjectures'],
        'mathlib':initial['mathlib'],'initial_replay_sha256':sha(r.parent/'initial-patch/INITIAL-REPLAY.json'),
        'bridge_replay_sha256':sha(dep)}
(r/'INITIAL-ENUMERATION-REPLAY.json').write_text(json.dumps(report,indent=2)+'\n')
print(p.stdout+p.stderr);print(json.dumps(report));raise SystemExit(p.returncode)
