from pathlib import Path
import os, subprocess, json, time
r=Path(__file__).resolve().parent; repo=r.parents[2]
b=json.loads((r.parent/'initial-patch/DEPENDENCY-REPLAY.json').read_text())
paths=[str(r),str(r.parent/'search-audit'),*b['LEAN_PATH'].split(os.pathsep)]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(paths))
lean=repo.parent/'.oma-tools/elan-home/toolchains/leanprover--lean4---v4.33.1/bin/lean'
src=r/'FullTurnRawPatchBridge.lean'; start=time.monotonic()
p=subprocess.run([str(lean),'-DwarningAsError=true','-R',str(r),'-o',str(src.with_suffix('.olean')),str(src)],cwd=repo/'.oma/formal-conjectures',env=env,text=True,capture_output=True,timeout=180)
src.with_suffix('.log').write_text(p.stdout+p.stderr)
print(p.stdout+p.stderr)
print(json.dumps({'exit_code':p.returncode,'seconds':time.monotonic()-start}))
raise SystemExit(p.returncode)
