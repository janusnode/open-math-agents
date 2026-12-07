"""Fresh Mathlib-only rebuild, followed by expanded-statement/axiom audit."""
from pathlib import Path
import hashlib, json, os, subprocess, time

here = Path(__file__).resolve().parent
repo = here.parents[2]
formal = repo / '.oma/formal-conjectures'
subprocess.run(['python3', str(here / 'bundle.py')], check=True)
fresh = here / ('fresh-replay-' + time.strftime('%Y%m%d-%H%M%S'))
fresh.mkdir()
base = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=formal, text=True).strip()
env = dict(os.environ, LEAN_PATH=str(fresh)+os.pathsep+base)
report = {'freshDirectory': str(fresh), 'leanVersion': subprocess.check_output(['lean','--version'], cwd=formal, env=env, text=True).strip(), 'checks': []}
for name in ['ThetaThreePublic', 'ThetaThreeStatementAudit']:
    source = here / (name+'.lean')
    log = fresh / (name+'.log')
    start = time.monotonic()
    with log.open('w') as handle:
        result = subprocess.run(['lean','-R',str(here),'-o',str(fresh/(name+'.olean')),str(source)], cwd=formal, env=env, stdout=handle, stderr=subprocess.STDOUT, timeout=900)
    item = {'module': name, 'exitCode': result.returncode, 'seconds': round(time.monotonic()-start,3), 'sha256': hashlib.sha256(source.read_bytes()).hexdigest(), 'log': str(log)}
    report['checks'].append(item)
    print(json.dumps(item), flush=True)
    if result.returncode:
        print(log.read_text()[-20000:], flush=True)
        break
report['success'] = len(report['checks'])==2 and all(x['exitCode']==0 for x in report['checks'])
here.joinpath('REPLAY.json').write_text(json.dumps(report, indent=2)+'\n')
if not report['success']:
    raise SystemExit(1)
