from pathlib import Path
import hashlib,json,subprocess,sys
R=Path(__file__).resolve().parent
for i in range(22):
 name=f'PoolInputs{i}';receipt=R/'build'/(name+'.json')
 if receipt.exists():
  d=json.loads(receipt.read_text())
  if d['status']=='passed' and d['source_sha256']==hashlib.sha256((R/(name+'.lean')).read_bytes()).hexdigest():continue
 p=subprocess.run([sys.executable,str(R/'compile.py'),name,'300'])
 if p.returncode:raise SystemExit(p.returncode)
print('All22 witness pools checked.',flush=True)
