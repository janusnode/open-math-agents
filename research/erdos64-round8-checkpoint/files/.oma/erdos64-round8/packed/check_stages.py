from pathlib import Path
import hashlib,json,subprocess,sys
R=Path(__file__).resolve().parent
for i in [*range(14),15,16,17]:
 name=f'PooledStage{i}';receipt=R/'build'/(name+'.json')
 if receipt.exists():
  d=json.loads(receipt.read_text())
  if d['status']=='passed' and d['source_sha256']==hashlib.sha256((R/(name+'.lean')).read_bytes()).hexdigest():continue
 p=subprocess.run([sys.executable,str(R/'compile.py'),name,'900'])
 if p.returncode:raise SystemExit(p.returncode)
print('All17 scalar pooled transitions checked.',flush=True)
