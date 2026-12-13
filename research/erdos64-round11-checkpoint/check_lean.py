"""Replay the Lean proofs with the pinned Mathlib environment on the search path."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse,hashlib,json,os,subprocess,tempfile,time
here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--jobs',type=int,choices=(1,2,3),default=1)
parser.add_argument('--only',choices=['girth18','independent','all'],default='all')
args=parser.parse_args()
order=json.loads((here/'build-order.json').read_text())
records={j['module']:j for j in json.loads((here/'lean-receipts.json').read_text())}
with tempfile.TemporaryDirectory(prefix='cubic-check-') as tmp:
 env=dict(os.environ,LEAN_PATH=tmp+os.pathsep+os.environ.get('LEAN_PATH',''))
 def replay(name):
  record=records[name];src=here/'lean'/(name+'.lean');out=Path(tmp)/(name+'.olean')
  assert hashlib.sha256(src.read_bytes()).hexdigest()==record['source_sha256']
  start=time.monotonic()
  cmd=['lean','-j1','-M8000','-DwarningAsError=true','-R',str(src.parent),'-o',str(out),str(src)]
  p=subprocess.run(cmd,capture_output=True,timeout=900,env=env)
  if p.returncode or b'sorryAx' in p.stdout+p.stderr or p.stdout.decode().strip()!=record['log'].strip():
   raise RuntimeError(name+' '+str(p.returncode)+' '+(p.stdout+p.stderr).decode()[:1800])
  print(name,'PASS',round(time.monotonic()-start,1),flush=True)
 with ThreadPoolExecutor(max_workers=args.jobs) as ex:
  if args.only!='independent':
   mods=order['girth18']
   for batch in [[mods[0],mods[3]],mods[4:13]+[mods[1]], [mods[2],mods[13]],[mods[14]]]:
    list(ex.map(replay,batch))
  if args.only!='girth18':
   list(ex.map(replay,order['independent']))
