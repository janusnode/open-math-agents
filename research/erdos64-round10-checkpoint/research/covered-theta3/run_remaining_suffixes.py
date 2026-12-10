from pathlib import Path
import json,hashlib,re,subprocess,sys
H=Path(__file__).resolve().parent;F=H.parent/'local-audit/c3-prefix-fallback'
FULL_ORDER=[3,9,7,8,6,1,2,4];ORDER=[i for i in FULL_ORDER if i not in json.loads((H/'RESERVED_SUFFIX_ROWS.json').read_text())] if (H/'RESERVED_SUFFIX_ROWS.json').exists() else FULL_ORDER;TERMINAL={3,9,7,8,6};ALLOWED={'propext','Classical.choice','Quot.sound'}
def passed(n):
 p=H/'build'/f'{n}.receipt.json'
 if not p.exists():return False
 r=json.loads(p.read_text());return r['status']=='passed' and hashlib.sha256((H/f'{n}.lean').read_bytes()).hexdigest()==r['source_sha256']
def check(names):
 todo=[n for n in names if not passed(n)]
 if todo:
  code=subprocess.call([sys.executable,str(H/'compile_bounded.py'),*todo])
  if code:raise SystemExit(code)
 for n in names:
  assert passed(n),n
  log=(H/'build'/f'{n}.log').read_text();assert 'sorryAx' not in log and 'error:' not in log,n
  for line in log.splitlines():
   if 'depends on axioms:' in line:assert set(re.search(r'\[([^]]*)\]',line)[1].split(', '))<=ALLOWED,(n,line)
def assemble(i):
 if not all(passed(x) for x in json.loads((H/f'C3Case{i:02d}-suffix-queue.json').read_text())):return False
 n=f'C3Prefix{i:02d}Assembly';folder=F/f'row{i:02d}';p=folder/'build'/f'{n}.receipt.json'
 if not p.exists():return False
 r=json.loads(p.read_text());s=folder/f'{n}.lean'
 if r['status']!='passed':return False
 assert hashlib.sha256(s.read_bytes()).hexdigest()==r['source_sha256'];(H/f'C3Split{i:02d}.lean').write_text(f'import {n}\n')
 mods=[f'C3Split{i:02d}']+([f'C3Terminal{i:02d}'] if i in TERMINAL else [])+[f'C3Evidence{i:02d}']+([f'C3Terminal{i:02d}Audit'] if i in TERMINAL else [])
 check(mods);print(json.dumps(dict(status='case_assembled',row=i,terminal=i in TERMINAL)),flush=True);return True
for i in ORDER:
 if (H/'STOP_SUFFIX_QUEUE').exists():print('Stopped between cases',flush=True);raise SystemExit(0)
 mods=json.loads((H/f'C3Case{i:02d}-suffix-queue.json').read_text());check(mods);print(json.dumps(dict(status='suffix_case_complete',row=i,modules=len(mods))),flush=True)
 if not assemble(i):print(json.dumps(dict(status='prefix_assembly_pending',row=i)),flush=True)
for i in FULL_ORDER:assemble(i)
if all(passed(f'C3Evidence{i:02d}') for i in range(1,10)):
 check(['C3DAGClosure','C3DAGClosureAudit']);print('ACTUAL30VERTEXCASE_CLOSED',flush=True)
else:print('Remaining prefix adapters pending; final30case not claimed.',flush=True)
