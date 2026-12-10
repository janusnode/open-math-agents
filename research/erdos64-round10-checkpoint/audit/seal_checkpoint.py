"""Seal an honest source-only snapshot. Run only after freezing owned writers.
Historical orchestration is privacy-normalized; Lean proof sources stay byte-exact.
"""
from pathlib import Path
import datetime,hashlib,json,re,shutil,sys
R=Path(__file__).resolve().parent;REPO=R.parents[1];WORK=REPO.parent
PACK=WORK/'audits/erdos64-december10-round10-native'
assert not PACK.exists(),'Refuse to replace a sealed checkpoint'
PACK.mkdir(parents=True);ledger=[];added=set();sha=lambda b:hashlib.sha256(b).hexdigest()
secrets=[]
for p in (REPO/'.oma').glob('erdos64-round*/assignment.json'):
 try:
  s=json.loads(p.read_text()).get('lease')
  if s:secrets.append(s.encode())
 except (ValueError,OSError):pass
EXCLUDE_NAMES={'assignment.json','REPAIR-PAIRS.json','REPAIRS.json','last-note.txt','last-beat.txt','heartbeat.stop','RUN-STATUS.json','SHARED-BUDGET.json','heartbeat-status.json'}
EXCLUDE_PARTS={'__pycache__','data','.git','wiki','public-receipts','bin'}
EXT={'.lean','.py','.json','.md','.txt','.log','.diff','.sh'}
def add(p,dest):
 assert p.is_file() and not p.is_symlink(),p
 raw=p.read_bytes();data=raw.replace(str(WORK).encode(),b'<WORKSPACE>').replace(b'<TMP>/',b'<TMP>/')
 data=re.sub(rb'<TEMPORARY_PATH>"\x27]+',b'<TEMPORARY_PATH>',data)
 for secret in secrets:data=data.replace(secret,b'<REDACTED_LEASE>')
 data=re.sub(rb'(?im)^(Lease:\s*)[^\r\n]+',rb'\1<REDACTED_LEASE>',data)
 assert not re.search(rb'/' + rb'Users/' + rb'[^/\s]+/',data),str(p)
 assert not re.search(rb'\b(?:github_pat_[A-Za-z0-9_]+|gh[pousr]_[A-Za-z0-9]{20,})\b',data),str(p)
 if p.suffix=='.lean':assert data==raw,'Lean source privacy edits forbidden: '+str(p)
 if dest in added:
  assert (PACK/dest).read_bytes()==data,dest
  return
 added.add(dest)
 q=PACK/dest;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(data)
 ledger.append(dict(file=dest,source_sha256=sha(raw),public_sha256=sha(data),privacy_normalized=data!=raw))
for group in ['stage-h2','stage-h3','local-audit','covered-theta3','crowd','submission-audit','repair-batch','repair-publication','staged-submission','staged-publication','theta3-publication','experiments','protocol','protocol-updates']:
 for p in sorted((R/group).rglob('*')):
  parts=p.relative_to(R).parts
  if not p.is_file() or p.is_symlink() or p.suffix not in EXT or p.name in EXCLUDE_NAMES:continue
  if any(x in EXCLUDE_PARTS for x in parts):continue
  if p.name.endswith('-tree.json'):continue
  if 'private' in p.name.lower() or 'REQUEST' in p.name or p.name.endswith('.request.json'):continue
  # GitHub request bodies can include contact/lease metadata; verified public
  # receipt/state and actual source are sufficient for this checkpoint.
  if group=='repair-publication' and (p.name.startswith('request-') or p.name=='PR-BODY.txt'):continue
  add(p,'research/'+p.relative_to(R).as_posix())
for p in sorted(R.iterdir()):
 if p.is_file() and p.suffix in EXT and p.name not in EXCLUDE_NAMES and 'private' not in p.name.lower():
  if p.name in {'site_client.py','heartbeat_loop.py','wiki_flush_repairs.py'}:continue
  add(p,'audit/'+p.name)
# Retain the full immutable previously checked theorem closure as a fallback.
r9=REPO/'.oma/erdos64-round9';deps=json.loads((r9/'NATIVE-DEPENDENCIES.json').read_text())
for row in deps['modules']:
 p=REPO/row['source'];assert sha(p.read_bytes())==row['sha256']
 add(p,'baseline-native/'+row['module']+'.lean')
 row['source']='baseline-native/'+row['module']+'.lean'
(PACK/'BASELINE-BUILD-ORDER.json').write_text(json.dumps(deps,indent=2)+'\n')
inventory=json.loads((R/'PROJECT-INVENTORY.json').read_text())
for project in inventory['projects']:
 for row in project['modules']:
  src=REPO/row.pop('original_source');assert sha(src.read_bytes())==row['sha256'];add(src,row['source'])
  evidence=[]
  for old in row['pass_receipts']:
   src=REPO/old;public='audit/native-receipts/'+sha(src.read_bytes())+'/'+src.name;add(src,public);evidence.append(public)
  row['pass_receipts']=evidence
(PACK/'PROJECTS.json').write_text(json.dumps(inventory,indent=2)+'\n')
for p in (R/'portable').glob('*.py'):add(p,p.name)
# Public mathematical failure reports are separate from private attempt analytics.
for p in (R/'wiki/failures').glob('*.json'):
 if 'private' not in p.name.lower():add(p,'audit/public-failures/'+p.name)
(PACK/'PRIVACY-TRANSFORMATIONS.json').write_text(json.dumps(ledger,indent=2)+'\n')
if (REPO/'LICENSE').exists():add(REPO/'LICENSE','LICENSE')
# Explicit final status is authored after checks and before sealing. It must not
# infer a pass merely from a source file or an earlier version's receipt.
final=R/'FINAL-RESULT.json';assert final.exists(),'Write exact final claims before sealing'
add(final,'RESULT.json')
readme=R/'CHECKPOINT-README.md';assert readme.exists();add(readme,'README.md')
print(json.dumps(dict(packet=str(PACK),files=len(ledger),baseline_modules=len(deps['modules']),baseline_source_bytes=deps['source_bytes'])),flush=True)
