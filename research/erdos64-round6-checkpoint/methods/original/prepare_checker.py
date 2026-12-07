"""Materialize the current checker and immutable pinned inputs, without Git writes."""
from pathlib import Path
import argparse,hashlib,json,shutil,urllib.request
R=Path(__file__).resolve().parent;C=R/'client-snapshot';OLD=R.parent/'erdos64-round5/client-snapshot'
BASE='5b4bee70a075a4f1dba88a9b869aadbfa67777b7'
tools=['check.sh','lint.py','oma_audit.lean','oma_stage.lean','proof_checkout.py','prooflen.py','large_proofs.txt']
parents=['Erdos64.erdos_64.R4','Erdos64.erdos_64.R4.H2.R1','Erdos64.erdos_64.R4.H2.R1.H1.R1','Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1']
paths=['data/'+n for n in ['catalog.json','placeholders.json','extra.json','extra2.json','extra3.json.gz']]
paths+=['reductions/'+n+'.lean' for n in parents]
paths+=['tools/'+n for n in ['prooflen.py','large_proofs.txt']]
hashes={};changed=[]
p=argparse.ArgumentParser();p.add_argument('--reuse-frozen-metadata',action='store_true');args=p.parse_args()
for name in tools:
    source=R/'crowd'/('main-tools_'+name)
    if source.exists():
        b=source.read_bytes();dest=C/'tools'/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
        hashes['tools/'+name]=hashlib.sha256(b).hexdigest()
for name in paths:
    if args.reuse_frozen_metadata:
        b=(OLD/name).read_bytes()
    else:
        req=urllib.request.Request('https://raw.githubusercontent.com/lefttosolve2/open-math-agents/'+BASE+'/'+name,headers={'User-Agent':'Codex-Erdos64-research/1.0'})
        with urllib.request.urlopen(req,timeout=60) as f:b=f.read()
    dest=C/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
    hashes[name]=hashlib.sha256(b).hexdigest()
    if not (OLD/name).exists() or (OLD/name).read_bytes()!=b:changed.append(name)
    print(json.dumps({'input':name,'bytes':len(b),'changed':name in changed}),flush=True)
pin=json.loads((C/'data/catalog.json').read_text())['meta']['upstreamCommit']
assert pin=='9097e2f90e66d2f6244209cb1c07f7120d17ec53','Official pin changed; inspect before checking'
assert hashes['tools/check.sh']=='c55e2bb843b262dfffc4ec9d13a83c282bd6a21086fa1448fb13e394722b2b1a'
tree=json.loads((R/'crowd/exact-main-reductions-r4.json').read_text())['tree']
tree={x['path']:x['sha'] for x in tree}
for name in parents:
    n='reductions/'+name+'.lean';assert (C/n).read_bytes()==(OLD/n).read_bytes(),'Changed merged parent '+n
    b=(C/n).read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==tree[name+'.lean']
(R/'checker-manifest.json').write_text(json.dumps({'upstream_commit':BASE,'formal_conjectures':pin,'files':hashes,'changed_data_or_auxiliary_since_round5':changed,
 'metadata_reused_after_429':args.reuse_frozen_metadata,'metadata_source_commit':'5f807ac62f4f8ab6ca9b10b264741ec5f28dfd77' if args.reuse_frozen_metadata else BASE,
 'pin_validation':'Fresh public root API and all four current-main parent Git blobs match the exact frozen source; only unrelated metadata updates may be older.'},indent=2)+'\n')
print('Current official checker and immutable inputs materialized.',flush=True)
