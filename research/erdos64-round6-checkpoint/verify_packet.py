#!/usr/bin/env python3
"""Offline inventory/hash/provenance checks only. No Lean, Git or network."""
import hashlib,io,json,pathlib,re,zipfile
r=pathlib.Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
m=json.loads((r/'PACKET-MANIFEST.json').read_text())
assert not any(p.is_symlink() for p in r.rglob('*')), 'Unexpected symlink'
assert {p.relative_to(r).as_posix() for p in r.rglob('*') if p.is_file()}==set(m['files'])|{'PACKET-MANIFEST.json','SHA256SUMS.txt'}, 'Inventory differs'
for n,c in m['files'].items():
 b=(r/n).read_bytes();assert sha(b)==c['sha256'] and len(b)==c['bytes'],n
sums={n:c['sha256'] for n,c in m['files'].items()};sums['PACKET-MANIFEST.json']=sha((r/'PACKET-MANIFEST.json').read_bytes())
assert (r/'SHA256SUMS.txt').read_text()==''.join(sums[n]+'  '+n+'\n' for n in sorted(sums)), 'Checksum index differs'
s=json.loads((r/'SOURCE-MANIFEST.json').read_text());e=json.loads((r/'EVIDENCE-MANIFEST.json').read_text())
assert len(s['candidate_files'])==10 and len(s['parent_files'])==4
assert sum(n.startswith('proofs/') for n in s['candidate_files'])==6
checker=json.loads((r/'provenance/checker-manifest.json').read_text())
for n in s['parent_files']:assert s['sources']['parent/'+n]['sha256']==checker['files'][n],n
for n,c in s['sources'].items():
 b=(r/c['packet_path']).read_bytes();assert sha(b)==c['sha256'] and blob(b)==c['git_blob'] and len(b)==c['bytes'],n
for n,c in e.items():
 b=(r/n).read_bytes();assert sha(b)==c['packet_sha256'] and len(b)==c['packet_bytes'],n
 if not c['transforms']:assert c['original_sha256']==c['packet_sha256'] and c['original_bytes']==c['packet_bytes'],n
cur=json.loads((r/'publication/public-receipt.json').read_text());old=json.loads((r/'publication/prior-public-receipt.json').read_text())
checked=json.loads((r/'CHECKED-ACCEPTANCE-BINDINGS.json').read_text())
fresh=json.loads((r/'provenance/fresh-acceptance-bindings.json').read_text());earlier=json.loads((r/'provenance/prior-acceptance-bindings.json').read_text())
assert set(checked)==set(s['candidate_files'])==set(cur['source_sha256'])
for n in s['candidate_files']:
 c=s['sources'][n];b=checked[n];orig=fresh[n] if n in fresh else earlier[n]
 assert cur['source_sha256'][n]==c['sha256']==b['source_sha256']==orig['source_sha256'],n
 assert cur['git_blobs'][n]==c['git_blob'] and orig['verdict_sha256']==b['original_verdict_sha256'],n
 raw=(r/b['packet_verdict']).read_bytes();v=json.loads(raw)
 assert sha(raw)==b['packet_verdict_sha256'] and v['file']==n and v['ok'] is True and v['verdict']=='accepted',n
 assert e[b['packet_verdict']]['original_sha256']==b['original_verdict_sha256'],n
 rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',v.get('log',''));assert rows and all({a.strip() for a in row.split(',') if a.strip()}<={'propext','Classical.choice','Quot.sound'} for row in rows),n
 if n in fresh:
  assert orig['checker_returncode']==0 and orig['fresh_output'] is True and orig['post_source_hash_verified'] is True,n
  if n.startswith('proofs/'):assert orig['dependency_source_hashes']['reductions/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.lean']==s['current_candidate_sha256']['reductions/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.lean'],n
 if n.startswith('proofs/') or n not in fresh:assert old['source_sha256'][n]==c['sha256'] and old['git_blobs'][n]==c['git_blob'],n
p=json.loads((r/'PUBLICATION.json').read_text());assert (p['head'],p['base'],p['pr_url'])==(cur['head'],cur['base'],cur['pr_url'])==(m['head'],m['base'],m['pr_url'])
red='reductions/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.lean'
review=json.loads((r/'reviews/GLOBAL-PRESERVED-SOURCE-REVIEW.json').read_text());assert review['sha256']==s['sources'][red]['sha256']=='052cac7227a238f85ea1cfe072a5db39eee31c05c5f428b6e2ae0b8f8e31241e'
for folder,report in [('theta2','THETA-TWO-REPLAY.json'),('theta2','THETA-TWO-INLINE-REPLAY.json'),('theta3','REPLAY.json'),('theta3','INLINE-REPLAY.json'),('theta3','TRIPLE-REPLAY.json')]:
 rp=json.loads((r/'evidence'/folder/report).read_text());assert rp['success'] is True
 for c in rp['checks']:assert c.get('exit_code',c.get('exitCode'))==0 and s['sources'][folder+'/'+c['module']+'.lean']['sha256']==c['sha256']
for family,c in json.loads((r/'RESEARCH-CHECKPOINTS.json').read_text()).items():
 fm=json.loads((r/c['packet_manifest']).read_text());inv=fm.get('files') or fm.get('inventory');root=pathlib.PurePosixPath(c['packet_manifest']).parent
 if isinstance(inv,list):
  assert all(isinstance(x,dict) and isinstance(x.get('path'),str) for x in inv)
  assert len({x['path'] for x in inv})==len(inv),'Duplicate research inventory member'
  inv={x['path']:x for x in inv}
 assert isinstance(inv,dict) and inv
 assert c['whole_theta2_closure_complete'] is False
 assert e[c['packet_manifest']]['original_sha256']==c['manifest_sha256']
 for n,v in inv.items():
  target=str(root/n);ec=e[target];assert ec['original_sha256']==v['sha256'] and ec['original_bytes']==v['bytes'],target
plans=json.loads((r/'REBUILD-PLAN.json').read_text());families=plans['research_families']
assert 'raw0-diagnostic' not in families and not any(x.get('family')=='raw0-diagnostic' for x in plans['research'])
assert len({c['output_root'] for c in families.values()})==len(families),'Research build roots overlap'
for family,c in families.items():
 rows=[x for x in plans['research'] if x['family']==family]
 assert {x['module'] for x in rows}==set(c['module_sources'])==set(c['module_sha256'])
 for x in rows:
  assert x['search_roots']==[c['output_root']] and x['output']==c['output_root']+'/'+x['module']+'.olean','Research families mixed'
  assert x['source']==c['module_sources'][x['module']] and sha((r/x['source']).read_bytes())==x['source_sha256']==c['module_sha256'][x['module']]
h=(r/'history/erdos64-december7-verified.zip').read_bytes();assert sha(h)=='24763d0bfb512b681c893690b8ed2f7a1ce1d620160df107141e713d46f801b4'
with zipfile.ZipFile(io.BytesIO(h)) as z:
 assert len(z.namelist())==137 and len(set(z.namelist()))==137 and z.testzip() is None
 prefix='erdos64-december7-verified/';hm=json.loads(z.read(prefix+'PACKET-MANIFEST.json'));assert hm['head']=='4e235468f63ae96b2351d39b24b6a5c3e5417c5c'
 assert set(z.namelist())=={prefix+n for n in hm['files']}|{prefix+'PACKET-MANIFEST.json',prefix+'SHA256SUMS.txt'}
 for n,c in hm['files'].items():
  b=z.read(prefix+n);assert sha(b)==c['sha256'] and len(b)==c['bytes'],n
print('PASS: round6 exact inventory/hashes,10 candidates,4 parents,accepted bindings,public source blobs,immutable research evidence and historical137-file ZIP. No Lean/network run.')
