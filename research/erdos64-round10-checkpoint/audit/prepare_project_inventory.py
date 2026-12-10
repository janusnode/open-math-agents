"""Combine frozen, source-bound native projects without recompiling proofs."""
from pathlib import Path
import hashlib,json,re
R=Path(__file__).resolve().parent;REPO=R.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def receipt_pass(path,module,digest):
 d=json.loads(path.read_text())
 if d.get('status')=='passed' and d.get('exit_code')==0 and d.get('source_sha256')==digest:return True
 return bool(d.get('success')) and any(c.get('module')==module and c.get('exitCode')==0 and c.get('sha256')==digest for c in d.get('checks',[]))
def row(name,path,digest,size,evidence):
 p=REPO/path;assert p.stat().st_size==size and sha(p)==digest,(name,path)
 evidence=list(dict.fromkeys(evidence));assert evidence and any(receipt_pass(REPO/q,name,digest) for q in evidence),(name,evidence)
 return {'module':name,'original_source':path,'source':'native/'+digest+'/'+p.name,'sha256':digest,'bytes':size,'pass_receipts':evidence,'source_bound_pass':True}
def project(name,roots,rows):
 done=set()
 for x in rows:
  imports=re.findall(r'^import\s+([\w.]+)',(REPO/x['original_source']).read_text(),re.M)
  assert all(m.startswith(('Mathlib','Lean','Std','Init','Batteries')) or m in done for m in imports),(name,x['module'],imports)
  done.add(x['module'])
 assert set(roots)<=done
 return {'name':name,'roots':roots,'root':roots[-1],'status':'all source-bound modules passed','modules':rows,'source_bytes':sum(x['bytes'] for x in rows)}
projects=[];base=json.loads((REPO/'.oma/erdos64-round9/NATIVE-DEPENDENCIES.json').read_text());rows=[]
for x in base['modules']:
 evidence=x['pass_receipts']
 if x['module']=='ThetaTripleMissingPublic':evidence=['.oma/erdos64-round6/theta3/TRIPLE-REPLAY.json']
 rows.append(row(x['module'],x['source'],x['sha256'],x['bytes'],evidence))
projects.append(project('baseline-missing-coverage',[base['root']],rows))
d=json.loads((R/'covered-theta3/PORTABLE-PROJECTS.json').read_text())
for p in d['projects']:
 rows=[]
 for x in p['modules']:
  evidence=[x.get('strictPassReceipt') or x.get('receipt')]
  if x['moduleName']=='ThetaTripleMissingPublic':evidence=['.oma/erdos64-round6/theta3/TRIPLE-REPLAY.json']
  rows.append(row(x['moduleName'],x['source'],x['sha256'],x['bytes'],[q for q in evidence if isinstance(q,str)]))
 projects.append(project(p['projectName'],p['roots'],rows))
d=json.loads((R/'stage-h2/theta3-staging/PORTABLE-PROJECTS.json').read_text())
for name,p in d['projects'].items():
 rows=[]
 for x in p['topologically_ordered_sources']:
  proof=x['strict_pass_receipt'];evidence=[proof.get('path')]
  if x['moduleName']=='ThetaTripleMissingPublic':evidence=['.oma/erdos64-round6/theta3/TRIPLE-REPLAY.json']
  rows.append(row(x['moduleName'],x['source'],x['sha256'],x['bytes'],[q for q in evidence if isinstance(q,str)]))
 projects.append(project(name,[p['entry_module']],rows))
(R/'PROJECT-INVENTORY.json').write_text(json.dumps({'projects':projects,'whole_erdos64_proved':False},indent=2)+'\n')
print(json.dumps([{'project':p['name'],'modules':len(p['modules']),'bytes':p['source_bytes']} for p in projects]))
