from pathlib import Path
import json,sys,time,hashlib
HERE=Path(__file__).resolve().parent
REPO=Path('$REPO')
BASEFILE=REPO/'.oma/erdos64-round7/initial/fast-lookup/generate_literal_state_tree.py'
BASE=BASEFILE.read_text().split('nodes=[];leaves=[];')[0]
OLD=REPO/'.oma/erdos64-round7/initial/degree/scalar-only/PREFLIGHT-ALL22.json'
pre=json.loads(OLD.read_text());reports=[]
for stage in range(22):
 sys.argv=[str(BASEFILE),str(stage)];ns={'__file__':str(BASEFILE),'__name__':'profile_arcs_defs'};exec(compile(BASE,'literal_tree_definitions','exec'),ns)
 p=ns['p'];n=ns['n'];faces=ns['faces'];neighbors=ns['neighbors'];paths=ns['paths'];alphabet=ns['alphabet']
 lengths={k:None if path is None else len(path)-1 for k,path in paths.items()}
 assert all(lengths[u,u]==0 for u in range(n))
 oldcount={'row':0,'pair':0,'m_lookup':0,'dist_sub_mod':0,'rank':0};arccount={k:0 for k in oldcount};keys=[];states=[];degree_calls=0;degree_rejects=0
 def scalar(m,c):
  for i in range(12):
   c['row']+=1
   for j in range(12):
    c['pair']+=1;c['m_lookup']+=1;u=m[i]
    if u is None:continue
    c['m_lookup']+=1;v=m[j]
    if v is None:continue
    c['dist_sub_mod']+=1;d=(j-i)%12
    if d>6:continue
    c['rank']+=1;length=lengths[u,v]
    if length is not None and length+d<12 and length!=d:return False
  return True
 def arcs(m,c):
  for i,u in enumerate(m):
   c['row']+=1;c['m_lookup']+=1
   if u is None:continue
   for d in range(1,7):
    c['pair']+=1;c['m_lookup']+=1;v=m[(i+d)%12]
    if v is None:continue
    c['rank']+=1;length=lengths[u,v]
    if length is not None and length+d<12 and length!=d:return False
  return True
 def degree(m):return all(u is None or len(neighbors[u]|{v for v in (m[(i+11)%12],m[(i+1)%12]) if v is not None})<=3 for i,u in enumerate(m))
 def rec(depth,S,m):
  nonlocal_dummy=None
  global degree_calls,degree_rejects
  if depth==len(faces):keys.append(''.join('.' if u is None else alphabet[u] for u in m));return
  A=faces[depth];T=set(A)
  for pat in ns['candidates'](A,m):
   r=ns['assignment'](tuple(A),pat)
   if not ns['compatible'](S,m,T,r):continue
   merged=tuple(a if a is not None else b for a,b in zip(m,r));states.append(merged)
   old=scalar(merged,oldcount);new=arcs(merged,arccount);assert old==new,(stage,merged)
   if not old:continue
   degree_calls+=1
   if not degree(merged):degree_rejects+=1
   rec(depth+1,S|T,merged)
 start=time.monotonic();x,v,y=p['turn'];rec(0,{x,v,y},(x,v,y)+(None,)*9)
 reference=pre['stages'][stage]['ordered_keys']
 if reference is None:reference=json.loads((REPO/f'.oma/erdos64-round7/timeout/RAW{stage}-GENERATION.json').read_text())['keys']
 assert keys==reference,(stage,'leaf mismatch')
 assert degree_rejects==0,(stage,'new degree rejection')
 reports.append({'stage':stage,'checked_partial_states':len(states),'leaves':len(keys),'same_ordered_scalar_leaves':True,'rank_diagonal_zero':True,'degree_calls':degree_calls,'degree_rejects':degree_rejects,'old_144_counter':oldcount,'arc_72_counter':arccount,'seconds':time.monotonic()-start})
 print(json.dumps(reports[-1]),flush=True)
keys=list(reports[0]['old_144_counter']);total=lambda field:{k:sum(x[field][k] for x in reports) for k in keys}
result={'status':'UNTRUSTED Python enumeration/profile only; no Lean runtime or proof claim','old_preflight_sha256':hashlib.sha256(OLD.read_bytes()).hexdigest(),'all22_same_ordered_scalar_leaves':True,'all22_degree_rejections':sum(x['degree_rejects'] for x in reports),'degree_calls_removable':sum(x['degree_calls'] for x in reports),'old_144_total':total('old_144_counter'),'arc_72_total':total('arc_72_counter'),'stages':reports}
(HERE/'ARC-PROFILE.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:v for k,v in result.items() if k!='stages'}),flush=True)
