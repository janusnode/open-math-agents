"""Generate small ModelSpec data. Every emitted proposition still needs Lean checking."""
from pathlib import Path
from collections import deque,Counter
import json,time
HERE=Path(__file__).resolve().parent
# Read definitions without executing the old scout's search/output section.
ns={};src=(HERE/'scout_k4_extension.py').read_text();exec(compile(src[:src.index('stats=Counter();survivors=')],str(HERE/'scout_k4_extension.py'),'exec'),dict(__file__=str(HERE/'scout_k4_extension.py')),ns)
edges=ns['edges'];adj=ns['adj'];cycles=ns['cycles'];theta5=ns['theta5'];N=23
# The helper functions use their defining globals.
cycles.__globals__.update(ns);theta5.__globals__.update(ns)
start=time.monotonic()
def all_paths(u,v):
 out=[]
 def rec(p,seen):
  z=p[-1]
  if z==v:out.append(p);return
  for w in sorted(adj[z]):
   if w not in seen:rec(p+[w],seen|{w})
 rec([u],{u});return sorted(out,key=lambda p:(len(p),p))
paths={(u,v):all_paths(u,v) for u in adj for v in adj}
col={0:False};q=deque([0])
while q:
 u=q.popleft()
 for v in adj[u]:
  if v not in col:col[v]=not col[u];q.append(v)
  else:assert col[v]!=col[u]
def goodclen(c):return c>=3 and (c<12 or c%2==1 or c in (16,32))
def arc(es,start,u,v,L):
 p=[u]+list(range(start,start+L-1))+[v]
 return es|set(tuple(sorted((a,b))) for a,b in zip(p,p[1:]))
def align_theta(pair):
 a,b=pair;common=set(a)&set(b)
 for ia in range(12):
  for da in (1,-1):
   aa=[a[(ia+da*j)%12] for j in range(12)]
   if set(aa[:6])!=common:continue
   for ib in range(12):
    for db in (1,-1):
     bb=[b[(ib+db*j)%12] for j in range(12)]
     if aa[:6]==bb[:6]:return aa,bb
 raise AssertionError('not clean path')
def paircert(uF,off,uB,end,v1,k1,v2,k2):
 gap=k2-k1
 for p in paths[v1,v2]:
  d=len(p)-1
  if d!=gap and d+gap<=11:return ['short',p]
 L1=k1-off;L2=end-k2
 es=arc(edges,N,uF,v1,L1);es=arc(es,N+L1-1,v2,uB,L2)
 cs=cycles(es)
 for c in cs:
  if len(c)<12 or len(c)%2 or len(c)==16:return ['badCycle',c]
 for c in cs:
  if len(c)==32:return ['c32',c]
 pair=theta5([c for c in cs if len(c)==12])
 if pair:return ['theta5',*align_theta(pair)]
 return None
models=[]
for branch,nexta,forbidden in [(11,10,[19,2]),(19,18,[11,2])]:
 roots=[branch,0,1];prev=22;targets=[v for v in range(N) if v not in roots+[prev,nexta]+forbidden]
 shortbase=[]
 for r,u in enumerate(roots):
  for v in targets:
   for p in paths[u,v]:
    if set(p)&set(forbidden):
     shortbase.append([r,v,p]);break
 def dk(r,k):return min(abs(k-r),12-abs(k-r))
 def basekill(v,k):return col[v]!=(col[branch]^(k%2==1)) or any(vv==v and len(p)-1+dk(r,k)<=11 for r,vv,p in shortbase)
 fwd={};bwd={}
 for up in (False,True):
  u=prev if up else roots[2];off=3 if up else 2;tbl=[]
  for v in targets:
   for k in range(off+1,12):
    if basekill(v,k):continue
    for p in paths[u,v]:
     if goodclen(len(p)-1+k-off):tbl.append([v,k,p]);break
  fwd[up]=tbl
 for un in (False,True):
  u=nexta if un else roots[0];end=11 if un else 12;tbl=[]
  for v in targets:
   for k in range(3,end):
    if basekill(v,k):continue
    for p in paths[u,v]:
     if goodclen(len(p)-1+end-k):tbl.append([v,k,p]);break
  bwd[un]=tbl
 branches={};missing=[]
 for up in (False,True):
  for un in (False,True):
   off=3 if up else 2;end=11 if un else 12;uF=prev if up else roots[2];uB=nexta if un else roots[0]
   fk=lambda v,k:basekill(v,k) or any(vv==v and kk==k for vv,kk,p in fwd[up])
   bk=lambda v,k:basekill(v,k) or any(vv==v and kk==k for vv,kk,p in bwd[un])
   pairs=[];margins=[]
   for v in targets:
    for k in range(off+1,end):
     if not fk(v,k) and not off+1<k:margins.append(['fwd',v,k])
     if not bk(v,k) and not k<end-1:margins.append(['bwd',v,k])
   for v1 in targets:
    for k1 in range(off+1,end):
     if fk(v1,k1):continue
     for v2 in targets:
      for k2 in range(k1,end):
       if k1==k2 and v1!=v2:continue
       if bk(v2,k2):continue
       cert=paircert(uF,off,uB,end,v1,k1,v2,k2)
       if cert is None:missing.append([up,un,v1,k1,v2,k2])
       else:pairs.append([v1,k1,v2,k2,cert])
   branches[f'{int(up)}{int(un)}']={'pairs':pairs,'margins':margins}
 models.append({'branch':branch,'next':nexta,'roots':roots,'prev':prev,'forbidden':forbidden,'targets':targets,'par':[col[i] for i in range(N)],'shortBase':shortbase,'fwd0':fwd[False],'fwd1':fwd[True],'bwd0':bwd[False],'bwd1':bwd[True],'branches':branches,'missing':missing})
 print(json.dumps({'branch':branch,'shortBase':len(shortbase),'fwd':[len(fwd[x]) for x in (False,True)],'bwd':[len(bwd[x]) for x in (False,True)],'pairs':{k:len(v['pairs']) for k,v in branches.items()},'margins':{k:v['margins'] for k,v in branches.items()},'missing':len(missing),'missing_first5':missing[:5]}),flush=True)
(HERE/'K4-MODELS-GENERATED.json').write_text(json.dumps({'status':'UNTRUSTED generated ModelSpec data, fresh kernel verification required','seconds':time.monotonic()-start,'models':models},indent=2)+'\n')
