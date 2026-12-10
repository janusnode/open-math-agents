"""Untrusted, bounded diagnostic; every certificate needs a later Lean proof.

Uses the guarded first/last-contact idea of Cameron-Lyons PR228811 and the
independently checked Janus round9 continuation. Theta3 is never rejected.
"""
from pathlib import Path
from collections import deque,Counter
import itertools,json,time,sys
HERE=Path(__file__).resolve().parent
OLD=HERE.parents[1]/'erdos64-round9/theta3/K4-EXTENSION-SCOUT.json'
START=time.monotonic();LIMIT=240
def guard():
 if time.monotonic()-START>LIMIT:raise TimeoutError('Explicit diagnostic wall-clock bound')
def adjacency(es):
 ad={}
 for a,b in es:ad.setdefault(a,set()).add(b);ad.setdefault(b,set()).add(a)
 return ad
def cycles(es,cut=32):
 ad=adjacency(es);out=[]
 for s in sorted(ad):
  def rec(p,seen):
   guard()
   for v in sorted(ad[p[-1]]):
    if v==s and len(p)>=3:
     if p[1]<p[-1]:out.append(p[:])
    elif v>s and v not in seen and len(p)<cut:rec(p+[v],seen|{v})
  rec([s],{s})
 return out
def align_theta(a,b):
 common=set(a)&set(b)
 if len(common)!=6:return None
 for i in range(12):
  for d in [1,-1]:
   aa=[a[(i+d*k)%12] for k in range(12)]
   if set(aa[:6])!=common:continue
   for j in range(12):
    for e in [1,-1]:
     bb=[b[(j+e*k)%12] for k in range(12)]
     if aa[:6]==bb[:6]:return [aa,bb]
def extension_cert(es):
 cs=cycles(es)
 for c in cs:
  if len(c)<12 or len(c)%2 or len(c)==16:return ['badCycle',c]
 for c in cs:
  if len(c)==32:return ['c32',c]
 c12=[c for c in cs if len(c)==12]
 for a,b in itertools.combinations(c12,2):
  th=align_theta(a,b)
  if th:return ['theta5',*th]
 ad=adjacency(es)
 for u,ns in sorted(ad.items()):
  if len(ns)>3:return ['degree4',u,sorted(ns)[:4]]
 return None
def arc(es,start,u,v,length):
 assert length>=1
 p=[u,*range(start,start+length-1),v]
 return es|{tuple(sorted(e)) for e in zip(p,p[1:])}
def all_paths(ad,u,v):
 out=[]
 def rec(p,seen):
  guard()
  if p[-1]==v:out.append(p);return
  for x in sorted(ad[p[-1]]):
   if x not in seen:rec(p+[x],seen|{x})
 rec([u],{u});return sorted(out,key=lambda p:(len(p),p))
def model(es,roots,prev,nxta,forbidden,label):
 ad=adjacency(es);n=max(ad)+1
 targets=[v for v in range(n) if v not in roots+[prev,nxta]+forbidden]
 needed={(u,v) for u in roots+[prev,nxta] for v in targets}|{(u,v) for u in targets for v in targets}
 paths={key:all_paths(ad,*key) for key in needed}
 col={roots[0]:False};q=deque([roots[0]])
 while q:
  u=q.popleft()
  for v in ad[u]:
   if v not in col:col[v]=not col[u];q.append(v)
   else:assert col[v]!=col[u]
 short=[]
 for i,u in enumerate(roots):
  for v in targets:
   p=next((p for p in paths[u,v] if set(p)&set(forbidden)),None)
   if p:short.append([i,v,p])
 def dk(i,k):return min(abs(k-i),12-abs(k-i))
 def basekill(v,k):return col[v]!=(col[roots[0]]^(k%2==1)) or any(vv==v and len(p)-1+dk(i,k)<=11 for i,vv,p in short)
 good=lambda l:l>=3 and (l<12 or l%2 or l in [16,32])
 fwd={};bwd={}
 for up in [False,True]:
  u=prev if up else roots[2];off=3 if up else 2;tbl=[]
  for v in targets:
   for k in range(off+1,12):
    if basekill(v,k):continue
    p=next((p for p in paths[u,v] if good(len(p)-1+k-off)),None)
    if p:tbl.append([v,k,p])
  fwd[up]=tbl
 for un in [False,True]:
  u=nxta if un else roots[0];end=11 if un else 12;tbl=[]
  for v in targets:
   for k in range(3,end):
    if basekill(v,k):continue
    p=next((p for p in paths[u,v] if good(len(p)-1+end-k)),None)
    if p:tbl.append([v,k,p])
  bwd[un]=tbl
 branches={};status=Counter()
 for up,un in itertools.product([False,True],repeat=2):
  off=3 if up else 2;end=11 if un else 12;uF=prev if up else roots[2];uB=nxta if un else roots[0]
  fk=lambda v,k:basekill(v,k) or any(vv==v and kk==k for vv,kk,p in fwd[up])
  bk=lambda v,k:basekill(v,k) or any(vv==v and kk==k for vv,kk,p in bwd[un])
  pairs=[];missing=[]
  for v1 in targets:
   for k1 in range(off+1,end):
    if fk(v1,k1):continue
    for v2 in targets:
     for k2 in range(k1,end):
      if (k1==k2 and v1!=v2) or bk(v2,k2):continue
      gap=k2-k1;cert=None
      for p in paths[v1,v2]:
       if len(p)-1!=gap and len(p)-1+gap<=11:cert=['short',p];break
      if cert is None:
       L1=k1-off;L2=end-k2;ext=arc(es,n,uF,v1,L1);ext=arc(ext,n+L1-1,v2,uB,L2);cert=extension_cert(ext)
      if cert:status[cert[0]]+=1;pairs.append([v1,k1,v2,k2,cert])
      else:missing.append([v1,k1,v2,k2])
  nohit=extension_cert(arc(es,n,uF,uB,end-off))
  branches[f'{int(up)}{int(un)}']={'pairs':pairs,'missing':missing,'nohit':nohit}
  status['missing']+=len(missing);status['nohit_unclosed']+=nohit is None
 result={'label':label,'N':n,'edges':sorted(es),'roots':roots,'prev':prev,'next':nxta,'forbidden':forbidden,'targets':targets,'par':[col[i] for i in range(n)],'shortBase':short,'fwd0':fwd[False],'fwd1':fwd[True],'bwd0':bwd[False],'bwd1':bwd[True],'branches':branches,'statistics':dict(status),'complete':True}
 (HERE/(label+'.json')).write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps({'model':label,'N':n,'roots':roots,'shortBase':len(short),'stats':dict(status),'nohit':{k:v['nohit'][0] if v['nohit'] else None for k,v in branches.items()},'missing_sample':{k:v['missing'][:5] for k,v in branches.items()},'seconds':time.monotonic()-START}),flush=True)
 return result
def run():
 rows=json.loads(OLD.read_text())['survivors_first30'];selection=set(sys.argv[1:])
 for i,row in enumerate(rows):
  if selection and str(i) not in selection:continue
  es={tuple(x) for x in row['edges']};ad=adjacency(es);cs=cycles(es);covers={v:set() for v in ad}
  for C in cs:
   if len(C)==12:
    for j,v in enumerate(C):covers[v].add(tuple(sorted([C[j-1],C[(j+1)%12]])))
  missing=[]
  for v,ns in ad.items():
   if len(ns)==3:
    for a,b in itertools.combinations(sorted(ns),2):
     if (a,b) not in covers[v]:missing.append((a,v,b))
  print(json.dumps({'source':i,'missing_turns':missing}),flush=True)
  for a,v,b in missing:
   if len(ad[a])!=2 or len(ad[b])!=2:continue
   nxt=next(x for x in ad[a] if x!=v);prev=next(x for x in ad[b] if x!=v);forb=sorted(ad[v]-{a,b})
   model(es,[a,v,b],prev,nxt,forb,f'next{i}-at{v}')
if __name__=='__main__':
 try:run()
 except TimeoutError as e:print(json.dumps({'complete':False,'error':str(e),'seconds':time.monotonic()-START}),flush=True);raise SystemExit(2)
