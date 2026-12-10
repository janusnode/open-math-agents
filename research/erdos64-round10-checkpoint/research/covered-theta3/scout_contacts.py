"""Bounded untrusted full-contact diagnostics for the four covered-theta3 rows.

Allowed overlaps1,2,3,6 require a later actual-graph interval proof; no matching
or theta3 exclusion is used. All pruning/data must be kernel-certified later.
"""
from pathlib import Path
from collections import deque,Counter
import json,sys,time
import scout_firstlast as F
HERE=Path(__file__).resolve().parent
LIMIT=120;CAP=5000
def run(index,center,row=None,label=None,write=True):
 start=time.monotonic();row=row or json.loads(F.OLD.read_text())['survivors_first30'][index]
 es={tuple(x) for x in row['edges']};ad=F.adjacency(es);N=max(ad)+1
 faces=[c for c in F.cycles(es) if len(c)==12]
 covered=set()
 for c in faces:
  if center in c:
   j=c.index(center);covered.add(tuple(sorted([c[j-1],c[(j+1)%12]])))
 import itertools
 a,b=next(p for p in itertools.combinations(sorted(ad[center]),2) if p not in covered)
 forbidden=list(ad[center]-{a,b});roots={0:a,1:center,2:b};rootS=set(roots.values())|set(forbidden)
 for c in faces:assert not all(v in c for v in roots.values())
 dists={};paths={}
 for s in ad:
  ds={s:0};ps={s:[s]};q=deque([s])
  while q:
   u=q.popleft()
   for v in sorted(ad[u]):
    if v not in ds:ds[v]=ds[u]+1;ps[v]=ps[u]+[v];q.append(v)
  dists[s]=ds;paths[s]=ps
 patterns=[]
 for c in faces:
  pp=[{}]
  for length in [1,2,3,6]:
   for t in range(12):
    for s in range(12):
     for flip in [-1,1]:pp.append({(t+j)%12:c[(s+flip*j)%12] for j in range(length+1)})
  patterns.append(pp)
 def merge(m,S,p,T):
  for i,u in m.items():
   if u in T and p.get(i)!=u:return
  for i,u in p.items():
   if (i in m and m[i]!=u) or (u in S and m.get(i)!=u):return
  out=m|p
  if len(set(out.values()))!=len(out):return
  return out
 def prune(m):
  if any((dists[center][u]+i)%2!=1 for i,u in m.items()):return False
  for i,u in m.items():
   if len(ad[u]|{m[j] for j in [(i-1)%12,(i+1)%12] if j in m})>3:return False
  for i,u in m.items():
   for j,v in m.items():
    delta=(j-i)%12
    if delta<=6:
     d=dists[u][v]
     if d+delta<=11 and d!=delta:return False
  return True
 stats=Counter();leaves=[];complete=True
 def visit(m):
  stats['leaves']+=1
  labels=[m.get(i,N+i) for i in range(12)]
  extension=es|{tuple(sorted((labels[i],labels[(i+1)%12]))) for i in range(12)}
  cert=F.extension_cert(extension)
  stats[cert[0] if cert else 'residual']+=1
  leaves.append({'contact':[m.get(i) for i in range(12)],'labels':labels,'cert':cert,'edges':sorted(extension) if not cert else None})
 def rec(m,S,todo):
  nonlocal complete
  if time.monotonic()-start>LIMIT or stats['leaves']>=CAP:complete=False;return
  stats['nodes']+=1
  if not todo:visit(m);return
  ix=max(todo,key=lambda j:len(set(faces[j])&set(m.values())));T=set(faces[ix]);rest=[j for j in todo if j!=ix]
  for p in patterns[ix]:
   stats['candidate_patterns']+=1;new=merge(m,S,p,T)
   if new is None:continue
   stats['compatible']+=1
   if not prune(new):continue
   rec(new,S|T,rest)
   if not complete:return
 rec(roots,rootS,list(range(len(faces))))
 result={'status':'UNTRUSTED diagnostic, no Lean exhaustion claimed','source':index,'N':N,'edges':sorted(es),'faces':faces,'roots':roots,'rootS':sorted(rootS),'forbidden':forbidden,'complete':complete,'statistics':dict(stats),'leaves':leaves,'seconds':time.monotonic()-start}
 if write:(HERE/(label or f'contacts-next{index}-at{center}.json')).write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps({k:v for k,v in result.items() if k not in ['leaves','edges','faces']}),flush=True)
 return result
if __name__=='__main__':
 for arg in sys.argv[1:] or ['0:1','1:1','2:1','3:1']:
  i,c=map(int,arg.split(':'));run(i,c)
