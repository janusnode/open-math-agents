"""Bounded untrusted exact-contact diagnostic for the saturated theta3 K4.
No search output is a proof. The Lean module separately proves the23-star copy.
"""
from pathlib import Path
from collections import deque,Counter
import json,time,hashlib
HERE=Path(__file__).resolve().parent
A=list(range(12));B=[0,1,2,3]+list(range(12,20))
faces=[A,B,[0,11,10,9,8,7,6,20,21,17,18,19],
       [3,4,5,6,20,21,17,16,15,14,13,12],
       [0,1,2,3,4,5,6,20,21,17,18,19]]
edges=set(tuple(sorted((c[i],c[(i+1)%12]))) for c in faces for i in range(12))|{(1,22)}
adj={i:set() for i in range(23)}
for u,v in edges:adj[u].add(v);adj[v].add(u)
dists={}
for root in adj:
 d={root:0};q=deque([root])
 while q:
  u=q.popleft()
  for v in adj[u]:
   if v not in d:d[v]=d[u]+1;q.append(v)
 dists[root]=d
allowed=(1,2,3,6)
patterns=[]
for C in faces:
 ps=[{}]
 for L in allowed:
  for t in range(12):
   for s in range(12):
    for flip in (-1,1):ps.append({(t+j)%12:C[(s+flip*j)%12] for j in range(L+1)})
 patterns.append(ps)
def merge(m,S,p,T):
 for i,u in m.items():
  if u in T and p.get(i)!=u:return
 for i,u in p.items():
  if (i in m and m[i]!=u) or (u in S and m.get(i)!=u):return
 return m|p

def prune(m):
 if any((dists[1][u]+i)%2!=1 for i,u in m.items()):return False
 for i,u in m.items():
  ns=adj[u]|{m[j] for j in ((i-1)%12,(i+1)%12) if j in m}
  if len(ns)>3:return False
 for i,u in m.items():
  for j,v in m.items():
   delta=(j-i)%12
   if delta<=6:
    d=dists[u][v]
    if d+delta<12 and d!=delta:return False
 return True

def cycles(es):
 ad={}
 for u,v in es:ad.setdefault(u,set()).add(v);ad.setdefault(v,set()).add(u)
 found=[]
 for start in sorted(ad):
  def rec(path,seen):
   u=path[-1]
   for v in ad[u]:
    if v==start and len(path)>=3:
     if path[1]<path[-1]:found.append(path[:])
    elif v>start and v not in seen and len(path)<32:rec(path+[v],seen|{v})
  rec([start],{start})
 return found

def theta5(cs):
 for aidx,a in enumerate(cs):
  sa=set(a)
  for b in cs[aidx+1:]:
   common=sa&set(b)
   if len(common)!=6:continue
   n=sum(a[i] in common and a[(i+1)%12] in common for i in range(12))
   m=sum(b[i] in common and b[(i+1)%12] in common for i in range(12))
   if n==m==5:return [a,b]
 return None
stats=Counter();survivors=[];rejections=[];start=time.monotonic();complete=True

def visit(m):
 stats['leaves']+=1
 C=[];fresh=23
 for i in range(12):
  if i in m:C.append(m[i])
  else:C.append(fresh);fresh+=1
 es=edges|set(tuple(sorted((C[i],C[(i+1)%12]))) for i in range(12))
 ad={}
 for u,v in es:ad.setdefault(u,set()).add(v);ad.setdefault(v,set()).add(u)
 if max(map(len,ad.values()))>3:stats['degree4']+=1;return
 cs=cycles(es);bad=next((c for c in cs if len(c)<12 or len(c)%2 or len(c)==16),None)
 if bad:stats['forbidden_cycle']+=1;rejections.append({'C':C,'witness':bad});return
 c32=next((c for c in cs if len(c)==32),None)
 if c32:stats['C32']+=1;rejections.append({'C':C,'witness':c32});return
 t5=theta5([c for c in cs if len(c)==12])
 if t5:stats['theta5']+=1;rejections.append({'C':C,'theta5':t5});return
 stats['survivors']+=1
 if len(survivors)<30:survivors.append({'C':C,'edges':sorted(es),'cycle_spectrum':dict(Counter(map(len,cs)))})

def rec(m,S,remaining):
 global complete
 if time.monotonic()-start>50 or stats['leaves']>=10000:complete=False;return
 stats['nodes']+=1
 if not remaining:visit(m);return
 # Prefer a face containing most forced labels, then fewer fitting patterns.
 ix=max(remaining,key=lambda j:len(set(faces[j])&set(m.values())))
 T=set(faces[ix]);rest=[j for j in remaining if j!=ix]
 for p in patterns[ix]:
  stats['candidate_patterns']+=1
  nm=merge(m,S,p,T)
  if nm is None:continue
  stats['compatible']+=1
  if not prune(nm):continue
  rec(nm,S|T,rest)
  if not complete:return
rec({0:0,1:1,2:22},{0,1,22},list(range(len(faces))))
result={'status':'UNTRUSTED bounded Python diagnostic; no Lean proof claimed','complete':complete,'seconds':time.monotonic()-start,'allowed_overlap_lengths':list(allowed),'turn':[0,1,22],'statistics':dict(stats),'survivors_first30':survivors,'rejections':rejections,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
(HERE/'K4-EXTENSION-SCOUT.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ['survivors_first30','rejections']}))
