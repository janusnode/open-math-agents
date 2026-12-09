"""Bounded finite theta5/missing-turn diagnostics, never a Lean theorem.

Retains theta3. A theta2, local full-turn witness, or inconsistent canonical
matching is a valid rejection only after using the corresponding ambient VT
missing-coverage bridge. Each saved graph is a partial maximum-degree3 graph.
Cycle enumeration follows the immutable R5 verifier, extended with a cutoff.
"""
from collections import Counter,deque
from itertools import combinations
from pathlib import Path
import argparse,hashlib,json,time

HERE=Path(__file__).resolve().parent

def expand(weighted):
 adj={i:set()for i in range(4)};n=4
 for u,v,length in weighted:
  chain=[u]+list(range(n,n+length-1))+[v];n+=length-1
  for a,b in zip(chain,chain[1:]):adj.setdefault(a,set()).add(b);adj.setdefault(b,set()).add(a)
 return adj

def edgekey(c):return frozenset(tuple(sorted((c[i],c[(i+1)%len(c)])))for i in range(len(c)))

def cycles(adj,cutoff=32):
 out={}
 for root in sorted(adj):
  def visit(path,used):
   u=path[-1]
   for v in sorted(adj[u]):
    if v==root and len(path)>=3:
     if path[1]<path[-1]:out[edgekey(path)]=tuple(path)
    elif v>root and v not in used and len(path)<cutoff:visit(path+[v],used|{v})
  visit([root],{root})
 return list(out.values())

def get_pairs(adj,c12):
 result={v:{}for v in adj if len(adj[v])==3}
 for c in c12:
  for i,v in enumerate(c):
   if v in result:
    pair=tuple(sorted((c[i-1],c[(i+1)%12])));result[v].setdefault(pair,[]).append(c)
 return result

def bipartition(adj):
 color={}
 for root in adj:
  if root in color:continue
  color[root]=0;q=deque([root])
  while q:
   u=q.popleft()
   for v in adj[u]:
    if v in color:
     if color[v]==color[u]:return None
    else:color[v]=1-color[u];q.append(v)
 return color

def analyze(adj):
 cs=cycles(adj);c12=[c for c in cs if len(c)==12];pairs=get_pairs(adj,c12)
 out={'vertices':len(adj),'edges':sum(map(len,adj.values()))//2,'bipartite':bipartition(adj)is not None,'cycleSpectrum':dict(sorted(Counter(map(len,cs)).items())),'C12':list(map(list,c12)),'fullTurnVertices':[v for v,ps in pairs.items()if len(ps)==3]}
 out['rejection']=next(('cycle'+str(n)for n in [3,4,5,6,7,8,9,10,11,16,32]if any(len(c)==n for c in cs)),None)
 if not out['rejection'] and not out['bipartite']:out['rejection']='nonbipartite'
 if not out['rejection'] and out['fullTurnVertices']:out['rejection']='full-turn'
 for c,d in combinations(c12,2):
  common=set(c)&set(d);shared=edgekey(c)&edgekey(d)
  if len(common)==3 and len(shared)==2:
   out['theta2Witness']=[list(c),list(d)]
   if not out['rejection']:out['rejection']='theta2-implies-coverage'
   break
 mate={};problem=[]
 def force(v,w):
  for a,b in [(v,w),(w,v)]:
   if a in mate and mate[a]!=b:problem.append([a,mate[a],b]);return
   mate[a]=b
 for v,ps in pairs.items():
  if len(ps)==2:
   common=set.intersection(*(set(k)for k in ps))
   if len(common)==1:force(v,next(iter(common)))
 for _ in range(len(c12)+1):
  before=len(mate)
  for c in c12:
   anchors=[i for i,v in enumerate(c)if v in mate]
   if not anchors:continue
   i=anchors[0];v=c[i];w=mate[v]
   if w not in [c[i-1],c[(i+1)%12]]:problem.append(['mate-off-cycle',v,w,list(c)]);continue
   start=i if w==c[(i+1)%12] else (i-1)%12
   for k in range(0,12,2):force(c[(start+k)%12],c[(start+k+1)%12])
  if len(mate)==before:break
 out['forcedMate']={str(v):w for v,w in sorted(mate.items())};out['mateConflicts']=problem
 if not out['rejection'] and problem:out['rejection']='canonical-mate-conflict'
 if out['rejection']:
  kind=out['rejection'];witness={'kind':kind}
  if kind.startswith('cycle'):
   size=int(kind[5:]);witness['cycle']=list(next(c for c in cs if len(c)==size))
  elif kind=='full-turn':
   v=out['fullTurnVertices'][0];witness.update(vertex=v,neighbors=sorted(adj[v]),turnCycles=[{'pair':list(k),'cycle':list(z[0])}for k,z in sorted(pairs[v].items())])
  elif kind=='theta2-implies-coverage':witness['cycles']=out['theta2Witness']
  elif kind=='canonical-mate-conflict':witness['conflicts']=problem
  out['rejectionWitness']=witness
 out['branchPairs']={str(v):{','.join(map(str,k)):len(z)for k,z in sorted(ps.items())}for v,ps in sorted(pairs.items())}
 return out

def stage1():
 result=[]
 # Every possible prefix length is included before rejection. This is finite
 # diagnostics of the displayed clean-intersection case, not its Lean bridge.
 for i in range(1,5):
  for j in range(1,7):
   if i+j>6:continue
   weighted=[(0,1,7),(0,2,i),(1,2,5-i),(0,3,j),(1,3,7-j),(2,3,12-i-j)]
   adj=expand(weighted);a=analyze(adj);a.update(i=i,j=j,weightedEdges=weighted,edgesList=[list(e)for e in sorted({tuple(sorted((u,v)))for u,ns in adj.items()for v in ns})]);result.append(a)
 (HERE/'stage1.json').write_text(json.dumps({'scope':'All displayed E-prefix i<5,j>=1,i+j<=6; no theta3 exclusion. Unformalized contact classification.','results':result},indent=2)+'\n')
 print('stage1 survivors',[(r['i'],r['j'],r['vertices'],r['cycleSpectrum'])for r in result if not r['rejection']],flush=True)
 return result

def short_path(adj,start,end,bound=10):
 q=deque([(start,0)]);seen={start}
 while q:
  u,d=q.popleft()
  if u==end:return True
  if d==bound:continue
  for v in adj[u]:
   if v not in seen:seen.add(v);q.append((v,d+1))
 return False

def extend(seed,nodecap=250000,seconds=40):
 adj={}
 for u,v in seed['edgesList']:adj.setdefault(u,set()).add(v);adj.setdefault(v,set()).add(u)
 old_n=len(adj);mate={int(v):w for v,w in seed['forcedMate'].items()};assert len(mate)==old_n
 color=bipartition(adj);assert color is not None
 oldcycles={edgekey(c)for c in seed['C12']};pairs=get_pairs(adj,[tuple(c)for c in seed['C12']])
 # At branch1 the current two covered types each have one cycle. Transitivity
 # of a repeated turn at an interior theta vertex forces another cycle using
 # one of these types, unless the third type gives a full-turn contradiction.
 center=1;targets=[p for p,cs in pairs[center].items()if len(cs)==1];assert len(targets)==2
 counts=Counter();residuals=[];nodes=0;started=time.monotonic();complete=True
 def walk(path,used,first_m):
  nonlocal nodes,complete
  nodes+=1
  if nodes>nodecap or time.monotonic()-started>seconds:complete=False;return
  u=path[-1];closing=len(path)==12;idx=len(path)-1;is_m=first_m==(idx%2==0)
  choices=[path[0]]if closing else list(range(old_n))+[len(adj)]
  for v in choices:
   if (v in used and not closing)or v==u:continue
   if u<old_n and ((mate[u]==v)!=is_m):continue
   if v<old_n and ((mate[v]==u)!=is_m):continue
   fresh=v==len(adj);existing=(not fresh and v in adj[u])
   if not fresh and color[v]==color[u]:continue
   if not existing:
    if len(adj[u])>=3 or(not fresh and len(adj[v])>=3):continue
    if not fresh and short_path(adj,u,v):continue
   if fresh:adj[v]=set();color[v]=1-color[u]
   if not existing:adj[u].add(v);adj[v].add(u)
   if closing:
    key=edgekey(path)
    if key not in oldcycles:
     counts['completed_new_C12']+=1;a=analyze(adj);counts[a['rejection']or'residual']+=1
     if not a['rejection']:
      a.update(newCycle=list(path),edgesList=[list(e)for e in sorted({tuple(sorted((x,y)))for x,ns in adj.items()for y in ns})]);residuals.append(a)
   else:walk(path+[v],used|{v},first_m)
   if not existing:adj[u].remove(v);adj[v].remove(u)
   if fresh:del adj[v];del color[v]
   if not complete:return
 for a,b in sorted(targets):
  walk([a,center,b],{a,center,b},mate[center]==a)
  if not complete:break
 out={'seedPrefixes':[seed['i'],seed['j']],'seedWeightedEdges':seed['weightedEdges'],'center':center,'targetPairs':[list(k)for k in sorted(targets)],'nodeCap':nodecap,'timeCapSeconds':seconds,'nodes':nodes,'elapsedSeconds':time.monotonic()-started,'completeWithinThisFiniteEnumerator':complete,'counts':dict(counts),'residuals':residuals,'scope':'All canonical new C12 images at the two specified ordered turns extending the fixed partial graph, respecting fixed matching, maxdegree3 and girth>=12; no ambient theorem or VT completion is claimed.'}
 (HERE/('stage2-'+str(seed['i'])+'-'+str(seed['j'])+'.json')).write_text(json.dumps(out,indent=2)+'\n')
 print('stage2',out['seedPrefixes'],'nodes',nodes,'complete',complete,'counts',dict(counts),'seconds',round(out['elapsedSeconds'],3),flush=True)
 return out

if __name__=='__main__':
 parser=argparse.ArgumentParser();parser.add_argument('--stage2',action='store_true');parser.add_argument('--seconds',type=int,default=40);parser.add_argument('--nodecap',type=int,default=250000);args=parser.parse_args()
 seeds=stage1()
 if args.stage2:
  for s in seeds:
   if not s['rejection']:extend(s,args.nodecap,args.seconds)
