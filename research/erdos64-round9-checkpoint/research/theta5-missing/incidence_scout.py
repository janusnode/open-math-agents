"""Bounded support-incidence extension diagnostics; no ambient Lean claim."""
from pathlib import Path
from collections import Counter
import argparse,hashlib,json,sys,time
sys.dont_write_bytecode=True
import scout
HERE=Path(__file__).resolve().parent

def expand_at(seed,center,nodecap,deadline):
 adj={}
 for u,v in seed['edgesList']:adj.setdefault(u,set()).add(v);adj.setdefault(v,set()).add(u)
 old_n=len(adj);mate={int(v):w for v,w in seed['forcedMate'].items()};assert len(mate)==old_n
 color=scout.bipartition(adj);assert color is not None
 oldcycles={frozenset(c)for c in seed['C12']};assert len(oldcycles)==len(seed['C12'])
 nodes=0;complete=True;counts=Counter();residuals={};negative=[];old_neighbors=set(adj[center])
 def walk(path,used):
  nonlocal nodes,complete
  nodes+=1
  if nodes>nodecap or time.monotonic()>deadline:complete=False;return
  u=path[-1];closing=len(path)==12;is_m=(len(path)-1)%2==0
  choices=[path[0]]if closing else list(range(old_n))+[len(adj)]
  for v in choices:
   if (v in used and not closing)or v==u:continue
   if u<old_n and ((mate[u]==v)!=is_m):continue
   if v<old_n and ((mate[v]==u)!=is_m):continue
   fresh=v==len(adj);existing=(not fresh and v in adj[u])
   if not fresh and color[v]==color[u]:continue
   if not existing:
    if len(adj[u])>=3 or(not fresh and len(adj[v])>=3):continue
    if not fresh and scout.short_path(adj,u,v):continue
   if fresh:adj[v]=set();color[v]=1-color[u]
   if not existing:adj[u].add(v);adj[v].add(u)
   if closing:
    if frozenset(path)not in oldcycles:
     counts['completed_new_C12']+=1;a=scout.analyze(adj)
     assert len({frozenset(c)for c in a['C12']})==len(a['C12'])
     counts[a['rejection']or'residual']+=1
     pattern={'oldVertexCount':old_n,'oldContacts':[[i,v]for i,v in enumerate(path)if v<old_n],'freshPositions':[i for i,v in enumerate(path)if v>=old_n],'secondPortCase':'old-listed'if path[2]in old_neighbors else('old-unlisted'if path[2]<old_n else'fresh')}
     edges=[list(e)for e in sorted({tuple(sorted((x,y)))for x,ns in adj.items()for y in ns})]
     if not a['rejection']:
      a.update(newCycle=list(path),edgesList=edges,contactPattern=pattern)
      key=hashlib.sha256(json.dumps(a['edgesList']).encode()).hexdigest();residuals[key]=a
     else:negative.append({'newCycle':list(path),'edgesList':edges,'contactPattern':pattern,'witness':a['rejectionWitness']})
   else:walk(path+[v],used|{v})
   if not existing:adj[u].remove(v);adj[v].remove(u)
   if fresh:del adj[v];del color[v]
   if not complete:return
 m=mate[center]
 # Orient a new C12 as mate(center),center,next. The next may be an old
 # neighbor, an old unlisted ambient neighbor, or one fresh vertex.
 for b in list(range(old_n))+[old_n]:
  if b in [center,m]:continue
  fresh=b==old_n;existing=(not fresh and b in adj[center])
  if not fresh and color[b]==color[center]:continue
  if not existing:
   if len(adj[center])>=3 or(not fresh and len(adj[b])>=3):continue
   if not fresh and scout.short_path(adj,center,b):continue
  if not fresh and mate[b]==center:continue
  if fresh:adj[b]=set();color[b]=1-color[center]
  if not existing:adj[center].add(b);adj[b].add(center)
  walk([m,center,b],{m,center,b})
  if not existing:adj[center].remove(b);adj[b].remove(center)
  if fresh:del adj[b];del color[b]
  if not complete:break
 return {'center':center,'oldVertexCount':old_n,'nodes':nodes,'completeWithinFiniteEnumerator':complete,'counts':dict(counts),'residuals':list(residuals.values()),'negativeCandidates':negative,'knownSupportFamily':seed['C12']}

def choose_center(seed):
 degree=Counter(x for e in seed['edgesList']for x in e)
 supports={frozenset(c)for c in seed['C12']};assert len(supports)==len(seed['C12'])
 count=Counter(x for c in supports for x in c);bound=max(count.values())
 eligible=[v for v in degree if count[v]<bound]
 if not eligible:return None,{'uniformKnownC12SupportCount':bound}
 v=min(eligible,key=lambda x:(-degree[x],count[x],x))
 return v,{'lowerBoundAtEveryVertex':bound,'knownAtCenter':count[v],'centerDegreeInPatch':degree[v],'sourceVertices':[x for x,n in count.items()if n==bound]}

if __name__=='__main__':
 parser=argparse.ArgumentParser();parser.add_argument('--seconds',type=int,default=60);parser.add_argument('--input',default='stage2-*.json');parser.add_argument('--label',default='incidence-step1');args=parser.parse_args()
 initial=[];bindings={}
 for source in sorted(HERE.glob(args.input)):
  data=json.loads(source.read_text());bindings[source.name]=hashlib.sha256(source.read_bytes()).hexdigest()
  groups=[data]if'residuals'in data else data['results']
  for g,group in enumerate(groups):
   for i,r in enumerate(group.get('residuals',[])):r['ancestry']=[source.name,g,i];initial.append(r)
 results=[];counts=Counter();started=time.monotonic();deadline=started+args.seconds
 for index,seed in enumerate(initial):
  center,incidence=choose_center(seed)
  if center is None:results.append({'ancestry':seed['ancestry'],'uniformKnownTerminal':True,'residual':seed});continue
  result=expand_at(seed,center,200000,deadline);result.update(ancestry=seed['ancestry'],incidence=incidence);results.append(result);counts.update(result['counts'])
  print('input',index,seed['ancestry'],'center',center,'incidence',incidence,'nodes',result['nodes'],'complete',result['completeWithinFiniteEnumerator'],'counts',result['counts'],flush=True)
  if not result['completeWithinFiniteEnumerator']:break
  if sum(len(r.get('residuals',[]))for r in results)>1000:break
 summary={'status':'bounded Python diagnostics only','inputBindings':bindings,'inputStates':len(initial),'processedStates':len(results),'elapsedSeconds':time.monotonic()-started,'counts':dict(counts),'remainingStates':sum(len(r.get('residuals',[]))for r in results),'completeAmbientProof':False,'results':results}
 (HERE/(args.label+'.json')).write_text(json.dumps(summary,indent=2)+'\n')
 print('summary',{k:v for k,v in summary.items()if k!='results'},flush=True)
