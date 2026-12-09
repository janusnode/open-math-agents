"""Bounded untrusted odd-face-pattern enumeration for the checked OddContact API.

K0=root,K1=mate(root); every nonempty common interval starts at even K index
and along a matching edge on its old face. Lengths1/3/5, either orientation,
and disjointness are retained. Only injective exact-assignment compatibility
is used while merging faces. Active new labels are n+K-position, with gaps.
"""
from pathlib import Path
from collections import Counter
import argparse,hashlib,json,sys,time
sys.dont_write_bytecode=True
import scout,incidence_scout
HERE=Path(__file__).resolve().parent

def adjacency(edges):
 a={}
 for u,v in edges:a.setdefault(u,set()).add(v);a.setdefault(v,set()).add(u)
 return a

def patterns(face,mate):
 phase=0 if mate[face[0]]==face[1] else 1
 out=[(None,)*12]
 for length in [1,3,5]:
  for t in range(0,12,2):
   for s in range(12):
    for flip in [False,True]:
     if ((s-1)%2 if flip else s%2)!=phase:continue
     p=[None]*12
     for r in range(length+1):p[(t+r)%12]=face[(s-r if flip else s+r)%12]
     out.append(tuple(p))
 return list(dict.fromkeys(out))

def merge(m,seen,n,support):
 result=[]
 for a,b in zip(m,n):
  if a is not None and b is not None and a!=b:return None
  if a in support and b!=a:return None
  if b in seen and a!=b:return None
  result.append(a if a is not None else b)
 known=[v for v in result if v is not None]
 if len(set(known))!=len(known):return None
 return tuple(result)

def partial_valid(m,g,c,r,dist):
 for i,u in enumerate(m):
  if u is not None and c[u]!=(c[r]^(i%2)):return False
 ex={}
 for i,u in enumerate(m):
  v=m[(i+1)%12]
  if u is None or v is None or v in g[u]:continue
  ex.setdefault(u,set()).add(v);ex.setdefault(v,set()).add(u)
 if not all(len(g[u])+len(vs)<=3 for u,vs in ex.items()):return False
 known=[(i,u)for i,u in enumerate(m)if u is not None]
 for a,(i,u)in enumerate(known):
  for j,v in known[a+1:]:
   d=min((j-i)%12,(i-j)%12);h=dist[u][v]
   if h+d<12 and h!=d:return False
 return True

def all_distances(g):
 out={}
 for root in g:
  d={root:0};q=[root]
  for u in q:
   for v in g[u]:
    if v not in d:d[v]=d[u]+1;q.append(v)
  out[root]=d
 return out

def star_cases(seed,root):
 old=adjacency(seed['edgesList']);base_n=len(old);mate={int(k):v for k,v in seed['forcedMate'].items()}
 if len(old[root])==3:return[{'kind':'saturated','edges':seed['edgesList'],'n':base_n,'star':None}]
 assert len(old[root])==2
 result=[]
 for w in list(range(base_n))+[base_n]:
  if w==root or w in old[root]:continue
  if w<base_n and len(old[w])>=3:continue
  edges=seed['edgesList']+[[root,w]]
  # These root-edge cases remain in the result even when immediately invalid;
  # a concrete cycle/color/degree witness will reject them before face merging.
  result.append({'kind':'fresh'if w==base_n else'old-unlisted','edges':edges,'n':base_n+(w==base_n),'star':w})
 return result

def positive_witness(adj,seed,labels):
 degree4=next((v for v,ns in adj.items()if len(ns)>3),None)
 if degree4 is not None:return{'kind':'degree4','vertex':degree4,'neighbors':sorted(adj[degree4])[:4]}
 cs=scout.cycles(adj,cutoff=len(adj))
 bad=next((c for c in cs if len(c)<12 or len(c)%2 or len(c)in[16,32]),None)
 if bad:return{'kind':'cycle'+str(len(bad)),'cycle':list(bad)}
 c12=[c for c in cs if len(c)==12];pairs=scout.get_pairs(adj,c12)
 v=next((v for v,ps in pairs.items()if len(ps)==3),None)
 if v is not None:return{'kind':'full-turn','vertex':v,'neighbors':sorted(adj[v]),'turnCycles':[{'pair':list(k),'cycle':list(z[0])}for k,z in sorted(pairs[v].items())]}
 mate={int(k):v for k,v in seed['forcedMate'].items()}
 for i,v in enumerate(labels):
  if v in mate:
   required=labels[(i+1 if i%2==0 else i-1)%12]
   if mate[v]!=required:return{'kind':'old-mate-conflict','vertex':v,'mate':mate[v],'requiredByNewCycle':required,'cycleIndex':i}
 return None

def enumerate_one(seed,root,deadline,leaf_cap=1000,state_cap=50000):
 base_n=seed['vertices'];mate={int(k):v for k,v in seed['forcedMate'].items()};faces=[tuple(c)for c in seed['C12']]
 assert len({frozenset(c)for c in faces})==len(faces)
 original=adjacency(seed['edgesList']);all_leaves=[];prerejected=[];projected=set();complete=True
 for star_index,star in enumerate(star_cases(seed,root)):
  graph=adjacency(star['edges']);n=star['n'];color=scout.bipartition(graph);dist=all_distances(graph)
  early=positive_witness(graph,seed,[])
  if early:prerejected.append({'star':star,'witness':early});continue
  neighbors=sorted(graph[root]);assert len(neighbors)==3
  root_s=frozenset([root,*neighbors])
  ordered=sorted(faces,key=lambda c:(-len(set(c)&root_s),c))
  assert root_s|frozenset(v for c in faces for v in c)==frozenset(range(n))
  for port in neighbors:
   if port==mate[root]:continue
   m=[None]*12;m[0]=root;m[1]=mate[root];m[11]=port
   states={tuple(m)};seen=root_s;stage_counts=[]
   for face in ordered:
    support=frozenset(face);pool=patterns(face,mate);next_states=set()
    for state in states:
     for p in pool:
      merged=merge(state,seen,p,support)
      if merged is not None and partial_valid(merged,graph,color,root,dist):next_states.add(merged)
     if time.monotonic()>deadline:complete=False;break
    states=next_states;seen=seen|support;stage_counts.append(len(states))
    if not complete or len(states)>state_cap:complete=False;break
   if not complete:break
   for contact in sorted(states,key=lambda m:tuple(-1 if x is None else x for x in m)):
    # The star may be a genuinely new ambient neighbor outside the old patch;
    # project that label back to 'none' for comparison to the rank-labelled DFS.
    projection=tuple(x if x is not None and x<base_n else None for x in contact);projected.add(projection)
    labels=[x if x is not None else n+i for i,x in enumerate(contact)]
    edges={tuple(sorted(e))for e in star['edges']}
    edges.update(tuple(sorted((labels[i],labels[(i+1)%12])))for i in range(12))
    a=adjacency(edges);witness=positive_witness(a,seed,labels)
    all_leaves.append({'starIndex':star_index,'starKind':star['kind'],'starLabel':star['star'],'oldLabelCount':n,'root':root,'mate':mate[root],'portAt11':port,'rootS':sorted(root_s),'faceOrder':list(map(list,ordered)),'stageStateCounts':stage_counts,'contact':list(contact),'projectionToOriginalOldLabels':list(projection),'labels':labels,'activeLabels':sorted(a),'edgesList':list(map(list,sorted(edges))),'witness':witness})
    if len(all_leaves)>leaf_cap:complete=False;break
   if not complete:break
  if not complete:break
 return{'complete':complete,'leaves':all_leaves,'preRejectedStarCases':prerejected,'projectedContactCount':len(projected),'projected':projected}

def rows():
 result=[]
 initial=json.loads((HERE/'theta5-initial-seed.json').read_text());result.append(('theta5-seed',initial,0))
 stage1=json.loads((HERE/'stage1.json').read_text())['results']
 for s in stage1:
  if not s['rejection']:result.append((f'stage2-{s["i"]}-{s["j"]}',s,1))
 inc1=json.loads((HERE/'incidence-step1.json').read_text())
 for i,g in enumerate(inc1['results']):
  fn,_,j=g['ancestry'];s=json.loads((HERE/fn).read_text())['residuals'][j];result.append((f'incidence1-{i}',s,g['center']))
 inc2=json.loads((HERE/'incidence-step2.json').read_text())
 for i,g in enumerate(inc2['results']):
  _,group,j=g['ancestry'];s=inc1['results'][group]['residuals'][j];result.append((f'incidence2-{i}',s,g['center']))
 return result

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--case',default='theta5-seed');p.add_argument('--all',action='store_true');p.add_argument('--seconds',type=int,default=55);args=p.parse_args();start=time.monotonic();deadline=start+args.seconds
 for name,seed,root in rows():
  if not args.all and name!=args.case:continue
  r=enumerate_one(seed,root,deadline);projection=r.pop('projected');dfs=incidence_scout.expand_at(seed,root,200000,deadline)
  expected=set()
  for c in dfs['residuals']+dfs['negativeCandidates']:
   e=c['newCycle'];k=[e[(1-i)%12]for i in range(12)];expected.add(tuple(x if x<seed['vertices']else None for x in k))
  missing=expected-projection;extra=projection-expected
  r.update(case=name,root=root,seedEdges=seed['edgesList'],seedFaces=seed['C12'],seedMate=seed['forcedMate'],baseOldLabelCount=seed['vertices'],seconds=time.monotonic()-start,dfsComplete=dfs['completeWithinFiniteEnumerator'],dfsContactCount=len(expected),missingDFSCandidates=list(map(list,missing)),extraProjectedContactCount=len(extra),unwitnessedLeaves=sum(z['witness']is None for z in r['leaves']),witnessCounts=dict(Counter(z['witness']['kind']if z['witness']else'residual'for z in r['leaves'])))
  (HERE/('facesl-'+name+'.json')).write_text(json.dumps(r,indent=2)+'\n')
  print({k:v for k,v in r.items()if k not in ['leaves','preRejectedStarCases','seedEdges','seedFaces','seedMate','missingDFSCandidates']},'missing',len(missing),flush=True)
  if not r['complete']or not dfs['completeWithinFiniteEnumerator']or time.monotonic()>deadline:break
