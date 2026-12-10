"""Untrusted data generation for ONLY k4NextGraph false true.

The emitted Lean kernel checks, not this program, establish exhaustive finite
claims. Uses exact fixed face ordering, rooted pattern order, and positive
necessary filters matching CoveredContact and OddContact definitions.
"""
from pathlib import Path
from collections import deque,Counter
import itertools,json,sys,time,importlib.util
import scout_firstlast as F
HERE=Path(__file__).resolve().parent
DIGITS='0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_'
FILES=['contacts-next3-at1.json','depth2-next3-leaf1.json','depth2-next3-leaf6.json','depth2-next3-leaf9.json','depth2-next3-leaf10.json','depth3-next3-leaf1-434.json','depth3-next3-leaf6-94.json','depth3-next3-leaf6-176.json','depth3-next3-leaf10-63.json','depth3-next3-leaf10-103.json']
ROWS=[json.loads((HERE/f).read_text()) for f in FILES]
EDGES=[{tuple(x) for x in r['edges']} for r in ROWS]
SIGS={tuple(sorted(e)):i for i,e in enumerate(EDGES)}
LENGTHS=[1,2,3,6]
def edgeslit(es):return '['+','.join(f'({a},{b})' for a,b in sorted(es))+']'
def vec(xs):return '!['+','.join(map(str,xs))+']'
def listlit(xs):return '['+','.join(map(str,xs))+']'
def compact(es):
 codes=sorted({x for e in es for x in e}); mp={v:i for i,v in enumerate(codes)}
 return {tuple(sorted((mp[u],mp[v]))) for u,v in es},codes

def enumerate_row(row,order=None,stop=None,initial=None,support=None):
 es={tuple(x) for x in row['edges']};ad=F.adjacency(es)
 n=row['N'];faces=row['faces'];center=int(row['roots']['1']);root={int(i):u for i,u in row['roots'].items()};S0=set(row['rootS'])
 dist=[]
 for u in range(n):
  ds={u:0};q=deque([u])
  while q:
   x=q.popleft()
   for y in sorted(ad[x]):
    if y not in ds:ds[y]=ds[x]+1;q.append(y)
  assert len(ds)==n;dist.append([ds[v] for v in range(n)])
 def patterns(A,m):
  anchor=next(((i,j) for i in range(12) for j in range(12) if m.get(i)==A[j]),None)
  if anchor is None:
   yield {}
   for t in range(12):
    for s in range(12):
     for flip in [False,True]:
      for L in LENGTHS:yield {(t+d)%12:A[(s-d if flip else s+d)%12] for d in range(L+1)}
  else:
   i,j=anchor
   for L in LENGTHS:
    for flip in [False,True]:
     for d in range(L+1):
      t=(i-d)%12;s=(j+d if flip else j-d)%12
      yield {(t+k)%12:A[(s-k if flip else s+k)%12] for k in range(L+1)}
 def merge(m,S,p,T):
  for i in range(12):
   u=m.get(i);v=p.get(i)
   if u is not None and v is not None and u!=v:return
   if u is not None and u in T and v!=u:return
   if v is not None and v in S and u!=v:return
  return m|p
 def prune(m):
  for i,u in m.items():
   if len(ad[u]|{m[j] for j in [(i-1)%12,(i+1)%12] if j in m})>3:return False
  for i,u in m.items():
   if (dist[center][u]+i)%2!=1:return False
  for i,u in m.items():
   for j,v in m.items():
    d=(j-i)%12;length=dist[u][v]
    if d<=6 and length+d<12 and length!=d:return False
  return True
 def step(states,S,A):
  T=set(A);out=[]
  for m in states:
   for p in patterns(A,m):
    new=merge(m,S,p,T)
    if new is not None and prune(new):out.append(new)
  return out
 # Greedy global fixed order minimizes the next frontier. It is merely an
 # offline choice of which existing cycle copy to list first, never a prune.
 states=[root if initial is None else initial];S=S0 if support is None else set(support);remaining=list(range(len(faces))) if order is None else list(order);fixed=[];sizes=[]
 while remaining:
  if stop is not None and len(fixed)>=stop:break
  if order is None:
   candidates=[(len(out),j,out) for j in remaining for out in [step(states,S,faces[j])]]
   _,j,states=min(candidates,key=lambda x:(x[0],x[1]))
  else:
   j=order[len(fixed)];states=step(states,S,faces[j])
  fixed.append(j);remaining.remove(j);S|=set(faces[j]);sizes.append(len(states))
  if len(states)>100000:raise RuntimeError('explicit finite frontier cap')
 if not remaining:assert S==set(range(n))
 states=[m for m in states if prune(m)]
 return fixed,sizes,states,dist

def encodecert(cert):
 tag=cert[0]
 if tag=='degree4':return 'D'+DIGITS[cert[1]]+''.join(DIGITS[v] for v in cert[2])
 if tag=='theta5':return 'T'+''.join(DIGITS[v] for v in cert[1]+cert[2])
 c=cert[1];L=len(c)
 kind='C' if L in [16,32] else 'S' if L<12 else 'O'
 return kind+DIGITS[L]+''.join(DIGITS[v] for v in c)

def produce_data(index):
 row=ROWS[index];es=EDGES[index];n=row['N']
 order,sizes,states,dist=enumerate_row(row,order=([0,4,3,2,5] if index in [1,2,3] else [0,4,3,5,2] if index==4 else None))
 # Every exact enumeration leaf is checked independently. Cache only positive
 # certificates for identical contact assignments, retaining duplicate leaves.
 cache={};stream='';stats=Counter();leaves=[]
 F.START=time.monotonic();F.LIMIT=600
 for m in states:
  key=tuple(m.get(i) for i in range(12))
  if key not in cache:
   labels=[m.get(i,n+i) for i in range(12)]
   extension=es|{tuple(sorted((labels[i],labels[(i+1)%12]))) for i in range(12)}
   cert=F.extension_cert(extension)
   if cert:text=encodecert(cert);kind=cert[0]
   else:
    target,codes=compact(extension);targetid=SIGS.get(tuple(sorted(target)))
    if targetid is None:raise RuntimeError(f'NEW residual row{index} {key}')
    assert targetid>index
    relative=targetid-index-1
    text='N'+DIGITS[relative]+''.join(DIGITS[v] for v in codes);kind=f'next{targetid}'
   cache[key]=(text,kind)
  text,kind=cache[key];stream+=text;stats[kind]+=1
  leaves.append({'contact':list(key),'certificate':text,'kind':kind})
 out={'status':'UNTRUSTED exact fixed-order generator; requires Lean kernel checks','row':index,'source':FILES[index],'N':n,'faceOrder':order,'frontierSizes':sizes,'leaves':leaves,'leafCount':len(leaves),'uniqueContacts':len(cache),'statistics':dict(stats),'stream':stream}
 (HERE/f'C3Row{index:02d}-data.json').write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps({k:v for k,v in out.items() if k not in ['leaves','stream']}),flush=True)
 return out

def catalogue():
 s='import CoveredActualRow\nnamespace C3Targets\nopen OddContact\n'
 for i,r in enumerate(ROWS):
  s+=f'def edges{i:02d} : List (ℕ × ℕ) := {edgeslit(EDGES[i])}\n'
 s+='def targets : List NextTarget := ['+','.join(f'⟨{r["N"]},edges{i:02d}⟩' for i,r in enumerate(ROWS))+']\nend C3Targets\n'
 (HERE/'C3Targets.lean').write_text(s)

def row_source(index,data):
 row=ROWS[index];n=row['N'];es=EDGES[index];ns=f'C3Meta{index:02d}';faces=[row['faces'][i] for i in data['faceOrder']]
 helper=HERE.parents[0]/'local-audit/implementation/oracle_metadata.py'
 spec=importlib.util.spec_from_file_location('oracle_meta',helper);mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
 metadata=mod.build_metadata(n,es)
 codes=[int(x) for x in metadata['nextHopPackedDecimal']];d=metadata['distanceLiteral'];ad=F.adjacency(es)
 template=(HERE.parents[0]/'local-audit/implementation/PackedOracle40LocalProfile.lean').read_text()
 core=template[template.index('def next '):template.index('#print axioms distance_zero')].replace('40',str(n))
 s=f'import C3Targets\nimport PackedTraceSoundness\nnamespace {ns}\nopen SimpleGraph Function OddContact Fin.NatCast\n'
 s+=f'abbrev edges := C3Targets.edges{index:02d}\nabbrev H := natEdgeGraph {n} edges\n'
 s+=f'def codes : Fin {n} → ℕ := {vec(codes)}\n'
 s+=f'def distance : Fin {n} → Fin {n} → ℕ := {vec([vec(x) for x in d])}\n'
 s+=f'def oracle : Fin {n} → Fin {n} → Option (List (Fin {n})) := packedTraceOracle (by decide) codes\n'
 s+=f'def lengths (u v : Fin {n}) : Option ℕ := some (distance u v)\n'
 s+=core
 s+=f'def center : Fin {n} := {row["roots"]["1"]}\ndef portP : Fin {n} := {row["roots"]["0"]}\ndef portQ : Fin {n} := {row["roots"]["2"]}\ndef unused : Fin {n} := {row["forbidden"][0]}\n'
 s+=f'def S : Finset (Fin {n}) := '+'{'+','.join(map(str,row['rootS']))+'}\n'
 s+=f'def facesData : Fin {len(faces)} → Fin 12 → Fin {n} := {vec([vec(x) for x in faces])}\n'
 s+='set_option maxRecDepth 100000 in\ntheorem faces_injective : ∀ i, Injective (facesData i) := by decide\n'
 s+='set_option maxRecDepth 100000 in\ntheorem faces_next : ∀ i j, H.Adj (facesData i j) (facesData i (j+1)) := by decide\n'
 s+=f'def faceCopy (i : Fin {len(faces)}) : (cycleGraph 12).Copy H := copyOfNext H (facesData i) (faces_injective i) (faces_next i)\n'
 s+=f'def faces : List ((cycleGraph 12).Copy H) := (List.finRange {len(faces)}).map faceCopy\n'
 s+=f'def neighbors : Fin {n} → Finset (Fin {n}) := '+vec(['{'+','.join(map(str,sorted(ad[i])))+'}' for i in range(n)])+'\n'
 s+='set_option maxRecDepth 100000 in\ntheorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := by decide\n'
 s+='set_option maxRecDepth 100000 in\ntheorem bounds : ∀ e∈edges, e.1<'+str(n)+' ∧ e.2<'+str(n)+' ∧ e.1≠e.2 := by decide\n'
 s+='theorem adjP : H.Adj portP center := by decide\ntheorem adjQ : H.Adj center portQ := by decide\ntheorem adjUnused : H.Adj center unused := by decide\ntheorem ports_ne : portP≠portQ := by decide\ntheorem unusedP : unused≠portP := by decide\ntheorem unusedQ : unused≠portQ := by decide\n'
 s+='set_option maxRecDepth 100000 in\ntheorem S_eq : S=insert unused (CoveredContact.assignmentSupport (CoveredContact.rootContact portP center portQ)) := by decide\n'
 s+='set_option maxRecDepth 100000 in\ntheorem cover : CoveredContact.supportAfter S (CoveredContact.faceFunctions faces)=Finset.univ := by decide\n'
 s+='theorem face_miss : ∀ A∈faces, ∃ (i : Fin 12) (u : Fin '+str(n)+'), CoveredContact.rootContact portP center portQ i=some u ∧ u∉Set.range A := by\n  intro A hA\n  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA\n  fin_cases j\n'
 for A in faces:
  w=next(k for k in range(3) if row['roots'][str(k)] not in A)
  name=['portP','center','portQ'][w]
  s+=f'  · exact ⟨{w},{name},by decide,by decide⟩\n'
 s+='#print axioms oracle_valid\n#print axioms lengths_valid\n#print axioms cover\n#print axioms face_miss\nend '+ns+'\n'
 (HERE/f'C3Meta{index:02d}.lean').write_text(s)
 # Character blocks are pure data. The kernel checker consumes every decoded
 # byte and must return exactly an empty tail.
 stream=data['stream'];blocks=[]
 for off in range(0,len(stream),64):
  block=stream[off:off+64];code=sum(ord(c)*128**j for j,c in enumerate(block));blocks.append((len(block),code))
 s=f'import C3Meta{index:02d}\nimport CoveredEncodedInput\nnamespace C3Check{index:02d}\nopen CoveredContact OddContact\nopen C3Meta{index:02d}\n'
 s+=f'def targets := C3Targets.targets.drop {index+1}\ndef input : List Char := encodedInput '+str(blocks).replace(' ','')+'\n'
 s+='set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 8000000 in\ntheorem checked : checkEnumeration targets edges (allNecessaryPrune neighbors center lengths) S (rootContact portP center portQ) (CoveredContact.faceFunctions faces) input=some [] := by decide\n'
 s+='#print axioms checked\nend C3Check'+f'{index:02d}\n'
 (HERE/f'C3Check{index:02d}.lean').write_text(s)

if __name__=='__main__':
 catalogue()
 for arg in sys.argv[1:] or ['0']:
  i=int(arg);data=produce_data(i);row_source(i,data)
