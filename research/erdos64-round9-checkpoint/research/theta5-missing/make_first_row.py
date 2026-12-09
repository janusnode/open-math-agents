from pathlib import Path
from collections import deque
import hashlib,json,sys
sys.dont_write_bytecode=True
import face_enumerator as base
import face_enumerator_length as filt
HERE=Path(__file__).resolve().parent

def path_matrix(g):
 result=[]
 for u in range(len(g)):
  paths={u:[u]};q=deque([u])
  while q:
   v=q.popleft()
   for w in sorted(g[v]):
    if w not in paths:paths[w]=paths[v]+[w];q.append(w)
  result.append([paths[v]for v in range(len(g))])
 return result

def pool(face,m):
 a=next(((i,j)for i in range(12)for j in range(12)if m[i]==face[j]),None)
 if a is None:return[None]+[(t,s,f,k)for t in range(12)for s in range(12)for f in[False,True]for k in range(3)]
 i,j=a
 return[((i-d)%12,(j+d if f else j-d)%12,f,k)for k in range(3)for f in[False,True]for d in range([1,3,5][k]+1)]

def assignment(face,p):
 if p is None:return(None,)*12
 t,s,f,k=p
 return tuple(face[(s-((i-t)%12)if f else s+((i-t)%12))%12]if(i-t)%12<=[1,3,5][k]else None for i in range(12))

def ordered_stream(g,faces,mate,root,port):
 color=filt.scout.bipartition(g);dist=filt.all_distances(g);m=[None]*12;m[0]=root;m[1]=mate[root];m[11]=port
 def visit(s,m,index):
  if index==len(faces):return[m]if filt.partial_valid(m,g,color,root,dist)else[]
  face=faces[index];support=frozenset(face);phase=0 if mate[face[0]]==face[1]else 1;out=[]
  for p in pool(face,m):
   if p is not None and(p[0]%2 or((p[1]-1)%2 if p[2]else p[1]%2)!=phase):continue
   n=base.merge(m,s,assignment(face,p),support)
   if n is not None and filt.partial_valid(n,g,color,root,dist):out+=visit(s|support,n,index+1)
  return out
 return visit(frozenset([root,*g[root]]),tuple(m),0)

def vec(xs):return'!['+','.join(xs)+']'
def lst(xs):return'['+','.join(map(str,xs))+']'
def contact(m):return vec(['none'if x is None else'some '+str(x)for x in m])

if __name__=='__main__':
 src=HERE/'facesl-stage2-1-2.json';d=json.loads(src.read_text());g=base.adjacency(d['seedEdges']);n=len(g);root=d['root'];mate={int(u):v for u,v in d['seedMate'].items()};anchor=mate[root];faces=[tuple(c)for c in d['leaves'][0]['faceOrder']];paths=path_matrix(g)
 assert all(mate[c[0]]==c[1]for c in faces)
 streams={str(p):ordered_stream(g,faces,mate,root,p)for p in sorted(g[root])if p!=anchor}
 for p,cs in streams.items():
  observed=[tuple(x['contact'])for x in d['leaves']if x['portAt11']==int(p)];assert set(cs)==set(observed)and len(cs)==len(observed)
 out=['import InitialPatchModelsStandalone','import OddAllPrunes','import OddRowRoots','','namespace ThetaFiveMissing.RowPrefix12Data','open SimpleGraph Function OddContact','open Fin.NatCast','abbrev H := InitialPatches.Prefix12.graph','def center : Fin 26 := 1','def anchor : Fin 26 := 10','def neighbors : Fin 26 → Finset (Fin 26) := '+vec(['{'+','.join(map(str,sorted(g[u])))+'}'for u in range(n)]),'']
 for i,c in enumerate(faces):out += [f'def face{i}Labels : Fin 12 → Fin 26 := '+vec(list(map(str,c))),f'def face{i} : (cycleGraph 12).Copy H :=',f'  copyOfNext (n := 10) H face{i}Labels (by decide) (by decide)','']
 out += ['def faceCopies : List ((cycleGraph 12).Copy H) := [face0,face1,face2]','def faces : List (Fin 12 → Fin 26) := faceFunctions faceCopies','def paths : Fin 26 → Fin 26 → List (Fin 26) := '+vec([vec([lst(p)for p in row])for row in paths]),'def oracle (u v : Fin 26) : Option (List (Fin 26)) := some (paths u v)','def lengths (u v : Fin 26) : Option ℕ := some ((paths u v).length-1)','', 'set_option maxRecDepth 100000 in','set_option maxHeartbeats 8000000 in','theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := by decide','', 'set_option maxRecDepth 100000 in','set_option maxHeartbeats 8000000 in','theorem oracle_valid : OracleValid H oracle := by decide','','theorem lengths_valid : LengthSummaryValid oracle lengths := by','  intro u v d hd','  refine ⟨paths u v,rfl,?_⟩','  change some ((paths u v).length-1)=some d at hd','  exact Option.some.inj hd','','def S : Finset (Fin 26) := {1,9,10,14}','def rootM (other : Fin 26) : Fin 12 → Option (Fin 26) :=','  rowRootAssignment center anchor other','def allow (_ : Fin 12 → Fin 26) (p : OverlapPattern) : Bool := patternMatePhase 0 p','def prune (state : PartialState (Fin 26)) : Bool :=','  allNecessaryPrune neighbors anchor lengths state','def stream (other : Fin 26) : List (PartialState (Fin 26)) :=','  enumerateFilteredStates allow prune S (rootM other) faces','']
 for p,cs in streams.items():out += [f'def expected{p} : List (PartialState (Fin 26)) := ['+','.join('(Finset.univ,'+contact(c)+')'for c in cs)+']','','set_option maxRecDepth 100000 in','set_option maxHeartbeats 8000000 in',f'theorem stream{p}_exact : stream {p}=expected{p} := by decide','']
 out += ['#print axioms oracle_valid']+[f'#print axioms stream{p}_exact'for p in streams]+['end ThetaFiveMissing.RowPrefix12Data',''];(HERE/'RowPrefix12Data.lean').write_text('\n'.join(out))
 rec={'source':src.name,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'orientation':{'K0':'center','K1':'mate(center)','K11':'other','matchingFirstEdge':True,'parityAnchorIndex':1,'normalizationModule':'CycleOrientation','normalizationSourceSHA256':hashlib.sha256((HERE/'CycleOrientation.lean').read_bytes()).hexdigest()},'n':n,'root':root,'anchor':anchor,'rootS':sorted([root,*g[root]]),'rootTriples':[[root,anchor,int(p),next(v for v in g[root]if v not in[anchor,int(p)])]for p in streams],'faceOrder':faces,'facePhase':[0,0,0],'neighbors':[sorted(g[u])for u in range(n)],'positivePaths':paths,'streams':streams};(HERE/'RowPrefix12Data.json').write_text(json.dumps(rec,indent=2)+'\n');print('streams',{p:len(cs)for p,cs in streams.items()},'bytes',(HERE/'RowPrefix12Data.lean').stat().st_size)
