"""Generate one complete first-turn row, with no discarded residuals.

FIRST-TURN-DATA.json is untrusted input. Only the complete kernel-reduced
positive checker, with empty tail, can validate its enumeration and NextMaps.
"""
from pathlib import Path
import hashlib, importlib.util, json, sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
DATA = json.loads((HERE/'FIRST-TURN-DATA.json').read_text())
def vec(xs): return '!['+','.join(map(str,xs))+']'
def edges(xs): return '['+','.join(f'({u},{v})' for u,v in xs)+']'
def scoped(): return 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 8000000 in\n'

source = '''import ThetaThreeFreshPorts
import OldOrFresh
namespace ThetaThreeFirstTurn
open SimpleGraph
def sourceEdges : List (ℕ × ℕ) := ThetaThreeSeed20.edges++[(1,20)]
abbrev sourceGraph := OddContact.natEdgeGraph 21 sourceEdges
theorem source_copy_of_clean {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v=3)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G)
    (h6 : ¬cycleGraph 6 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h10 : ¬cycleGraph 10 ⊑ G)
    (hthree : OddContact.CleanThetaData G 3) : Nonempty (sourceGraph.Copy G) := by
  obtain ⟨f⟩ := ThetaThreeSeed20.copy_of_clean_theta_three hthree
  obtain ⟨w,hadj,hout⟩ := ThetaThreeSeed20.fresh_at_one hdeg
    (ThetaThreeSeed20.girth_twelve_of_forbidden hbip h4 h6 h8 h10) f
  have bounds : ∀ e∈ThetaThreeSeed20.edges, e.1<20 ∧ e.2<20 := by decide
  exact ⟨OldOrFresh.freshStarCopy ThetaThreeSeed20.edges bounds f 1 w hadj hout⟩
#print axioms source_copy_of_clean
end ThetaThreeFirstTurn
'''
(HERE/'FirstTurnGraphs.lean').write_text(source)
catalogue = 'import FirstTurnGraphs\nimport CoveredActualRow\nnamespace ThetaThreeFirstTurn.Targets\nopen OddContact\n'
for i,t in enumerate(DATA['targets']): catalogue += f'def edges{i:02} : List (ℕ × ℕ) := '+edges(t['edges'])+'\n'
catalogue += 'def targets : List OddContact.NextTarget := ['+','.join(f'⟨{t["n"]},edges{i:02}⟩' for i,t in enumerate(DATA['targets']))+']\nend ThetaThreeFirstTurn.Targets\n'
(HERE/'FirstTurnTargets.lean').write_text(catalogue)

helper = REPO/'.oma/erdos64-round10/local-audit/implementation/oracle_metadata.py'
spec = importlib.util.spec_from_file_location('first_turn_oracle',helper)
o = importlib.util.module_from_spec(spec); spec.loader.exec_module(o)
md = o.build_metadata(21,DATA['edges'])
adj = [set() for _ in range(21)]
for u,v in DATA['edges']: adj[u].add(v); adj[v].add(u)
s = 'import FirstTurnTargets\nimport PackedTraceSoundness\nimport CoveredActualRow\nnamespace ThetaThreeFirstTurn.Meta\nopen SimpleGraph Function OddContact Fin.NatCast\nabbrev edges := sourceEdges\nabbrev H := sourceGraph\n'
s += 'def codes : Fin 21 → ℕ := '+vec(md['nextHopPackedDecimal'])+'\n'
s += 'def distance : Fin 21 → Fin 21 → ℕ := '+vec([vec(x) for x in md['distanceLiteral']])+'\n'
s += '''def next (u v : Fin 21) : Fin 21 := ⟨packedCell codes u v % 21,Nat.mod_lt _ (by decide)⟩
def oracle : Fin 21 → Fin 21 → Option (List (Fin 21)) := packedTraceOracle (by decide) codes
def lengths (u v : Fin 21) : Option ℕ := some (distance u v)
def RowGood (u : Fin 21) : Prop :=
  (∀ v : Fin 21, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 21, distance u v≤21) ∧
  (∀ v : Fin 21, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)
instance (u : Fin 21) : Decidable (RowGood u) := by unfold RowGood; infer_instance
'''
for u in range(21): s += scoped()+f'def b{u:02} : PLift (RowGood {u}) := ⟨by decide +kernel⟩\n'
s += 'theorem all_rows : ∀ u : Fin 21, RowGood u := by\n  intro u\n  fin_cases u\n'+''.join(f'  · exact b{u:02}.down\n' for u in range(21))
s += '''theorem distance_zero (u v : Fin 21) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 21) : distance u v≤21 := (all_rows u).2.1 v
theorem local_step (u v : Fin 21) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h
theorem oracle_facts (u v : Fin 21) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    21 u (distance_bound u v)
  refine ⟨p,?_,hvalid,hlen⟩
  dsimp only [oracle,packedTraceOracle,packedHop,next]
  dsimp only [next] at hp
  exact hp
theorem oracle_valid : OracleValid H oracle := by
  intro u v
  obtain ⟨p,hp,hvalid,_⟩ := oracle_facts u v
  simpa only [hp,OracleEntryValid] using hvalid
theorem lengths_valid : LengthSummaryValid oracle lengths := by
  intro u v d hd
  obtain ⟨p,hp,_,hlen⟩ := oracle_facts u v
  refine ⟨p,hp,?_⟩
  change some (distance u v)=some d at hd
  exact hlen.trans (Option.some.inj hd)
def center : Fin 21 := 1
def portP : Fin 21 := 0
def portQ : Fin 21 := 20
def unused : Fin 21 := 2
def S : Finset (Fin 21) := {0,1,2,20}
'''
s += 'def facesData : Fin 2 → Fin 12 → Fin 21 := '+vec([vec(f) for f in DATA['faces']])+'\n'
for name,p in [('faces_injective','∀ i, Injective (facesData i)'),('faces_next','∀ i j, H.Adj (facesData i j) (facesData i (j+1))')]:
    s += scoped()+f'def {name}_box : PLift ({p}) := ⟨by decide +kernel⟩\ntheorem {name} : {p} := {name}_box.down\n'
s += '''def faceCopy (i : Fin 2) : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H (facesData i) (faces_injective i) (faces_next i)
def faces : List ((cycleGraph 12).Copy H) := (List.finRange 2).map faceCopy
'''
s += 'def neighbors : Fin 21 → Finset (Fin 21) := '+vec(['{'+','.join(map(str,sorted(x)))+'}' for x in adj])+'\n'
facts = [('neighbors_valid','∀ u v, v∈neighbors u → H.Adj u v'),('bounds','∀ e∈edges, e.1<21 ∧ e.2<21 ∧ e.1≠e.2'),('adjP','H.Adj portP center'),('adjQ','H.Adj center portQ'),('adjUnused','H.Adj center unused'),('ports_ne','portP≠portQ'),('unusedP','unused≠portP'),('unusedQ','unused≠portQ'),('S_eq','S=insert unused (CoveredContact.assignmentSupport (CoveredContact.rootContact portP center portQ))'),('cover','CoveredContact.supportAfter S (CoveredContact.faceFunctions faces)=Finset.univ')]
for name,p in facts: s += scoped()+f'def {name}_box : PLift ({p}) := ⟨by decide +kernel⟩\ntheorem {name} : {p} := {name}_box.down\n'
s += '''theorem face_miss : ∀ A∈faces, ∃ (i : Fin 12) (u : Fin 21),
    CoveredContact.rootContact portP center portQ i=some u ∧ u∉Set.range A := by
  intro A hA
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
  fin_cases j <;> exact ⟨2,portQ,by decide,by decide⟩
#print axioms oracle_valid
#print axioms lengths_valid
#print axioms face_miss
end ThetaThreeFirstTurn.Meta
'''
(HERE/'FirstTurnMetadata.lean').write_text(s)

blocks=[]
for off in range(0,len(DATA['stream']),64):
    block=DATA['stream'][off:off+64]; blocks.append((len(block),sum(ord(c)*128**j for j,c in enumerate(block))))
s = 'import FirstTurnMetadata\nimport CoveredEncodedInput\nnamespace ThetaThreeFirstTurn.Check\nopen CoveredContact OddContact Meta\ndef input : List Char := encodedInput '+str(blocks).replace(' ','')+'\n'
s += '''set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked_box : PLift (checkEnumeration Targets.targets edges
    (allNecessaryPrune neighbors center lengths) S (rootContact portP center portQ)
    (CoveredContact.faceFunctions faces) input=some []) := ⟨by decide +kernel⟩
theorem checked : checkEnumeration Targets.targets edges
    (allNecessaryPrune neighbors center lengths) S (rootContact portP center portQ)
    (CoveredContact.faceFunctions faces) input=some [] := checked_box.down
#print axioms checked
end ThetaThreeFirstTurn.Check
'''
(HERE/'FirstTurnCheck.lean').write_text(s)
s = '''import FirstTurnCheck
namespace ThetaThreeFirstTurn
open CoveredContact
def row : CertifiedRow 21 where
'''
for name in ['edges','bounds','center','portP','portQ','unused','adjP','adjQ','adjUnused','ports_ne','unusedP','unusedQ','S','S_eq','faces','cover','face_miss','neighbors','neighbors_valid','oracle','oracle_valid','lengths','lengths_valid']:
    s += f'  {name} := Meta.{name}\n'
s += '''  targets := Targets.targets
  input := Check.input
  checked := Check.checked
#print axioms row
end ThetaThreeFirstTurn
'''
(HERE/'FirstTurnRow.lean').write_text(s)
s = '''import FirstTurnRow
namespace ThetaThreeFirstTurn
open SimpleGraph OddContact
theorem first_turn_normalization {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v=3)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G)
    (h6 : ¬cycleGraph 6 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h10 : ¬cycleGraph 10 ⊑ G) (h16 : ¬cycleGraph 16 ⊑ G)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y)
    (h5 : ¬CleanThetaData G 5) (hthree : CleanThetaData G 3) :
    cycleGraph 32 ⊑ G ∨ ∃ (index : ℕ) (target : NextTarget),
      Targets.targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  classical
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact Or.inl h32
  · obtain ⟨f⟩ := source_copy_of_clean hdeg hbip h4 h6 h8 h10 hthree
    have avoid : AvoidsBadWitnesses G := {
      degree := fun v => (hdeg v).le
      girth := ThetaThreeSeed20.girth_twelve_of_forbidden hbip h4 h6 h8 h10
      bipartite := hbip
      no16 := h16
      no32 := h32
    }
    exact Or.inr (row.next_copy avoid h5 hturn f)
#print axioms first_turn_normalization
end ThetaThreeFirstTurn
'''
(HERE/'FirstTurnNormalization.lean').write_text(s)
report = dict(status='Generated sources require all fresh strict Lean checks',data_sha256=hashlib.sha256((HERE/'FIRST-TURN-DATA.json').read_bytes()).hexdigest(),target_count=len(DATA['targets']),leaf_count=len(DATA['leaves']),target_orders=[t['n'] for t in DATA['targets']],source_modules={p.stem:dict(bytes=p.stat().st_size,sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in HERE.glob('*.lean')})
(HERE/'GENERATED.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='source_modules'}))
