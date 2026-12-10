import PackedLeafInput
import Seed1PhaseCertificates
import PackedTraceSoundness
import Seed1Targets
import FiniteGraphHelpers
import OddAllPrunes
import OddRowRoots
import OddSupportChoice
import OddPhaseConstraints

namespace R10Seed1.Data01
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(13,14),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)]
abbrev H := OddContact.natEdgeGraph 24 edges
def center : Fin 24 := 1
def anchor : Fin 24 := 10
def neighbors : Fin 24 → Finset (Fin 24) := ![{2,4,13},{9,10,16},{0,12,18},{15,17,23},{0,5},{4,6},{5,7},{6,8},{7,9},{1,8},{1,11},{10,12},{2,11},{0,14},{13,15},{3,14},{1,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22}]

def face0Labels : Fin 12 → Fin 24 := ![0,2,12,11,10,1,9,8,7,6,5,4]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 24 := ![0,2,12,11,10,1,16,17,3,15,14,13]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 24 := ![0,2,18,19,20,21,22,23,3,15,14,13]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def indexed : Fin 3 → (cycleGraph 12).Copy H := ![face0,face1,face2]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2]
def faces : List (Fin 12 → Fin 24) := faceFunctions copies
def links : List (PhaseConstraint 3) := [(0,0,1,0),(0,0,2,0)]
def stored : Fin 3 → Fin 2 := ![0,0,0]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  unfold SharedPhaseConstraint
  decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 3 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.R_stage2_1_4.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 24) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 0 else (0)))

set_option maxRecDepth 100000 in
theorem phase_binding : ∀ a, phase (fun i => indexed a i)=stored a := by decide
theorem copies_indexed : ∀ A∈copies, ∃ a : Fin 3, A=indexed a := by
  intro A hA
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem family_ne01 : Set.range face0≠Set.range face1 := by
  intro h
  have hy : (9 : Fin 24)∈Set.range face0 := by decide
  have hn : (9 : Fin 24)∉Set.range face1 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (12 : Fin 24)∈Set.range face0 := by decide
  have hn : (12 : Fin 24)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face1≠Set.range face2 := by
  intro h
  have hy : (12 : Fin 24)∈Set.range face1 := by decide
  have hn : (12 : Fin 24)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 24 := 0
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face1 face2 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
def known : Fin 2 → (cycleGraph 12).Copy H := ![face0,face1]
theorem known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin 2, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact False.elim ((by decide : center∉Set.range face2) hm)

def codes : Fin 24 → ℕ := ![4540900746085959507266803949318543169036416,5663673218331534921631269489289455036571722,99556898115957147415758742285355046675200,8141541895249201768781084219298166667539535,91501706696720384,1415920330065594846263804328618621777494404,1769900412592095148550326410509223101485509,2831667818304006250038987108751112170136070,3185818042003828292644936040330932397568583,353980082516359097484694086952476186251329,353993585733376827691081847879463856287819,3539973666990455028805499042502486386066060,707960165079066670088130807735352600044226,4954511262440979261803657334164998696992768,5309698537101982896886318186136315702858701,1061940251118796454124683529112378835525838,6017661065278729624236729680490678853046337,1061940247621095692241913326232717736293379,6725621567398735799944516016470895031230594,7079601628908796436732923962752262269379730,7433580361428133247367541585094641836176595,7787474044124766364006123042731292454634900,8135924538178660212064002361855334393140693,8136010958989070456336903442286066977747139]
def oracle : Fin 24 → Fin 24 → Option (List (Fin 24)) := packedTraceOracle (by decide) codes
def distance : Fin 24 → Fin 24 → ℕ := ![![0,5,1,4,1,2,3,4,5,6,4,3,2,1,2,3,6,5,2,3,4,5,6,5],![5,0,4,3,6,5,4,3,2,1,1,2,3,6,5,4,1,2,5,6,7,6,5,4],![1,4,0,5,2,3,4,5,6,5,3,2,1,2,3,4,5,6,1,2,3,4,5,6],![4,3,5,0,5,6,7,6,5,4,4,5,6,3,2,1,2,1,6,5,4,3,2,1],![1,6,2,5,0,1,2,3,4,5,5,4,3,2,3,4,7,6,3,4,5,6,7,6],![2,5,3,6,1,0,1,2,3,4,6,5,4,3,4,5,6,7,4,5,6,7,8,7],![3,4,4,7,2,1,0,1,2,3,5,6,5,4,5,6,5,6,5,6,7,8,9,8],![4,3,5,6,3,2,1,0,1,2,4,5,6,5,6,7,4,5,6,7,8,9,8,7],![5,2,6,5,4,3,2,1,0,1,3,4,5,6,7,6,3,4,7,8,9,8,7,6],![6,1,5,4,5,4,3,2,1,0,2,3,4,7,6,5,2,3,6,7,8,7,6,5],![4,1,3,4,5,6,5,4,3,2,0,1,2,5,6,5,2,3,4,5,6,7,6,5],![3,2,2,5,4,5,6,5,4,3,1,0,1,4,5,6,3,4,3,4,5,6,7,6],![2,3,1,6,3,4,5,6,5,4,2,1,0,3,4,5,4,5,2,3,4,5,6,7],![1,6,2,3,2,3,4,5,6,7,5,4,3,0,1,2,5,4,3,4,5,6,5,4],![2,5,3,2,3,4,5,6,7,6,6,5,4,1,0,1,4,3,4,5,6,5,4,3],![3,4,4,1,4,5,6,7,6,5,5,6,5,2,1,0,3,2,5,6,5,4,3,2],![6,1,5,2,7,6,5,4,3,2,2,3,4,5,4,3,0,1,6,7,6,5,4,3],![5,2,6,1,6,7,6,5,4,3,3,4,5,4,3,2,1,0,7,6,5,4,3,2],![2,5,1,6,3,4,5,6,7,6,4,3,2,3,4,5,6,7,0,1,2,3,4,5],![3,6,2,5,4,5,6,7,8,7,5,4,3,4,5,6,7,6,1,0,1,2,3,4],![4,7,3,4,5,6,7,8,9,8,6,5,4,5,6,5,6,5,2,1,0,1,2,3],![5,6,4,3,6,7,8,9,8,7,7,6,5,6,5,4,5,4,3,2,1,0,1,2],![6,5,5,2,7,8,9,8,7,6,6,7,6,5,4,3,4,3,4,3,2,1,0,1],![5,4,6,1,6,7,8,7,6,5,5,6,7,4,3,2,3,2,5,4,3,2,1,0]]
def lengths (u v : Fin 24) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def _sync1 : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := _sync1.down
def next (u v : Fin 24) : Fin 24 :=
  ⟨packedCell codes u v % 24, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 24) : Prop :=
  (∀ v : Fin 24, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 24, distance u v≤24) ∧
  (∀ v : Fin 24, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)
instance (u : Fin 24) : Decidable (RowGood u) := by
  unfold RowGood
  infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b00 : PLift (RowGood 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b01 : PLift (RowGood 1) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b02 : PLift (RowGood 2) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b03 : PLift (RowGood 3) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b04 : PLift (RowGood 4) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b05 : PLift (RowGood 5) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b06 : PLift (RowGood 6) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b07 : PLift (RowGood 7) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b08 : PLift (RowGood 8) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b09 : PLift (RowGood 9) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b10 : PLift (RowGood 10) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b11 : PLift (RowGood 11) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b12 : PLift (RowGood 12) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b13 : PLift (RowGood 13) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b14 : PLift (RowGood 14) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b15 : PLift (RowGood 15) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b16 : PLift (RowGood 16) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b17 : PLift (RowGood 17) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b18 : PLift (RowGood 18) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b19 : PLift (RowGood 19) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b20 : PLift (RowGood 20) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b21 : PLift (RowGood 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b22 : PLift (RowGood 22) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b23 : PLift (RowGood 23) := ⟨by decide +kernel⟩
theorem all_rows : ∀ u : Fin 24, RowGood u := by
  intro u
  fin_cases u
  · exact b00.down
  · exact b01.down
  · exact b02.down
  · exact b03.down
  · exact b04.down
  · exact b05.down
  · exact b06.down
  · exact b07.down
  · exact b08.down
  · exact b09.down
  · exact b10.down
  · exact b11.down
  · exact b12.down
  · exact b13.down
  · exact b14.down
  · exact b15.down
  · exact b16.down
  · exact b17.down
  · exact b18.down
  · exact b19.down
  · exact b20.down
  · exact b21.down
  · exact b22.down
  · exact b23.down
theorem distance_zero (u v : Fin 24) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 24) : distance u v≤24 := (all_rows u).2.1 v
theorem local_step (u v : Fin 24) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 24) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    24 u (distance_bound u v)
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



def S : Finset (Fin 24) := {1, 9, 10, 16}
def rootM (other : Fin 24) : Fin 12 → Option (Fin 24) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 24) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 24)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 24) : List (PartialState (Fin 24)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 24 := 9
def portQ : Fin 24 := 16
def centerFace : Fin 3 := 0
def centerPos : Fin 12 := 5
theorem centerFace_eq : indexed centerFace centerPos=center := by decide
theorem centerMate_eq : phaseNeighbor (fun i => indexed centerFace i) (stored centerFace) centerPos=anchor := by decide
set_option maxRecDepth 100000 in
theorem faces_cover : supportAfter S faces=Finset.univ := by decide
theorem root_supportP : rowRootSupport center anchor portP portQ=S := by decide
theorem root_supportQ : rowRootSupport center anchor portQ portP=S := by decide
theorem adj_anchor : H.Adj center anchor := by decide
theorem adj_portP : H.Adj center portP := by decide
theorem adj_portQ : H.Adj center portQ := by decide
theorem anchor_ne_portP : anchor≠portP := by decide
theorem anchor_ne_portQ : anchor≠portQ := by decide
theorem ports_ne : portP≠portQ := by decide

def expected9 : List (PartialState (Fin 24)) := [(Finset.univ,![some 1,some 10,none,none,none,none,none,none,none,none,some 8,some 9]),(Finset.univ,![some 1,some 10,none,none,none,none,some 21,some 20,none,none,some 8,some 9]),(Finset.univ,![some 1,some 10,some 11,some 12,none,none,none,none,none,none,some 8,some 9]),(Finset.univ,![some 1,some 10,none,none,none,none,none,none,some 6,some 7,some 8,some 9])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def _sync2 : PLift (stream 9=expected9) := ⟨by decide +kernel⟩
theorem stream9_exact : stream 9=expected9 := _sync2.down
def input9 : List Char := OddContact.leafChars 116 0x7de75c6da5d65544d24503ce34c2ca2481c61440c20400578607de75c5d65544d24503ce34c2ca2481c61440c204001734e3c35d655d71b68a2cc08040c8607de75c6da5d65544d24503ce34c2ca2481c61440c2040097
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def l9 : PLift (foldStates (fun state => checkLeaf (R10Seed1.successors01)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected9 input9=some []) := ⟨by decide +kernel⟩
theorem enumeration9_checked : checkEnumeration (R10Seed1.successors01)
    edges [] allow prune S (rootM 9) faces input9=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 9) faces=expected9 from stream9_exact]
  exact l9.down

def expected16 : List (PartialState (Fin 24)) := [(Finset.univ,![some 1,some 10,none,none,none,none,none,none,none,none,some 17,some 16]),(Finset.univ,![some 1,some 10,none,none,none,none,none,none,some 15,some 3,some 17,some 16]),(Finset.univ,![some 1,some 10,some 11,some 12,none,none,none,none,none,none,some 17,some 16])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def _sync3 : PLift (stream 16=expected16) := ⟨by decide +kernel⟩
theorem stream16_exact : stream 16=expected16 := _sync3.down
def input16 : List Char := OddContact.leafChars 84 0x4935155970d18607de75c30240c69b71d79f5d65544d24503ce34c2ca2481c61440c20400d734e3c35d65544d208c2ca69b71d79f82145004920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def l16 : PLift (foldStates (fun state => checkLeaf (R10Seed1.successors01)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected16 input16=some []) := ⟨by decide +kernel⟩
theorem enumeration16_checked : checkEnumeration (R10Seed1.successors01)
    edges [] allow prune S (rootM 16) faces input16=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 16) faces=expected16 from stream16_exact]
  exact l16.down

#print axioms oracle_valid
#print axioms enumeration9_checked
#print axioms enumeration16_checked
end R10Seed1.Data01
