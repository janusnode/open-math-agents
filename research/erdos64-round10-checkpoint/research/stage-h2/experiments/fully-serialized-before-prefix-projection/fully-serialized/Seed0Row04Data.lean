import PackedLeafInput
import Seed0PhaseCertificates
import PackedTraceSoundness
import Seed0Targets
import FiniteGraphHelpers
import OddAllPrunes
import OddRowRoots
import OddSupportChoice
import OddPhaseConstraints

namespace StageH2.Row04
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(6,31),(7,8),(8,9),(10,11),(10,26),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31)]
abbrev H := OddContact.natEdgeGraph 32 edges
def center : Fin 32 := 3
def anchor : Fin 32 := 13
def neighbors : Fin 32 → Finset (Fin 32) := ![{2,4,13},{9,10,14},{0,12,18},{13,17,25},{0,5},{4,6},{5,7,31},{6,8},{7,9},{1,8},{1,11,26},{10,12},{2,11},{0,3},{1,15},{14,16},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{22,24},{23,25},{3,24},{10,27},{26,28},{27,29},{28,30},{29,31},{6,30}]

def face0Labels : Fin 12 → Fin 32 := ![0,2,12,11,10,1,14,15,16,17,3,13]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 32 := ![0,2,18,19,20,21,22,23,24,25,3,13]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 32 := ![0,2,12,11,10,1,9,8,7,6,5,4]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 32 := ![1,9,8,7,6,31,30,29,28,27,26,10]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def indexed : Fin 4 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3]
def faces : List (Fin 12 → Fin 32) := faceFunctions copies
def links : List (PhaseConstraint 4) := [(0,1,1,1),(2,4,3,11)]
def stored : Fin 4 → Fin 2 := ![0,0,0,1]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  unfold SharedPhaseConstraint
  decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.R_incidence1_1.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 32) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 0 else (if A=face3Labels then 1 else (0))))

set_option maxRecDepth 100000 in
theorem phase_binding : ∀ a, phase (fun i => indexed a i)=stored a := by decide
theorem copies_indexed : ∀ A∈copies, ∃ a : Fin 4, A=indexed a := by
  intro A hA
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

private theorem family_ne01 : Set.range face0≠Set.range face1 := by
  intro h
  have hy : (12 : Fin 32)∈Set.range face0 := by decide
  have hn : (12 : Fin 32)∉Set.range face1 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (14 : Fin 32)∈Set.range face0 := by decide
  have hn : (14 : Fin 32)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face1≠Set.range face2 := by
  intro h
  have hy : (18 : Fin 32)∈Set.range face1 := by decide
  have hn : (18 : Fin 32)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 32 := 0
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face1 face2 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
def known : Fin 2 → (cycleGraph 12).Copy H := ![face0,face1]
theorem known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin 2, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact False.elim ((by decide : center∉Set.range face2) hm)
  · exact False.elim ((by decide : center∉Set.range face3) hm)

def codes : Fin 32 → ℕ := ![398545381778823008556202417825252864078546664314744610944,896753144672799472681216115481861272678647544897496195146,4560981234799972180099156083278685169834285546349312,1295274961287666288203850696629583315967249216591432045645,498182647717639810089257330401932479423417090003943030784,597819212708382087053452590374904079830770118172894839172,3088732597722226330007562366782013841172542674113253364165,597819213076657301222152333813352106030146058258428224006,697455760250998665962007267730189014207205971543623234119,796922006576307696645679475499544113722900281579289186369,138557057118865239894778458447292480436648145433871560779,996365354826182465762289784885953271890312864522092724876,199491998886016823117431286966396750656458807851436483266,4349706994698280293872938639598838921458089984,99636535502626898734556886184193701880013107757479366721,1394911496755495530130115464367920642750064222309560935312,1494548032237823796225447685837153402593031793044342772689,298914547509989057061116955968433215709968468004653773827,199273070964662549846665522309911845480590527914159120514,1793457638681954099117909072068522111215839350183806182546,1893094174167136860594602572793573063147548275608816268499,1992730709649465126600834341515843973517963328598948005140,2092367245131793387163877457196786667503491297478734337365,2391276091412338909976256249441076741802588204801758160408,2490913387058183643610425900614675680916263770387539924569,298909606478859996747884762450167053555421048285980012739,2690186457906870991062092060882358239225113998448401097354,2789822987473597391767735636775501637216386783226102392474,2889459142965499951825608481963598566159029545677609613019,2989071359063482825467777585884509023215361012679552124702,3087151453762119184250516546306463217232811501662773311327,3087175779050467211682193389403087489878523729287006675334]
def oracle : Fin 32 → Fin 32 → Option (List (Fin 32)) := packedTraceOracle (by decide) codes
def distance : Fin 32 → Fin 32 → ℕ := ![![0,5,1,2,1,2,3,4,5,6,4,3,2,1,6,5,4,3,2,3,4,5,6,5,4,3,5,6,7,6,5,4],![5,0,4,5,6,5,4,3,2,1,1,2,3,6,1,2,3,4,5,6,7,8,9,8,7,6,2,3,4,5,6,5],![1,4,0,3,2,3,4,5,6,5,3,2,1,2,5,6,5,4,1,2,3,4,5,6,5,4,4,5,6,7,6,5],![2,5,3,0,3,4,5,6,7,6,6,5,4,1,4,3,2,1,4,5,6,5,4,3,2,1,7,8,9,8,7,6],![1,6,2,3,0,1,2,3,4,5,5,4,3,2,7,6,5,4,3,4,5,6,7,6,5,4,6,7,6,5,4,3],![2,5,3,4,1,0,1,2,3,4,6,5,4,3,6,7,6,5,4,5,6,7,8,7,6,5,7,6,5,4,3,2],![3,4,4,5,2,1,0,1,2,3,5,6,5,4,5,6,7,6,5,6,7,8,9,8,7,6,6,5,4,3,2,1],![4,3,5,6,3,2,1,0,1,2,4,5,6,5,4,5,6,7,6,7,8,9,10,9,8,7,5,6,5,4,3,2],![5,2,6,7,4,3,2,1,0,1,3,4,5,6,3,4,5,6,7,8,9,10,11,10,9,8,4,5,6,5,4,3],![6,1,5,6,5,4,3,2,1,0,2,3,4,7,2,3,4,5,6,7,8,9,10,9,8,7,3,4,5,6,5,4],![4,1,3,6,5,6,5,4,3,2,0,1,2,5,2,3,4,5,4,5,6,7,8,9,8,7,1,2,3,4,5,6],![3,2,2,5,4,5,6,5,4,3,1,0,1,4,3,4,5,6,3,4,5,6,7,8,7,6,2,3,4,5,6,7],![2,3,1,4,3,4,5,6,5,4,2,1,0,3,4,5,6,5,2,3,4,5,6,7,6,5,3,4,5,6,7,6],![1,6,2,1,2,3,4,5,6,7,5,4,3,0,5,4,3,2,3,4,5,6,5,4,3,2,6,7,8,7,6,5],![6,1,5,4,7,6,5,4,3,2,2,3,4,5,0,1,2,3,6,7,8,9,8,7,6,5,3,4,5,6,7,6],![5,2,6,3,6,7,6,5,4,3,3,4,5,4,1,0,1,2,7,8,9,8,7,6,5,4,4,5,6,7,8,7],![4,3,5,2,5,6,7,6,5,4,4,5,6,3,2,1,0,1,6,7,8,7,6,5,4,3,5,6,7,8,9,8],![3,4,4,1,4,5,6,7,6,5,5,6,5,2,3,2,1,0,5,6,7,6,5,4,3,2,6,7,8,9,8,7],![2,5,1,4,3,4,5,6,7,6,4,3,2,3,6,7,6,5,0,1,2,3,4,5,6,5,5,6,7,8,7,6],![3,6,2,5,4,5,6,7,8,7,5,4,3,4,7,8,7,6,1,0,1,2,3,4,5,6,6,7,8,9,8,7],![4,7,3,6,5,6,7,8,9,8,6,5,4,5,8,9,8,7,2,1,0,1,2,3,4,5,7,8,9,10,9,8],![5,8,4,5,6,7,8,9,10,9,7,6,5,6,9,8,7,6,3,2,1,0,1,2,3,4,8,9,10,11,10,9],![6,9,5,4,7,8,9,10,11,10,8,7,6,5,8,7,6,5,4,3,2,1,0,1,2,3,9,10,11,12,11,10],![5,8,6,3,6,7,8,9,10,9,9,8,7,4,7,6,5,4,5,4,3,2,1,0,1,2,10,11,12,11,10,9],![4,7,5,2,5,6,7,8,9,8,8,7,6,3,6,5,4,3,6,5,4,3,2,1,0,1,9,10,11,10,9,8],![3,6,4,1,4,5,6,7,8,7,7,6,5,2,5,4,3,2,5,6,5,4,3,2,1,0,8,9,10,9,8,7],![5,2,4,7,6,7,6,5,4,3,1,2,3,6,3,4,5,6,5,6,7,8,9,10,9,8,0,1,2,3,4,5],![6,3,5,8,7,6,5,6,5,4,2,3,4,7,4,5,6,7,6,7,8,9,10,11,10,9,1,0,1,2,3,4],![7,4,6,9,6,5,4,5,6,5,3,4,5,8,5,6,7,8,7,8,9,10,11,12,11,10,2,1,0,1,2,3],![6,5,7,8,5,4,3,4,5,6,4,5,6,7,6,7,8,9,8,9,10,11,12,11,10,9,3,2,1,0,1,2],![5,6,6,7,4,3,2,3,4,5,5,6,7,6,7,8,9,8,7,8,9,10,11,10,9,8,4,3,2,1,0,1],![4,5,5,6,3,2,1,2,3,4,6,7,6,5,6,7,8,7,6,7,8,9,10,9,8,7,5,4,3,2,1,0]]
def lengths (u v : Fin 32) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def neighbors_valid_box : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := neighbors_valid_box.down

def next (u v : Fin 32) : Fin 32 :=
  ⟨packedCell codes u v % 32, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 32) : Prop :=
  (∀ v : Fin 32, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 32, distance u v≤32) ∧
  (∀ v : Fin 32, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)
instance (u : Fin 32) : Decidable (RowGood u) := by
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b24 : PLift (RowGood 24) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b25 : PLift (RowGood 25) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b26 : PLift (RowGood 26) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b27 : PLift (RowGood 27) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b28 : PLift (RowGood 28) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b29 : PLift (RowGood 29) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b30 : PLift (RowGood 30) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b31 : PLift (RowGood 31) := ⟨by decide +kernel⟩
theorem all_rows : ∀ u : Fin 32, RowGood u := by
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
  · exact b24.down
  · exact b25.down
  · exact b26.down
  · exact b27.down
  · exact b28.down
  · exact b29.down
  · exact b30.down
  · exact b31.down
theorem distance_zero (u v : Fin 32) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 32) : distance u v≤32 := (all_rows u).2.1 v
theorem local_step (u v : Fin 32) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 32) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    32 u (distance_bound u v)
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



def S : Finset (Fin 32) := {3, 13, 17, 25}
def rootM (other : Fin 32) : Fin 12 → Option (Fin 32) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 32) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 32)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 32) : List (PartialState (Fin 32)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 32 := 17
def portQ : Fin 32 := 25
def centerFace : Fin 4 := 0
def centerPos : Fin 12 := 10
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

def expected17 : List (PartialState (Fin 32)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,some 31,some 30,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 2,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 2,some 18,some 19,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 14,some 15,some 16,some 17])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream17_exact_box : PLift (stream 17=expected17) := ⟨by decide +kernel⟩
theorem stream17_exact : stream 17=expected17 := stream17_exact_box.down
def input17 : List Char := OddContact.leafChars 126 0x3628e49669ce3d04436585d65544d208c2ca04920718510080c3436585d65544e69e8a503ce04920719f79d71b68a2cc08080c91230008d3628e495f18720904a2cc08040c3628e49669e8a504436585d65544d208c2ca04920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves17_checked : PLift (foldStates (fun state => checkLeaf (StageH2.Targets.successors04)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected17 input17=some []) := ⟨by decide +kernel⟩
theorem enumeration17_checked : checkEnumeration (StageH2.Targets.successors04)
    edges [] allow prune S (rootM 17) faces input17=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 17) faces=expected17 from stream17_exact]
  exact leaves17_checked.down

def expected25 : List (PartialState (Fin 32)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 31,some 30,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 31,some 30,some 29,some 28,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 29,some 28,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 27,some 26,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 29,some 28,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 22,some 23,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 31,some 30,some 22,some 23,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 29,some 28,some 22,some 23,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,some 22,some 23,some 24,some 25]),(Finset.univ,![some 3,some 13,some 0,some 2,none,none,none,none,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,some 0,some 2,none,none,none,none,some 29,some 28,some 24,some 25]),(Finset.univ,![some 3,some 13,some 0,some 2,some 12,some 11,none,none,none,none,some 24,some 25])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream25_exact_box : PLift (stream 25=expected25) := ⟨by decide +kernel⟩
theorem stream25_exact : stream 25=expected25 := stream25_exact_box.down
def input25 : List Char := OddContact.leafChars 324 0x3434503ce04920719f79d71b68a2e69e8a585d65544d208080c91230008d91230008d3434503ce0492165544d208040c38f4110cd8a392575c6da28140c3628e495f18720904a2cc08040c3628e49669d65d86434503ce04920719f79d71b68a2cc08080c3628e494920719f79d71b68a04e3d04436585d65544d208080c3628e49669dd71b68a2cc08040c10519f79d71b9648e23434503ce04a6a8a585d65544d208080c10519f79d9648e23434503ce04a69b728a585d65544d208080c3628e495f18720904a2cc08040c3628e495f18720904a2cc08040c3628e49669e8a586434503ce04920719f79d71b68a2cc08080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves25_checked : PLift (foldStates (fun state => checkLeaf (StageH2.Targets.successors04)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected25 input25=some []) := ⟨by decide +kernel⟩
theorem enumeration25_checked : checkEnumeration (StageH2.Targets.successors04)
    edges [] allow prune S (rootM 25) faces input25=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 25) faces=expected25 from stream25_exact]
  exact leaves25_checked.down

#print axioms oracle_valid
#print axioms enumeration17_checked
#print axioms enumeration25_checked
end StageH2.Row04
