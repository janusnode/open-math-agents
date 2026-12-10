import PackedLeafInput
import Seed2PhaseCertificates
import PackedTraceSoundness
import Seed2Targets
import FiniteGraphHelpers
import OddAllPrunes
import OddRowRoots
import OddSupportChoice
import OddPhaseConstraints

namespace StageH4.Row13
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31)]
abbrev H := OddContact.natEdgeGraph 32 edges
def center : Fin 32 := 3
def anchor : Fin 32 := 13
def neighbors : Fin 32 → Finset (Fin 32) := ![{4,10,13},{9,12,14},{11,12,18},{13,17,23},{0,5},{4,6},{5,7},{6,8},{7,9,31},{1,8},{0,11},{2,10},{1,2,24},{0,3},{1,15},{14,16},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22},{12,25},{24,26},{25,27},{26,28},{27,29},{28,30},{29,31},{8,30}]

def face0Labels : Fin 12 → Fin 32 := ![0,10,11,2,12,1,14,15,16,17,3,13]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 32 := ![0,10,11,2,18,19,20,21,22,23,3,13]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 32 := ![0,4,5,6,7,8,9,1,12,2,11,10]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 32 := ![1,9,8,31,30,29,28,27,26,25,24,12]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def indexed : Fin 4 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3]
def faces : List (Fin 12 → Fin 32) := faceFunctions copies
def links : List (PhaseConstraint 4) := [(0,3,1,3),(2,5,3,2)]
def stored : Fin 4 → Fin 2 := ![0,0,1,1]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  unfold SharedPhaseConstraint
  decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.R_incidence1_10.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 32) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 1 else (if A=face3Labels then 1 else (0))))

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

def codes : Fin 32 → ℕ := ![398546177562115950755403568951131646874250959201961812608,896728837157356003956312003896830600011042452477125902412,1195638425787938877848067910644388401739716450537198854923,1295274961270270999005032403398902771997892023278975636557,498182647717639810089257330401932479423417090003943030784,597819212708382087053452590374904079830770118172894839172,697455748376297154688256014307393651995281373042801136069,797092283858625420783588236015548839420327332364200477190,3088732597910712936558550063456144496797189697198152782407,797092242287024000217591840708858906369029804601895030849,4180915410174879144753069565603052083803648837071552,199273070964659319778413013185021188145526045842604564618,99645277396367728157997446862869023538359743871996665922,1061940184267959332068792674785182459101184,99636535482333220603894019125396198251903098787037188161,1394911496752596433254306483359520999374619935313783481232,1494548032234924699349596517416778163745411538775104091089,1594184567717247655741032609704932125736889745852043375619,199273070964662549846665522309911845480590527914159120514,1793457638681909497627512020963443841605129265434420389010,1893094174164237763718793602084835151089377683088340235475,1992730709646566029725025360507444934605428849057377895702,2092367245128894290288068476188387024130352862427883590999,298909606446991872348606174431624188350303371595669582019,1195954655026503664516714972420415782508358534391783277324,2394390493308228587395284558479213412284849398268435727896,2690186457928619527331897163831817834950058686240900093529,2789822987473597391767735636775501637216387354972148835994,2889459142965499951825608481963598566159066137424581998299,2989071359060583728591968615178285072399115070324896024478,3087151453759220087374707565459034474185307079875653138399,3087175779053367016518167403129682102641849687659339874824]
def oracle : Fin 32 → Fin 32 → Option (List (Fin 32)) := packedTraceOracle (by decide) codes
def distance : Fin 32 → Fin 32 → ℕ := ![![0,5,3,2,1,2,3,4,5,6,1,2,4,1,6,5,4,3,4,5,6,5,4,3,5,6,7,8,9,8,7,6],![5,0,2,5,6,5,4,3,2,1,4,3,1,6,1,2,3,4,3,4,5,6,7,6,2,3,4,5,6,5,4,3],![3,2,0,5,4,5,6,5,4,3,2,1,1,4,3,4,5,6,1,2,3,4,5,6,2,3,4,5,6,7,6,5],![2,5,5,0,3,4,5,6,7,6,3,4,6,1,4,3,2,1,6,5,4,3,2,1,7,8,9,10,11,10,9,8],![1,6,4,3,0,1,2,3,4,5,2,3,5,2,7,6,5,4,5,6,7,6,5,4,6,7,8,9,8,7,6,5],![2,5,5,4,1,0,1,2,3,4,3,4,6,3,6,7,6,5,6,7,8,7,6,5,7,8,9,8,7,6,5,4],![3,4,6,5,2,1,0,1,2,3,4,5,5,4,5,6,7,6,7,8,9,8,7,6,6,7,8,7,6,5,4,3],![4,3,5,6,3,2,1,0,1,2,5,6,4,5,4,5,6,7,6,7,8,9,8,7,5,6,7,6,5,4,3,2],![5,2,4,7,4,3,2,1,0,1,6,5,3,6,3,4,5,6,5,6,7,8,9,8,4,5,6,5,4,3,2,1],![6,1,3,6,5,4,3,2,1,0,5,4,2,7,2,3,4,5,4,5,6,7,8,7,3,4,5,6,5,4,3,2],![1,4,2,3,2,3,4,5,6,5,0,1,3,2,5,6,5,4,3,4,5,6,5,4,4,5,6,7,8,9,8,7],![2,3,1,4,3,4,5,6,5,4,1,0,2,3,4,5,6,5,2,3,4,5,6,5,3,4,5,6,7,8,7,6],![4,1,1,6,5,6,5,4,3,2,3,2,0,5,2,3,4,5,2,3,4,5,6,7,1,2,3,4,5,6,5,4],![1,6,4,1,2,3,4,5,6,7,2,3,5,0,5,4,3,2,5,6,5,4,3,2,6,7,8,9,10,9,8,7],![6,1,3,4,7,6,5,4,3,2,5,4,2,5,0,1,2,3,4,5,6,7,6,5,3,4,5,6,7,6,5,4],![5,2,4,3,6,7,6,5,4,3,6,5,3,4,1,0,1,2,5,6,7,6,5,4,4,5,6,7,8,7,6,5],![4,3,5,2,5,6,7,6,5,4,5,6,4,3,2,1,0,1,6,7,6,5,4,3,5,6,7,8,9,8,7,6],![3,4,6,1,4,5,6,7,6,5,4,5,5,2,3,2,1,0,7,6,5,4,3,2,6,7,8,9,10,9,8,7],![4,3,1,6,5,6,7,6,5,4,3,2,2,5,4,5,6,7,0,1,2,3,4,5,3,4,5,6,7,8,7,6],![5,4,2,5,6,7,8,7,6,5,4,3,3,6,5,6,7,6,1,0,1,2,3,4,4,5,6,7,8,9,8,7],![6,5,3,4,7,8,9,8,7,6,5,4,4,5,6,7,6,5,2,1,0,1,2,3,5,6,7,8,9,10,9,8],![5,6,4,3,6,7,8,9,8,7,6,5,5,4,7,6,5,4,3,2,1,0,1,2,6,7,8,9,10,11,10,9],![4,7,5,2,5,6,7,8,9,8,5,6,6,3,6,5,4,3,4,3,2,1,0,1,7,8,9,10,11,12,11,10],![3,6,6,1,4,5,6,7,8,7,4,5,7,2,5,4,3,2,5,4,3,2,1,0,8,9,10,11,12,11,10,9],![5,2,2,7,6,7,6,5,4,3,4,3,1,6,3,4,5,6,3,4,5,6,7,8,0,1,2,3,4,5,6,5],![6,3,3,8,7,8,7,6,5,4,5,4,2,7,4,5,6,7,4,5,6,7,8,9,1,0,1,2,3,4,5,6],![7,4,4,9,8,9,8,7,6,5,6,5,3,8,5,6,7,8,5,6,7,8,9,10,2,1,0,1,2,3,4,5],![8,5,5,10,9,8,7,6,5,6,7,6,4,9,6,7,8,9,6,7,8,9,10,11,3,2,1,0,1,2,3,4],![9,6,6,11,8,7,6,5,4,5,8,7,5,10,7,8,9,10,7,8,9,10,11,12,4,3,2,1,0,1,2,3],![8,5,7,10,7,6,5,4,3,4,9,8,6,9,6,7,8,9,8,9,10,11,12,11,5,4,3,2,1,0,1,2],![7,4,6,9,6,5,4,3,2,3,8,7,5,8,5,6,7,8,7,8,9,10,11,10,6,5,4,3,2,1,0,1],![6,3,5,8,5,4,3,2,1,2,7,6,4,7,4,5,6,7,6,7,8,9,10,9,5,6,5,4,3,2,1,0]]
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



def S : Finset (Fin 32) := {3, 13, 17, 23}
def rootM (other : Fin 32) : Fin 12 → Option (Fin 32) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 32) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 32)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 32) : List (PartialState (Fin 32)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 32 := 17
def portQ : Fin 32 := 23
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

def expected17 : List (PartialState (Fin 32)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,some 29,some 28,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,some 27,some 26,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,some 29,some 28,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,some 29,some 28,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 14,some 15,some 16,some 17])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream17_exact_box : PLift (stream 17=expected17) := ⟨by decide +kernel⟩
theorem stream17_exact : stream 17=expected17 := stream17_exact_box.down
def input17 : List Char := OddContact.leafChars 190 0x3628e49669ce04920718510040c343450a6871d79f20718510040c2a49669e8a504435d65544d208c61969b71d79f20718510080c3628e495d71b69960c0924d45565c34503ce04920718510080c3628db69960c04920718510040c3628dd79f20904c61969b7269e8a504435d65544d208b28080c38f429a279a592388d0d759551348231865a6dc75e7c824180c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves17_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors13
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected17 input17=some []) := ⟨by decide +kernel⟩
theorem enumeration17_checked : checkEnumeration StageH4.successors13
    edges [] allow prune S (rootM 17) faces input17=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 17) faces=expected17 from stream17_exact]
  exact leaves17_checked.down

def expected23 : List (PartialState (Fin 32)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,some 29,some 28,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,some 29,some 28,some 27,some 26,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,some 27,some 26,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 31,some 30,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 31,some 30,some 29,some 28,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 29,some 28,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 27,some 26,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 31,some 30,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 29,some 28,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,some 31,some 30,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 20,some 21,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,some 29,some 28,none,none,some 20,some 21,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,some 29,some 28,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,some 31,some 30,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,some 29,some 28,some 22,some 23])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream23_exact_box : PLift (stream 23=expected23) := ⟨by decide +kernel⟩
theorem stream23_exact : stream 23=expected23 := stream23_exact_box.down
def input23 : List Char := OddContact.leafChars 504 0x2a49669dd71b69960c0924d45565c34503ce04920718510080c3435d65544d208b2a49669df79d71b69960c04920718510080c3435d6a6871d79f20718510040c3434503ce04921f79d71b69960c0924d4556a689e696428080c28b0924d49e671b69960c04e3d04433628dd79f20718510080c3628e49669d45565c34503ce04c61969b71d79f20718510080c28b0924d455679f20718510040ca1f24720d28b0924d45565c33628e49669dd71b69960c04920718510080c28b08c61969b71d79f9e69648e23434503ce04920718510080c3628e495b71d79f20718510040c3628e495d71b69960c0924d45565c34503ce04920718510080c28b0924d45565c33628e495f79d71b69960c04920718510080c28b0924d45565c33628e495f79d71b69960c04920718510080c3628db69960c04920718510040c28b0924d4556a6869960c04e3d04433628dd79f20718510080c38f4110cd8a375c6da65830140c3628e49669e8a565c34503ce04c61969b71d79f20718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves23_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors13
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected23 input23=some []) := ⟨by decide +kernel⟩
theorem enumeration23_checked : checkEnumeration StageH4.successors13
    edges [] allow prune S (rootM 23) faces input23=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 23) faces=expected23 from stream23_exact]
  exact leaves23_checked.down

#print axioms oracle_valid
#print axioms enumeration17_checked
#print axioms enumeration23_checked
end StageH4.Row13
