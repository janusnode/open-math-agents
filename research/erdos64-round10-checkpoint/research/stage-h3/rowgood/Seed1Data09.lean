import PackedLeafInput
import Seed1PhaseCertificates
import PackedTraceSoundness
import Seed1Targets
import FiniteGraphHelpers
import OddAllPrunes
import OddRowRoots
import OddSupportChoice
import OddPhaseConstraints

namespace R10Seed1.Data09
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31)]
abbrev H := OddContact.natEdgeGraph 32 edges
def center : Fin 32 := 3
def anchor : Fin 32 := 15
def neighbors : Fin 32 → Finset (Fin 32) := ![{2,4,13},{9,10,16},{0,12,18},{15,17,23},{0,5},{4,6},{5,7},{6,8},{7,9,31},{1,8},{1,11,24},{10,12},{2,11},{0,14},{13,15},{3,14},{1,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22},{10,25},{24,26},{25,27},{26,28},{27,29},{28,30},{29,31},{8,30}]

def face0Labels : Fin 12 → Fin 32 := ![0,2,12,11,10,1,16,17,3,15,14,13]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 32 := ![0,2,18,19,20,21,22,23,3,15,14,13]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 32 := ![0,2,12,11,10,1,9,8,7,6,5,4]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 32 := ![1,9,8,31,30,29,28,27,26,25,24,10]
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
  apply OddContact.RowPhaseCertificatesFast.R_incidence1_6.unique sigma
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
  have hy : (16 : Fin 32)∈Set.range face0 := by decide
  have hn : (16 : Fin 32)∉Set.range face2 := by decide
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

def codes : Fin 32 → ℕ := ![398545381762877975739253021407757808800947547043733446784,896728825279756822780857483325094640207694456891226759242,4560998629381227033986156986975351641598581194892032,1693821103199582647455229299581719939283098782829254603855,498182647717639810089257330401932479423417090003943030784,597819212708382087053452590533321719233071125226392142212,697455748376297154688256024604540203702419708790049100229,797092283858626128568210798302697642845404979188681695750,3088732597910713644343172615604564387772161905748420620871,797092242287024000217591840708858906369029804601895030849,99645277396367722640561879713576130783858591656870981707,996365354823282661099157608325588310321912787582025515660,1096001890305607741198204758724285543435965048957803438786,4954511262440979261803657334164998696992768,1295274961270268167161674905214624242587917506940034143181,298909606446984798277898304157621976130390197907527360718,99636535482333929773614340516680187211967519188416991297,1594184567717247655741032609688587449629918688870759412739,199273070964662549846665522309911845480590527914159120514,1793457638681909497627512020963443841605129265434420389010,1893094174164237763718793602087310426705038636323551130835,2192003020444783640338434172381621656801207472965170054548,2291640316093550114513166599762498925094963511054363874773,298909606446991872348606174431624188350303371595669582019,996730234713937404969964826172680619250040777131359249034,2394390493308228587395284558479213412284849398268435727896,2690186457928619527331897163831817834950058686240900093529,2789822987473597391767735636775501637216387354972148835994,2889459142965499951825608481963598566159066137424581998299,2989071359060583739651145540108785134958789811857362896798,3087151453759220087374707565459034474185307079875653138399,3087175779053367016518167403129682102641849687659339874824]
def oracle : Fin 32 → Fin 32 → Option (List (Fin 32)) := packedTraceOracle (by decide) codes
def distance : Fin 32 → Fin 32 → ℕ := ![![0,5,1,4,1,2,3,4,5,6,4,3,2,1,2,3,6,5,2,3,4,5,6,5,5,6,7,8,9,8,7,6],![5,0,4,3,6,5,4,3,2,1,1,2,3,6,5,4,1,2,5,6,7,6,5,4,2,3,4,5,6,5,4,3],![1,4,0,5,2,3,4,5,6,5,3,2,1,2,3,4,5,6,1,2,3,4,5,6,4,5,6,7,8,9,8,7],![4,3,5,0,5,6,7,6,5,4,4,5,6,3,2,1,2,1,6,5,4,3,2,1,5,6,7,8,9,8,7,6],![1,6,2,5,0,1,2,3,4,5,5,4,3,2,3,4,7,6,3,4,5,6,7,6,6,7,8,9,8,7,6,5],![2,5,3,6,1,0,1,2,3,4,6,5,4,3,4,5,6,7,4,5,6,7,8,7,7,8,9,8,7,6,5,4],![3,4,4,7,2,1,0,1,2,3,5,6,5,4,5,6,5,6,5,6,7,8,9,8,6,7,8,7,6,5,4,3],![4,3,5,6,3,2,1,0,1,2,4,5,6,5,6,7,4,5,6,7,8,9,8,7,5,6,7,6,5,4,3,2],![5,2,6,5,4,3,2,1,0,1,3,4,5,6,7,6,3,4,7,8,9,8,7,6,4,5,6,5,4,3,2,1],![6,1,5,4,5,4,3,2,1,0,2,3,4,7,6,5,2,3,6,7,8,7,6,5,3,4,5,6,5,4,3,2],![4,1,3,4,5,6,5,4,3,2,0,1,2,5,6,5,2,3,4,5,6,7,6,5,1,2,3,4,5,6,5,4],![3,2,2,5,4,5,6,5,4,3,1,0,1,4,5,6,3,4,3,4,5,6,7,6,2,3,4,5,6,7,6,5],![2,3,1,6,3,4,5,6,5,4,2,1,0,3,4,5,4,5,2,3,4,5,6,7,3,4,5,6,7,8,7,6],![1,6,2,3,2,3,4,5,6,7,5,4,3,0,1,2,5,4,3,4,5,6,5,4,6,7,8,9,10,9,8,7],![2,5,3,2,3,4,5,6,7,6,6,5,4,1,0,1,4,3,4,5,6,5,4,3,7,8,9,10,11,10,9,8],![3,4,4,1,4,5,6,7,6,5,5,6,5,2,1,0,3,2,5,6,5,4,3,2,6,7,8,9,10,9,8,7],![6,1,5,2,7,6,5,4,3,2,2,3,4,5,4,3,0,1,6,7,6,5,4,3,3,4,5,6,7,6,5,4],![5,2,6,1,6,7,6,5,4,3,3,4,5,4,3,2,1,0,7,6,5,4,3,2,4,5,6,7,8,7,6,5],![2,5,1,6,3,4,5,6,7,6,4,3,2,3,4,5,6,7,0,1,2,3,4,5,5,6,7,8,9,10,9,8],![3,6,2,5,4,5,6,7,8,7,5,4,3,4,5,6,7,6,1,0,1,2,3,4,6,7,8,9,10,11,10,9],![4,7,3,4,5,6,7,8,9,8,6,5,4,5,6,5,6,5,2,1,0,1,2,3,7,8,9,10,11,12,11,10],![5,6,4,3,6,7,8,9,8,7,7,6,5,6,5,4,5,4,3,2,1,0,1,2,8,9,10,11,12,11,10,9],![6,5,5,2,7,8,9,8,7,6,6,7,6,5,4,3,4,3,4,3,2,1,0,1,7,8,9,10,11,10,9,8],![5,4,6,1,6,7,8,7,6,5,5,6,7,4,3,2,3,2,5,4,3,2,1,0,6,7,8,9,10,9,8,7],![5,2,4,5,6,7,6,5,4,3,1,2,3,6,7,6,3,4,5,6,7,8,7,6,0,1,2,3,4,5,6,5],![6,3,5,6,7,8,7,6,5,4,2,3,4,7,8,7,4,5,6,7,8,9,8,7,1,0,1,2,3,4,5,6],![7,4,6,7,8,9,8,7,6,5,3,4,5,8,9,8,5,6,7,8,9,10,9,8,2,1,0,1,2,3,4,5],![8,5,7,8,9,8,7,6,5,6,4,5,6,9,10,9,6,7,8,9,10,11,10,9,3,2,1,0,1,2,3,4],![9,6,8,9,8,7,6,5,4,5,5,6,7,10,11,10,7,8,9,10,11,12,11,10,4,3,2,1,0,1,2,3],![8,5,9,8,7,6,5,4,3,4,6,7,8,9,10,9,6,7,10,11,12,11,10,9,5,4,3,2,1,0,1,2],![7,4,8,7,6,5,4,3,2,3,5,6,7,8,9,8,5,6,9,10,11,10,9,8,6,5,4,3,2,1,0,1],![6,3,7,6,5,4,3,2,1,2,4,5,6,7,8,7,4,5,8,9,10,9,8,7,5,6,5,4,3,2,1,0]]
def lengths (u v : Fin 32) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := by decide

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
theorem row_good00 : RowGood 0 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good01 : RowGood 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good02 : RowGood 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good03 : RowGood 3 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good04 : RowGood 4 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good05 : RowGood 5 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good06 : RowGood 6 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good07 : RowGood 7 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good08 : RowGood 8 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good09 : RowGood 9 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good10 : RowGood 10 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good11 : RowGood 11 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good12 : RowGood 12 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good13 : RowGood 13 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good14 : RowGood 14 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good15 : RowGood 15 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good16 : RowGood 16 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good17 : RowGood 17 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good18 : RowGood 18 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good19 : RowGood 19 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good20 : RowGood 20 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good21 : RowGood 21 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good22 : RowGood 22 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good23 : RowGood 23 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good24 : RowGood 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good25 : RowGood 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good26 : RowGood 26 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good27 : RowGood 27 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good28 : RowGood 28 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good29 : RowGood 29 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good30 : RowGood 30 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good31 : RowGood 31 := by decide
theorem all_rows : ∀ u : Fin 32, RowGood u := by
  intro u
  fin_cases u
  · exact row_good00
  · exact row_good01
  · exact row_good02
  · exact row_good03
  · exact row_good04
  · exact row_good05
  · exact row_good06
  · exact row_good07
  · exact row_good08
  · exact row_good09
  · exact row_good10
  · exact row_good11
  · exact row_good12
  · exact row_good13
  · exact row_good14
  · exact row_good15
  · exact row_good16
  · exact row_good17
  · exact row_good18
  · exact row_good19
  · exact row_good20
  · exact row_good21
  · exact row_good22
  · exact row_good23
  · exact row_good24
  · exact row_good25
  · exact row_good26
  · exact row_good27
  · exact row_good28
  · exact row_good29
  · exact row_good30
  · exact row_good31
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



def S : Finset (Fin 32) := {3, 15, 17, 23}
def rootM (other : Fin 32) : Fin 12 → Option (Fin 32) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 32) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 32)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 32) : List (PartialState (Fin 32)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 32 := 17
def portQ : Fin 32 := 23
def centerFace : Fin 4 := 0
def centerPos : Fin 12 := 8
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

def expected17 : List (PartialState (Fin 32)) := [(Finset.univ,![some 3,some 15,none,none,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 15,none,none,some 29,some 28,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 15,none,none,some 27,some 26,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 15,none,none,some 27,some 26,some 25,some 24,none,none,some 16,some 17]),(Finset.univ,![some 3,some 15,none,none,none,none,some 25,some 24,none,none,some 16,some 17]),(Finset.univ,![some 3,some 15,some 14,some 13,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 15,none,none,none,none,none,none,some 10,some 1,some 16,some 17]),(Finset.univ,![some 3,some 15,none,none,none,none,some 25,some 24,some 10,some 1,some 16,some 17]),(Finset.univ,![some 3,some 15,none,none,some 27,some 26,some 25,some 24,some 10,some 1,some 16,some 17])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem stream17_exact : stream 17=expected17 := by decide
def input17 : List Char := OddContact.leafChars 202 0x34e3e28db71d79f20718510040c8a39257de75c6da6585d65544d24503ce34c2ca2481c61440c20400179d82c128d3649669e8a5004920718510040c105187209050a6860a2cc08040c105187209050a6860a2cc08040c34e3e28db71d79f20904a6196a69e8a504435d65544d208080c34e3e28dd79f20904a2cc08040c34e3e28e49669e8a504435d65544d208c2ca04920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leaves17_checked : foldStates (fun state => checkLeaf (R10Seed1.successors09)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected17 input17=some [] := by decide
theorem enumeration17_checked : checkEnumeration (R10Seed1.successors09)
    edges [] allow prune S (rootM 17) faces input17=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 17) faces=expected17 from stream17_exact]
  exact leaves17_checked

def expected23 : List (PartialState (Fin 32)) := [(Finset.univ,![some 3,some 15,none,none,none,none,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 15,none,none,some 29,some 28,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 15,none,none,some 29,some 28,some 27,some 26,none,none,some 22,some 23]),(Finset.univ,![some 3,some 15,none,none,some 27,some 26,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 15,none,none,none,none,some 31,some 30,none,none,some 22,some 23]),(Finset.univ,![some 3,some 15,none,none,none,none,some 31,some 30,some 29,some 28,some 22,some 23]),(Finset.univ,![some 3,some 15,none,none,none,none,some 29,some 28,none,none,some 22,some 23]),(Finset.univ,![some 3,some 15,none,none,none,none,some 27,some 26,none,none,some 22,some 23]),(Finset.univ,![some 3,some 15,none,none,none,none,none,none,some 29,some 28,some 22,some 23]),(Finset.univ,![some 3,some 15,none,none,none,none,some 7,some 6,none,none,some 22,some 23]),(Finset.univ,![some 3,some 15,none,none,none,none,none,none,some 20,some 21,some 22,some 23]),(Finset.univ,![some 3,some 15,none,none,some 29,some 28,none,none,some 20,some 21,some 22,some 23]),(Finset.univ,![some 3,some 15,none,none,some 27,some 26,none,none,some 20,some 21,some 22,some 23]),(Finset.univ,![some 3,some 15,none,none,none,none,some 31,some 30,some 20,some 21,some 22,some 23]),(Finset.univ,![some 3,some 15,none,none,none,none,some 29,some 28,some 20,some 21,some 22,some 23]),(Finset.univ,![some 3,some 15,some 14,some 13,none,none,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 15,some 14,some 13,none,none,some 29,some 28,none,none,some 22,some 23]),(Finset.univ,![some 3,some 15,some 14,some 13,none,none,some 27,some 26,none,none,some 22,some 23]),(Finset.univ,![some 3,some 15,some 14,some 13,none,none,none,none,some 29,some 28,some 22,some 23])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem stream23_exact : stream 23=expected23 := by decide
def input23 : List Char := OddContact.leafChars 438 0x3649669dd79f20904a2cc08040c36495b71d79f20904a2cc08040c10518721f79d96434e3c345004a61969b728a565544d208080c4110cf38d9259a7a2959551348230b29865a6dc75e7c824180c34e3e28e495d79f20718510040c34e3e28e495f20904a2cc08040c34e3e28db71d79f20718510040c34e3e28dd79f20904a2cc08040c34e3e28e49669d45565c345004921f79d71b69960a2cc08080c34e3e28e494720904a2cc08040c34e3c35d671b69960a2cc08040c34e3e28e495b69960a2cc08040c10518721f79d9648e23c345004a61969b728a565544d208080c34e3e28e495f20904a2cc08040c34e3e28e495f20904a2cc08040c10518721f79d71b8e23c345004a6196a69e8a565544d208080c34e3e28dd79f20904a2cc08040c34e3e28dd79f20904a2cc08040c34e3e28e49669e8a565c345004921f79d71b69960a2cc08080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leaves23_checked : foldStates (fun state => checkLeaf (R10Seed1.successors09)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected23 input23=some [] := by decide
theorem enumeration23_checked : checkEnumeration (R10Seed1.successors09)
    edges [] allow prune S (rootM 23) faces input23=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 23) faces=expected23 from stream23_exact]
  exact leaves23_checked

#print axioms oracle_valid
#print axioms enumeration17_checked
#print axioms enumeration23_checked
end R10Seed1.Data09
