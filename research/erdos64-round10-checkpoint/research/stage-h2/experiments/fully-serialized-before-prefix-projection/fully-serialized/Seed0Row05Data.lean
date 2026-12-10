import PackedLeafInput
import Seed0PhaseCertificates
import PackedTraceSoundness
import Seed0Targets
import FiniteGraphHelpers
import OddAllPrunes
import OddRowRoots
import OddSupportChoice
import OddPhaseConstraints

namespace StageH2.Row05
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(8,33),(10,11),(10,26),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33)]
abbrev H := OddContact.natEdgeGraph 34 edges
def center : Fin 34 := 3
def anchor : Fin 34 := 13
def neighbors : Fin 34 → Finset (Fin 34) := ![{2,4,13},{9,10,14},{0,12,18},{13,17,25},{0,5},{4,6},{5,7},{6,8},{7,9,33},{1,8},{1,11,26},{10,12},{2,11},{0,3},{1,15},{14,16},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{22,24},{23,25},{3,24},{10,27},{26,28},{27,29},{28,30},{29,31},{30,32},{31,33},{8,32}]

def face0Labels : Fin 12 → Fin 34 := ![0,2,12,11,10,1,14,15,16,17,3,13]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 34 := ![0,2,18,19,20,21,22,23,24,25,3,13]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 34 := ![0,2,12,11,10,1,9,8,7,6,5,4]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 34 := ![1,9,8,33,32,31,30,29,28,27,26,10]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def indexed : Fin 4 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3]
def faces : List (Fin 12 → Fin 34) := faceFunctions copies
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
  apply OddContact.RowPhaseCertificatesFast.R_incidence1_2.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 34) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 0 else (if A=face3Labels then 1 else (0))))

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
  have hy : (12 : Fin 34)∈Set.range face0 := by decide
  have hn : (12 : Fin 34)∉Set.range face1 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (14 : Fin 34)∈Set.range face0 := by decide
  have hn : (14 : Fin 34)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face1≠Set.range face2 := by
  intro h
  have hy : (18 : Fin 34)∈Set.range face1 := by decide
  have hn : (18 : Fin 34)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 34 := 0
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

def codes : Fin 34 → ℕ := ![1632441883700748437769117912059419621985161736661121782521984,3673001268345881046316618028691966714692556582556357686239306,18681850385537820433422453549477671860523217337159000832,5305446241363032911729445913307107704922457599788700595442765,2040556125051452662125598025326315435717941701167227584118784,2448667495253533028570941810175448693347282223238061432521092,2856778745349313145603096634592787213325749137194452650316229,3264889994684929723518515578679590140132754571572122733797894,13467671218953346904345126928722825088237918054639993790165575,3264889824407650304891256179543486080486947731402877235892289,408150169857253114889221090966945609527089752035596114899019,4081112493356168678959025414869869123738421351766144526107276,4489223742691769307947846501891330815136257563986113520476866,4349706994698280293872938639598838921458089984,408111249335636876548060869394682510748533116997919722704961,5713557490698634990620698490583344359295893518684580967670672,6121668740034251568536120135313311909102389590145477992846289,6529779989369846397915269274369123407128870387825229884568579,816222498671233161848499290539306545938786798308238645796994,7346002488041098447786991534225038228950971709373104186270866,7754113737376717880197794540234261596949556522188691439695059,8162224986712334458113127084511482184906580041131843814769940,8570336236047951036023016440135661444647218672990885844440405,9794666870413066946657064216061001786795947856004853662836248,10202781233390414424876768238613072601847243861024443623380569,1224333748006881608944726822287945118193514732718772710027459,4082806314459249367484325217145865528705756152900070834479754,10623645959261737449801923439704147077682401798816232911775386,11835226230346858739782288671228414792919099042351446953408219,12243337455363088072511483056405743647001978927602975156324124,12651447148257920958508530230296188667951043682604211326277469,13059458785383384153441929978271460917449326508746045242075168,13461194853268998633717640076293494147226676462679395425196129,13461294489661946854881102011168335299506091858668299512480264]
def oracle : Fin 34 → Fin 34 → Option (List (Fin 34)) := packedTraceOracle (by decide) codes
def distance : Fin 34 → Fin 34 → ℕ := ![![0,5,1,2,1,2,3,4,5,6,4,3,2,1,6,5,4,3,2,3,4,5,6,5,4,3,5,6,7,8,9,8,7,6],![5,0,4,5,6,5,4,3,2,1,1,2,3,6,1,2,3,4,5,6,7,8,9,8,7,6,2,3,4,5,6,5,4,3],![1,4,0,3,2,3,4,5,6,5,3,2,1,2,5,6,5,4,1,2,3,4,5,6,5,4,4,5,6,7,8,9,8,7],![2,5,3,0,3,4,5,6,7,6,6,5,4,1,4,3,2,1,4,5,6,5,4,3,2,1,7,8,9,10,11,10,9,8],![1,6,2,3,0,1,2,3,4,5,5,4,3,2,7,6,5,4,3,4,5,6,7,6,5,4,6,7,8,9,8,7,6,5],![2,5,3,4,1,0,1,2,3,4,6,5,4,3,6,7,6,5,4,5,6,7,8,7,6,5,7,8,9,8,7,6,5,4],![3,4,4,5,2,1,0,1,2,3,5,6,5,4,5,6,7,6,5,6,7,8,9,8,7,6,6,7,8,7,6,5,4,3],![4,3,5,6,3,2,1,0,1,2,4,5,6,5,4,5,6,7,6,7,8,9,10,9,8,7,5,6,7,6,5,4,3,2],![5,2,6,7,4,3,2,1,0,1,3,4,5,6,3,4,5,6,7,8,9,10,11,10,9,8,4,5,6,5,4,3,2,1],![6,1,5,6,5,4,3,2,1,0,2,3,4,7,2,3,4,5,6,7,8,9,10,9,8,7,3,4,5,6,5,4,3,2],![4,1,3,6,5,6,5,4,3,2,0,1,2,5,2,3,4,5,4,5,6,7,8,9,8,7,1,2,3,4,5,6,5,4],![3,2,2,5,4,5,6,5,4,3,1,0,1,4,3,4,5,6,3,4,5,6,7,8,7,6,2,3,4,5,6,7,6,5],![2,3,1,4,3,4,5,6,5,4,2,1,0,3,4,5,6,5,2,3,4,5,6,7,6,5,3,4,5,6,7,8,7,6],![1,6,2,1,2,3,4,5,6,7,5,4,3,0,5,4,3,2,3,4,5,6,5,4,3,2,6,7,8,9,10,9,8,7],![6,1,5,4,7,6,5,4,3,2,2,3,4,5,0,1,2,3,6,7,8,9,8,7,6,5,3,4,5,6,7,6,5,4],![5,2,6,3,6,7,6,5,4,3,3,4,5,4,1,0,1,2,7,8,9,8,7,6,5,4,4,5,6,7,8,7,6,5],![4,3,5,2,5,6,7,6,5,4,4,5,6,3,2,1,0,1,6,7,8,7,6,5,4,3,5,6,7,8,9,8,7,6],![3,4,4,1,4,5,6,7,6,5,5,6,5,2,3,2,1,0,5,6,7,6,5,4,3,2,6,7,8,9,10,9,8,7],![2,5,1,4,3,4,5,6,7,6,4,3,2,3,6,7,6,5,0,1,2,3,4,5,6,5,5,6,7,8,9,10,9,8],![3,6,2,5,4,5,6,7,8,7,5,4,3,4,7,8,7,6,1,0,1,2,3,4,5,6,6,7,8,9,10,11,10,9],![4,7,3,6,5,6,7,8,9,8,6,5,4,5,8,9,8,7,2,1,0,1,2,3,4,5,7,8,9,10,11,12,11,10],![5,8,4,5,6,7,8,9,10,9,7,6,5,6,9,8,7,6,3,2,1,0,1,2,3,4,8,9,10,11,12,13,12,11],![6,9,5,4,7,8,9,10,11,10,8,7,6,5,8,7,6,5,4,3,2,1,0,1,2,3,9,10,11,12,13,14,13,12],![5,8,6,3,6,7,8,9,10,9,9,8,7,4,7,6,5,4,5,4,3,2,1,0,1,2,10,11,12,13,14,13,12,11],![4,7,5,2,5,6,7,8,9,8,8,7,6,3,6,5,4,3,6,5,4,3,2,1,0,1,9,10,11,12,13,12,11,10],![3,6,4,1,4,5,6,7,8,7,7,6,5,2,5,4,3,2,5,6,5,4,3,2,1,0,8,9,10,11,12,11,10,9],![5,2,4,7,6,7,6,5,4,3,1,2,3,6,3,4,5,6,5,6,7,8,9,10,9,8,0,1,2,3,4,5,6,5],![6,3,5,8,7,8,7,6,5,4,2,3,4,7,4,5,6,7,6,7,8,9,10,11,10,9,1,0,1,2,3,4,5,6],![7,4,6,9,8,9,8,7,6,5,3,4,5,8,5,6,7,8,7,8,9,10,11,12,11,10,2,1,0,1,2,3,4,5],![8,5,7,10,9,8,7,6,5,6,4,5,6,9,6,7,8,9,8,9,10,11,12,13,12,11,3,2,1,0,1,2,3,4],![9,6,8,11,8,7,6,5,4,5,5,6,7,10,7,8,9,10,9,10,11,12,13,14,13,12,4,3,2,1,0,1,2,3],![8,5,9,10,7,6,5,4,3,4,6,7,8,9,6,7,8,9,10,11,12,13,14,13,12,11,5,4,3,2,1,0,1,2],![7,4,8,9,6,5,4,3,2,3,5,6,7,8,5,6,7,8,9,10,11,12,13,12,11,10,6,5,4,3,2,1,0,1],![6,3,7,8,5,4,3,2,1,2,4,5,6,7,4,5,6,7,8,9,10,11,12,11,10,9,5,6,5,4,3,2,1,0]]
def lengths (u v : Fin 34) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def neighbors_valid_box : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := neighbors_valid_box.down

def next (u v : Fin 34) : Fin 34 :=
  ⟨packedCell codes u v % 34, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 34) : Prop :=
  (∀ v : Fin 34, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 34, distance u v≤34) ∧
  (∀ v : Fin 34, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)
instance (u : Fin 34) : Decidable (RowGood u) := by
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b32 : PLift (RowGood 32) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b33 : PLift (RowGood 33) := ⟨by decide +kernel⟩
theorem all_rows : ∀ u : Fin 34, RowGood u := by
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
  · exact b32.down
  · exact b33.down
theorem distance_zero (u v : Fin 34) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 34) : distance u v≤34 := (all_rows u).2.1 v
theorem local_step (u v : Fin 34) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 34) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    34 u (distance_bound u v)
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



def S : Finset (Fin 34) := {3, 13, 17, 25}
def rootM (other : Fin 34) : Fin 12 → Option (Fin 34) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 34) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 34)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 34) : List (PartialState (Fin 34)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 34 := 17
def portQ : Fin 34 := 25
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

def expected17 : List (PartialState (Fin 34)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,some 31,some 30,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,some 29,some 28,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,some 31,some 30,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 2,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 2,none,none,some 31,some 30,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 2,some 18,some 19,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 2,some 18,some 19,some 31,some 30,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 14,some 15,some 16,some 17])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream17_exact_box : PLift (stream 17=expected17) := ⟨by decide +kernel⟩
theorem stream17_exact : stream 17=expected17 := stream17_exact_box.down
def input17 : List Char := OddContact.leafChars 202 0x3649669e8a4e3d04436585d65544d208c2ca04920718510080c343450aea79d71b68a2cc08040c3436585d65544e8a6aad03ce04922181f79d71b68a2cc08080c99230008d99230008d3649669df82120904a2cc08040c36495d79f82120904a2cc08040c36495f82120904a69b71d7a8a6aad04436585d65544d208080c3649669e8a6aad04436585d65544d208c2ca04920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves17_checked : PLift (foldStates (fun state => checkLeaf (StageH2.Targets.successors05)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected17 input17=some []) := ⟨by decide +kernel⟩
theorem enumeration17_checked : checkEnumeration (StageH2.Targets.successors05)
    edges [] allow prune S (rootM 17) faces input17=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 17) faces=expected17 from stream17_exact]
  exact leaves17_checked.down

def expected25 : List (PartialState (Fin 34)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,some 31,some 30,none,none,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,some 31,some 30,some 29,some 28,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,some 29,some 28,none,none,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,some 29,some 28,some 27,some 26,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 33,some 32,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 33,some 32,some 31,some 30,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 31,some 30,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 31,some 30,some 29,some 28,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 29,some 28,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 27,some 26,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 33,some 32,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 31,some 30,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 29,some 28,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,some 33,some 32,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 22,some 23,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,some 31,some 30,none,none,some 22,some 23,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,some 31,some 30,some 29,some 28,some 22,some 23,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,some 29,some 28,none,none,some 22,some 23,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 33,some 32,some 22,some 23,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 31,some 30,some 22,some 23,some 24,some 25]),(Finset.univ,![some 3,some 13,none,none,none,none,some 29,some 28,some 22,some 23,some 24,some 25]),(Finset.univ,![some 3,some 13,some 0,some 2,none,none,none,none,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,some 0,some 2,none,none,some 31,some 30,none,none,some 24,some 25]),(Finset.univ,![some 3,some 13,some 0,some 2,none,none,some 31,some 30,some 29,some 28,some 24,some 25]),(Finset.univ,![some 3,some 13,some 0,some 2,none,none,none,none,some 33,some 32,some 24,some 25]),(Finset.univ,![some 3,some 13,some 0,some 2,none,none,none,none,some 31,some 30,some 24,some 25]),(Finset.univ,![some 3,some 13,some 0,some 2,none,none,none,none,some 29,some 28,some 24,some 25]),(Finset.univ,![some 3,some 13,some 0,some 2,some 12,some 11,none,none,none,none,some 24,some 25])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream25_exact_box : PLift (stream 25=expected25) := ⟨by decide +kernel⟩
theorem stream25_exact : stream 25=expected25 := stream25_exact_box.down
def input25 : List Char := OddContact.leafChars 584 0x3434503ce04922181f79d71b68a2e8a6aad85d65544d208080c99230008d99230008d99230008d99230008d99230008d99230008d10518722181f79d9e69643434503ce04a69b7165544d208080c3649669df82120904a2cc08040c3436585d682120904a2cc08040c36495d79f82120904a2cc08040c38f4110cd9257de75c6da28140c10518722181f9643434503ce04a69b71d7a8a565544d208080c3649669e8a565d86434503ce04922181f79d71b68a2cc08080c34365881f79d71b68a2cc08040caa124720d3649669e8a5d71b68a2cc08040c34365879f82120904a2cc08040c3649669e8a6120904a2cc08040c3649669db68a04920718510040c3434503ce04a2cc0924d45565d8aea71d79f82120718510080c3649669df82120904a2cc08040c3649669df82120904a2cc08040c34365879f82120904a2cc08040c343658aea82120904a2cc08040c36495d79f82120904a2cc08040c36495d79f82120904a2cc08040c10518722181f9643434503ce04a69b72aad85d65544d208080c3434503ce04a2cc0924d45565d8aeaa6879f82120718510080c3649669e8a6aad86434503ce04922181f79d71b68a2cc08080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves25_checked : PLift (foldStates (fun state => checkLeaf (StageH2.Targets.successors05)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected25 input25=some []) := ⟨by decide +kernel⟩
theorem enumeration25_checked : checkEnumeration (StageH2.Targets.successors05)
    edges [] allow prune S (rootM 25) faces input25=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 25) faces=expected25 from stream25_exact]
  exact leaves25_checked.down

#print axioms oracle_valid
#print axioms enumeration17_checked
#print axioms enumeration25_checked
end StageH2.Row05
