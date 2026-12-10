import PackedLeafInput
import Seed1PhaseCertificates
import PackedTraceSoundness
import Seed1Targets
import FiniteGraphHelpers
import OddAllPrunes
import OddRowRoots
import OddSupportChoice
import OddPhaseConstraints
import OddPhaseLabels

namespace R10Seed1.Data20
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(5,35),(6,7),(7,8),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(19,30),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
abbrev H := OddContact.natEdgeGraph 36 edges
def center : Fin 36 := 5
def anchor : Fin 36 := 4
def neighbors : Fin 36 → Finset (Fin 36) := ![{2,4,13},{9,10,16},{0,12,18},{15,17,23},{0,5},{4,6,35},{5,7},{6,8},{7,9},{1,8},{1,11,29},{10,12},{2,11},{0,14},{13,15},{3,14,24},{1,17},{3,16},{2,19},{18,20,30},{19,21},{20,22},{21,23},{3,22},{15,25},{24,26},{25,27},{26,28},{27,29},{10,28},{19,31},{30,32},{31,33},{32,34},{33,35},{5,34}]

def face0Labels : Fin 12 → Fin 36 := ![0,2,12,11,10,1,9,8,7,6,5,4]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 36 := ![0,2,18,19,30,31,32,33,34,35,5,4]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 36 := ![0,2,12,11,10,1,16,17,3,15,14,13]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 36 := ![0,2,18,19,20,21,22,23,3,15,14,13]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def face4Labels : Fin 12 → Fin 36 := ![1,10,29,28,27,26,25,24,15,3,17,16]
def face4 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face4Labels (by decide) (by decide)

def indexed : Fin 5 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3,face4]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3,face4]
def faces : List (Fin 12 → Fin 36) := faceFunctions copies
def links : List (PhaseConstraint 5) := [(0,1,1,1),(2,1,3,1),(0,4,4,1)]
def stored : Fin 5 → Fin 2 := ![0,0,0,0,0]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  intro c hc
  simp only [links,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  all_goals unfold SharedPhaseConstraint; decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.R_incidence2_4.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 36) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 0 else (if A=face3Labels then 0 else (if A=face4Labels then 0 else (0)))))

set_option maxRecDepth 100000 in
theorem phase_binding : ∀ a, phase (fun i => indexed a i)=stored a := by decide
theorem copies_indexed : ∀ A∈copies, ∃ a : Fin 5, A=indexed a := by
  intro A hA
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

private theorem family_ne01 : Set.range face0≠Set.range face1 := by
  intro h
  have hy : (12 : Fin 36)∈Set.range face0 := by decide
  have hn : (12 : Fin 36)∉Set.range face1 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (9 : Fin 36)∈Set.range face0 := by decide
  have hn : (9 : Fin 36)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face1≠Set.range face2 := by
  intro h
  have hy : (18 : Fin 36)∈Set.range face1 := by decide
  have hn : (18 : Fin 36)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 36 := 0
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face1 face2 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
def known : Fin 2 → (cycleGraph 12).Copy H := ![face0,face1]
theorem known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin 2, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact False.elim ((by decide : center∉Set.range face2) hm)
  · exact False.elim ((by decide : center∉Set.range face3) hm)
  · exact False.elim ((by decide : center∉Set.range face4) hm)

def codes : Fin 36 → ℕ := ![6686481955638201295279405545599785349278247687752619968284598400,15044613195144705010738198391025991588791590301737417118322827338,114781142922572364639458420741025273408210014898757425963776,25074406172939737376486547824820478205800656280670631319795725391,8358117888210750104066449511736588024700688833281475261480566784,58506828656492545735701705935642930782188307865384965955786916228,8358118386442077982211251071235653315840451200193932008195641797,10029742063720763668041219519900609394398632199352574574776574470,11701365740999449174081872560829669616836969772653464611302175303,13372988720773735648834585311410118985674537309477938673404350529,1671687445099250061416348372925195669229808912805218515530592331,20059484127295575385607691513910533114410157392004809997375029900,3343247354776298927643402922125968513436551362779360421311161026,83143204255837028780872634168024040916900302553088,21731107804623671707279149503879345778819293486361323720163513293,23402661337788599232483697639814868192172557024986032902301868238,1671623677278685526339994682433506188817471982159809865593393217,5014871032152208543612088904202580374693693002913273706995004419,3350185245382545945340356684646266992273562015339380107089813634,30402655630214188675841874026754024229096307439282663706149856402,31760849868295024745277073405564482365033291736140200284498769107,33432473545573721940431727961366904019624680296787017403098285460,35104097222901046218063650875875155936701624323925314100587746773,5022625145111252029547819328144367245100329828334084707912003779,25074355159423535807552402372049955866120593895405090946770858959,40118968254737102726015767334903486943476100466803588685921093144,41790591932015788136386223303994990425781094840221830012196984537,43462228362722358788104456900386928489709981451345381987908699930,48477086641081493569085358996381346210069125060834056944457996125,16716236773248656143054043209817897084380316856894372104106451594,51820333993814851143976463393919164680150393153105031979680478419,53491957571724579751290146588995717480307251570851632391254566814,55163574873821815252334051813250980286114620659798771813320619999,56834790539487700806812760024089213483722889610777316197708990626,58480301473595828184480230231408739744441747804600484717231225059,58480709584091078693648654331008185982047406933787966341177954629]
def oracle : Fin 36 → Fin 36 → Option (List (Fin 36)) := packedTraceOracle (by decide) codes
def distance : Fin 36 → Fin 36 → ℕ := ![![0,5,1,4,1,2,3,4,5,6,4,3,2,1,2,3,6,5,2,3,4,5,6,5,4,5,6,7,6,5,4,5,6,5,4,3],![5,0,4,3,6,5,4,3,2,1,1,2,3,6,5,4,1,2,5,6,7,6,5,4,5,6,5,4,3,2,7,8,9,8,7,6],![1,4,0,5,2,3,4,5,6,5,3,2,1,2,3,4,5,6,1,2,3,4,5,6,5,6,7,6,5,4,3,4,5,6,5,4],![4,3,5,0,5,6,7,6,5,4,4,5,6,3,2,1,2,1,6,5,4,3,2,1,2,3,4,5,6,5,6,7,8,9,8,7],![1,6,2,5,0,1,2,3,4,5,5,4,3,2,3,4,7,6,3,4,5,6,7,6,5,6,7,8,7,6,5,6,5,4,3,2],![2,5,3,6,1,0,1,2,3,4,6,5,4,3,4,5,6,7,4,5,6,7,8,7,6,7,8,9,8,7,6,5,4,3,2,1],![3,4,4,7,2,1,0,1,2,3,5,6,5,4,5,6,5,6,5,6,7,8,9,8,7,8,9,8,7,6,7,6,5,4,3,2],![4,3,5,6,3,2,1,0,1,2,4,5,6,5,6,7,4,5,6,7,8,9,8,7,8,9,8,7,6,5,8,7,6,5,4,3],![5,2,6,5,4,3,2,1,0,1,3,4,5,6,7,6,3,4,7,8,9,8,7,6,7,8,7,6,5,4,9,8,7,6,5,4],![6,1,5,4,5,4,3,2,1,0,2,3,4,7,6,5,2,3,6,7,8,7,6,5,6,7,6,5,4,3,8,9,8,7,6,5],![4,1,3,4,5,6,5,4,3,2,0,1,2,5,6,5,2,3,4,5,6,7,6,5,6,5,4,3,2,1,6,7,8,9,8,7],![3,2,2,5,4,5,6,5,4,3,1,0,1,4,5,6,3,4,3,4,5,6,7,6,7,6,5,4,3,2,5,6,7,8,7,6],![2,3,1,6,3,4,5,6,5,4,2,1,0,3,4,5,4,5,2,3,4,5,6,7,6,7,6,5,4,3,4,5,6,7,6,5],![1,6,2,3,2,3,4,5,6,7,5,4,3,0,1,2,5,4,3,4,5,6,5,4,3,4,5,6,7,6,5,6,7,6,5,4],![2,5,3,2,3,4,5,6,7,6,6,5,4,1,0,1,4,3,4,5,6,5,4,3,2,3,4,5,6,7,6,7,8,7,6,5],![3,4,4,1,4,5,6,7,6,5,5,6,5,2,1,0,3,2,5,6,5,4,3,2,1,2,3,4,5,6,7,8,9,8,7,6],![6,1,5,2,7,6,5,4,3,2,2,3,4,5,4,3,0,1,6,7,6,5,4,3,4,5,6,5,4,3,8,9,10,9,8,7],![5,2,6,1,6,7,6,5,4,3,3,4,5,4,3,2,1,0,7,6,5,4,3,2,3,4,5,6,5,4,7,8,9,10,9,8],![2,5,1,6,3,4,5,6,7,6,4,3,2,3,4,5,6,7,0,1,2,3,4,5,6,7,8,7,6,5,2,3,4,5,6,5],![3,6,2,5,4,5,6,7,8,7,5,4,3,4,5,6,7,6,1,0,1,2,3,4,7,8,9,8,7,6,1,2,3,4,5,6],![4,7,3,4,5,6,7,8,9,8,6,5,4,5,6,5,6,5,2,1,0,1,2,3,6,7,8,9,8,7,2,3,4,5,6,7],![5,6,4,3,6,7,8,9,8,7,7,6,5,6,5,4,5,4,3,2,1,0,1,2,5,6,7,8,9,8,3,4,5,6,7,8],![6,5,5,2,7,8,9,8,7,6,6,7,6,5,4,3,4,3,4,3,2,1,0,1,4,5,6,7,8,7,4,5,6,7,8,9],![5,4,6,1,6,7,8,7,6,5,5,6,7,4,3,2,3,2,5,4,3,2,1,0,3,4,5,6,7,6,5,6,7,8,9,8],![4,5,5,2,5,6,7,8,7,6,6,7,6,3,2,1,4,3,6,7,6,5,4,3,0,1,2,3,4,5,8,9,10,9,8,7],![5,6,6,3,6,7,8,9,8,7,5,6,7,4,3,2,5,4,7,8,7,6,5,4,1,0,1,2,3,4,9,10,11,10,9,8],![6,5,7,4,7,8,9,8,7,6,4,5,6,5,4,3,6,5,8,9,8,7,6,5,2,1,0,1,2,3,10,11,12,11,10,9],![7,4,6,5,8,9,8,7,6,5,3,4,5,6,5,4,5,6,7,8,9,8,7,6,3,2,1,0,1,2,9,10,11,12,11,10],![6,3,5,6,7,8,7,6,5,4,2,3,4,7,6,5,4,5,6,7,8,9,8,7,4,3,2,1,0,1,8,9,10,11,10,9],![5,2,4,5,6,7,6,5,4,3,1,2,3,6,7,6,3,4,5,6,7,8,7,6,5,4,3,2,1,0,7,8,9,10,9,8],![4,7,3,6,5,6,7,8,9,8,6,5,4,5,6,7,8,7,2,1,2,3,4,5,8,9,10,9,8,7,0,1,2,3,4,5],![5,8,4,7,6,5,6,7,8,9,7,6,5,6,7,8,9,8,3,2,3,4,5,6,9,10,11,10,9,8,1,0,1,2,3,4],![6,9,5,8,5,4,5,6,7,8,8,7,6,7,8,9,10,9,4,3,4,5,6,7,10,11,12,11,10,9,2,1,0,1,2,3],![5,8,6,9,4,3,4,5,6,7,9,8,7,6,7,8,9,10,5,4,5,6,7,8,9,10,11,12,11,10,3,2,1,0,1,2],![4,7,5,8,3,2,3,4,5,6,8,7,6,5,6,7,8,9,6,5,6,7,8,9,8,9,10,11,10,9,4,3,2,1,0,1],![3,6,4,7,2,1,2,3,4,5,7,6,5,4,5,6,7,8,5,6,7,8,9,8,7,8,9,10,9,8,5,4,3,2,1,0]]
def lengths (u v : Fin 36) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def _sync1 : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := _sync1.down
def next (u v : Fin 36) : Fin 36 :=
  ⟨packedCell codes u v % 36, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 36) : Prop :=
  (∀ v : Fin 36, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 36, distance u v≤36) ∧
  (∀ v : Fin 36, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)
instance (u : Fin 36) : Decidable (RowGood u) := by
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b34 : PLift (RowGood 34) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b35 : PLift (RowGood 35) := ⟨by decide +kernel⟩
theorem all_rows : ∀ u : Fin 36, RowGood u := by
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
  · exact b34.down
  · exact b35.down
theorem distance_zero (u v : Fin 36) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 36) : distance u v≤36 := (all_rows u).2.1 v
theorem local_step (u v : Fin 36) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 36) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    36 u (distance_bound u v)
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



def S : Finset (Fin 36) := {4, 5, 6, 35}
def rootM (other : Fin 36) : Fin 12 → Option (Fin 36) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 36) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 36)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 36) : List (PartialState (Fin 36)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 36 := 6
def portQ : Fin 36 := 35
def centerFace : Fin 5 := 0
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

def expected6 : List (PartialState (Fin 36)) := [(Finset.univ,![some 5,some 4,none,none,none,none,none,none,none,none,some 7,some 6]),(Finset.univ,![some 5,some 4,none,none,none,none,some 24,some 25,none,none,some 7,some 6]),(Finset.univ,![some 5,some 4,none,none,none,none,some 20,some 21,none,none,some 7,some 6]),(Finset.univ,![some 5,some 4,some 0,some 2,none,none,none,none,none,none,some 7,some 6]),(Finset.univ,![some 5,some 4,some 0,some 2,some 18,some 19,none,none,none,none,some 7,some 6]),(Finset.univ,![some 5,some 4,some 0,some 2,some 18,some 19,some 20,some 21,none,none,some 7,some 6]),(Finset.univ,![some 5,some 4,none,none,none,none,none,none,some 9,some 8,some 7,some 6])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def _sync2 : PLift (stream 6=expected6) := ⟨by decide +kernel⟩
theorem stream6_exact : stream 6=expected6 := _sync2.down
def input6 : List Char := OddContact.leafChars 166 0x1269e8a6aac92071858e28607de4d45565c345004a2cc08080c1058e28607de4d456cb472090504433d865a6dc74a2cc08080ca9e5124cda1230008d1058e28607de4d456cb472090504433d865a6dc74a2cc08080c34e3d866cb4720904a2cc08040c1269e8a6aaecb471858e28607de4d45565c345004a2cc08080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def l6 : PLift (foldStates (fun state => checkLeaf (R10Seed1.successors20)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected6 input6=some []) := ⟨by decide +kernel⟩
theorem enumeration6_checked : checkEnumeration (R10Seed1.successors20)
    edges [] allow prune S (rootM 6) faces input6=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 6) faces=expected6 from stream6_exact]
  exact l6.down

def expected35 : List (PartialState (Fin 36)) := [(Finset.univ,![some 5,some 4,none,none,none,none,none,none,none,none,some 34,some 35]),(Finset.univ,![some 5,some 4,none,none,none,none,some 28,some 29,none,none,some 34,some 35]),(Finset.univ,![some 5,some 4,none,none,none,none,some 26,some 27,none,none,some 34,some 35]),(Finset.univ,![some 5,some 4,none,none,none,none,some 24,some 25,none,none,some 34,some 35]),(Finset.univ,![some 5,some 4,none,none,none,none,some 24,some 25,some 26,some 27,some 34,some 35]),(Finset.univ,![some 5,some 4,none,none,none,none,none,none,some 26,some 27,some 34,some 35]),(Finset.univ,![some 5,some 4,none,none,none,none,some 22,some 23,none,none,some 34,some 35]),(Finset.univ,![some 5,some 4,none,none,none,none,some 16,some 17,none,none,some 34,some 35]),(Finset.univ,![some 5,some 4,none,none,none,none,none,none,some 32,some 33,some 34,some 35]),(Finset.univ,![some 5,some 4,none,none,none,none,some 26,some 27,some 32,some 33,some 34,some 35]),(Finset.univ,![some 5,some 4,none,none,none,none,some 24,some 25,some 32,some 33,some 34,some 35]),(Finset.univ,![some 5,some 4,some 0,some 2,none,none,none,none,none,none,some 34,some 35]),(Finset.univ,![some 5,some 4,some 0,some 2,none,none,none,none,some 26,some 27,some 34,some 35]),(Finset.univ,![some 5,some 4,some 0,some 2,some 12,some 11,none,none,none,none,some 34,some 35])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def _sync3 : PLift (stream 35=expected35) := ⟨by decide +kernel⟩
theorem stream35_exact : stream 35=expected35 := _sync3.down
def input35 : List Char := OddContact.leafChars 356 0x34e3d865a6dc74a0504435d65544de7e0862b6caea2cc08080ca1230008da1230008d1269e8a583c345004a2cc08040c1269e8a5a6583c35d65544de7e08628c518720904a2cc08080c1269e8a6aae08628c51872090504433d865a6dc74a2cc08080c1269e8a5046cb628607de4d45565c33d865a6dc74a2cc08080c34e3c35ecb628607de4d4556a689e610518720904a2cc08080c1269e8a6aada6dc74a2cc08040c1269e8a583c345004a2cc08040c1269e8a583c345004a2cc08040c1269e8a5a6583c35d65544de7e08628c518720904a2cc08080c34e3d865a6dca689e61058e2b6c74a0504435d65544d208080c1269e8a6aaecb628c51872090504433d865a6dc74a2cc08080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def l35 : PLift (foldStates (fun state => checkLeaf (R10Seed1.successors20)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected35 input35=some []) := ⟨by decide +kernel⟩
theorem enumeration35_checked : checkEnumeration (R10Seed1.successors20)
    edges [] allow prune S (rootM 35) faces input35=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 35) faces=expected35 from stream35_exact]
  exact l35.down

#print axioms oracle_valid
#print axioms enumeration6_checked
#print axioms enumeration35_checked
end R10Seed1.Data20
