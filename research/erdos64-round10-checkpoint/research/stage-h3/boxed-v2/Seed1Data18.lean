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

namespace R10Seed1.Data18
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,12),(12,24),(13,14),(13,35),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
abbrev H := OddContact.natEdgeGraph 36 edges
def center : Fin 36 := 8
def anchor : Fin 36 := 9
def neighbors : Fin 36 → Finset (Fin 36) := ![{2,4,13},{9,10,16},{0,12,18},{15,17,23},{0,5},{4,6},{5,7},{6,8},{7,9,29},{1,8},{1,11},{10,12},{2,11,24},{0,14,35},{13,15},{3,14},{1,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23,30},{3,22},{12,25},{24,26},{25,27},{26,28},{27,29},{8,28},{22,31},{30,32},{31,33},{32,34},{33,35},{13,34}]

def face0Labels : Fin 12 → Fin 36 := ![0,2,12,11,10,1,9,8,7,6,5,4]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 36 := ![1,9,8,29,28,27,26,25,24,12,11,10]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 36 := ![0,2,12,11,10,1,16,17,3,15,14,13]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 36 := ![0,2,18,19,20,21,22,23,3,15,14,13]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def face4Labels : Fin 12 → Fin 36 := ![3,15,14,13,35,34,33,32,31,30,22,23]
def face4 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face4Labels (by decide) (by decide)

def indexed : Fin 5 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3,face4]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3,face4]
def faces : List (Fin 12 → Fin 36) := faceFunctions copies
def links : List (PhaseConstraint 5) := [(0,2,1,9),(2,1,3,1),(2,8,4,0)]
def stored : Fin 5 → Fin 2 := ![0,1,0,0,0]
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
  apply OddContact.RowPhaseCertificatesFast.R_incidence2_2.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 36) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 1 else (if A=face2Labels then 0 else (if A=face3Labels then 0 else (if A=face4Labels then 0 else (0)))))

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

private theorem family_ne01 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (9 : Fin 36)∈Set.range face0 := by decide
  have hn : (9 : Fin 36)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face3 := by
  intro h
  have hy : (12 : Fin 36)∈Set.range face0 := by decide
  have hn : (12 : Fin 36)∉Set.range face3 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face2≠Set.range face3 := by
  intro h
  have hy : (12 : Fin 36)∈Set.range face2 := by decide
  have hn : (12 : Fin 36)∉Set.range face3 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 36 := 0
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face2 face3 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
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

def codes : Fin 36 → ℕ := ![21731107787545772490470949167459343856257071164397734419559096448,16716275033046202964603333715321990771415560124833604026314563658,27589480734215380677484232645692540656778902780499731200,25074406172940497357337959894337944121913668747840852404718072911,121596936225931122794546578081994747326875294272323584,6686494709163392479069695076256747423542076429187018186350936452,8358118386442078164898955737598518091301055289729309465187209669,10029742066785754752627492622029223210815822505489043091909272070,11701365940710376007104135628574271129263520219016294617646920263,1671623677448962775310671164442997377695795958439870184894500929,18387796682682832772400824384920285660862233298496727417444675659,20059483928071166950642040116720610998208872716812545813736112780,3343247354781240022537727339246909101061136111252907897303605954,58506828671720199840183587833132756348963525366301961284023222272,21731107807687902622572713608906728133146651921448916426839348173,23402661337780618505609863199022247153684688794800389246772109518,28417602513348448336684270806199648036984080208302116345628332097,5014871032152285748011440135271324561396602771998114758485881859,3343249047964943663096318137333622520883768912573247348953063554,30089238944444230142475795127927697797239347479760145043579544722,31761666090745045140755122102602767107347331447804402040084706515,33484711785487908818366079824960458680339215935976196879521760660,38630178416941833639243557669337380315875676385950772232936314325,5022625145111252029547819328144367245100329828334084707912003779,20059484127660455276263143344882783679697435708014470923264508684,40118968254737102726015767334903486943476100316924364833077429784,41790591932015788136386223303994990425781085245609068811455403609,43462215609294467702178074540468245356039325124135067792186648346,45133839485797193527459486976309263151123296612715943418020607835,13372989418739935788861203858373115626764878065300625421768884744,51820333993887827122112934291936228824300407876134495747403507094,53491957571724579751290146588995717480307856033760867959829030816,55163574873821827129933952002646171699492829536450395543722399713,56834790539536351273316231120431026623085350659437246546314405922,58480301473595828184480230231450927156417343279082294999906138339,58480709584285681302012576725720357033114112861866536388439364429]
def oracle : Fin 36 → Fin 36 → Option (List (Fin 36)) := packedTraceOracle (by decide) codes
def distance : Fin 36 → Fin 36 → ℕ := ![![0,5,1,4,1,2,3,4,5,6,4,3,2,1,2,3,6,5,2,3,4,5,6,5,3,4,5,6,7,6,7,6,5,4,3,2],![5,0,4,3,6,5,4,3,2,1,1,2,3,6,5,4,1,2,5,6,7,6,5,4,4,5,6,5,4,3,6,7,8,9,8,7],![1,4,0,5,2,3,4,5,6,5,3,2,1,2,3,4,5,6,1,2,3,4,5,6,2,3,4,5,6,7,6,7,6,5,4,3],![4,3,5,0,5,6,7,6,5,4,4,5,6,3,2,1,2,1,6,5,4,3,2,1,7,8,9,8,7,6,3,4,5,6,5,4],![1,6,2,5,0,1,2,3,4,5,5,4,3,2,3,4,7,6,3,4,5,6,7,6,4,5,6,7,6,5,8,7,6,5,4,3],![2,5,3,6,1,0,1,2,3,4,6,5,4,3,4,5,6,7,4,5,6,7,8,7,5,6,7,6,5,4,9,8,7,6,5,4],![3,4,4,7,2,1,0,1,2,3,5,6,5,4,5,6,5,6,5,6,7,8,9,8,6,7,6,5,4,3,10,9,8,7,6,5],![4,3,5,6,3,2,1,0,1,2,4,5,6,5,6,7,4,5,6,7,8,9,8,7,7,6,5,4,3,2,9,10,9,8,7,6],![5,2,6,5,4,3,2,1,0,1,3,4,5,6,7,6,3,4,7,8,9,8,7,6,6,5,4,3,2,1,8,9,10,9,8,7],![6,1,5,4,5,4,3,2,1,0,2,3,4,7,6,5,2,3,6,7,8,7,6,5,5,6,5,4,3,2,7,8,9,10,9,8],![4,1,3,4,5,6,5,4,3,2,0,1,2,5,6,5,2,3,4,5,6,7,6,5,3,4,5,6,5,4,7,8,9,8,7,6],![3,2,2,5,4,5,6,5,4,3,1,0,1,4,5,6,3,4,3,4,5,6,7,6,2,3,4,5,6,5,8,9,8,7,6,5],![2,3,1,6,3,4,5,6,5,4,2,1,0,3,4,5,4,5,2,3,4,5,6,7,1,2,3,4,5,6,7,8,7,6,5,4],![1,6,2,3,2,3,4,5,6,7,5,4,3,0,1,2,5,4,3,4,5,6,5,4,4,5,6,7,8,7,6,5,4,3,2,1],![2,5,3,2,3,4,5,6,7,6,6,5,4,1,0,1,4,3,4,5,6,5,4,3,5,6,7,8,9,8,5,6,5,4,3,2],![3,4,4,1,4,5,6,7,6,5,5,6,5,2,1,0,3,2,5,6,5,4,3,2,6,7,8,9,8,7,4,5,6,5,4,3],![6,1,5,2,7,6,5,4,3,2,2,3,4,5,4,3,0,1,6,7,6,5,4,3,5,6,7,6,5,4,5,6,7,8,7,6],![5,2,6,1,6,7,6,5,4,3,3,4,5,4,3,2,1,0,7,6,5,4,3,2,6,7,8,7,6,5,4,5,6,7,6,5],![2,5,1,6,3,4,5,6,7,6,4,3,2,3,4,5,6,7,0,1,2,3,4,5,3,4,5,6,7,8,5,6,7,6,5,4],![3,6,2,5,4,5,6,7,8,7,5,4,3,4,5,6,7,6,1,0,1,2,3,4,4,5,6,7,8,9,4,5,6,7,6,5],![4,7,3,4,5,6,7,8,9,8,6,5,4,5,6,5,6,5,2,1,0,1,2,3,5,6,7,8,9,10,3,4,5,6,7,6],![5,6,4,3,6,7,8,9,8,7,7,6,5,6,5,4,5,4,3,2,1,0,1,2,6,7,8,9,10,9,2,3,4,5,6,7],![6,5,5,2,7,8,9,8,7,6,6,7,6,5,4,3,4,3,4,3,2,1,0,1,7,8,9,10,9,8,1,2,3,4,5,6],![5,4,6,1,6,7,8,7,6,5,5,6,7,4,3,2,3,2,5,4,3,2,1,0,8,9,10,9,8,7,2,3,4,5,6,5],![3,4,2,7,4,5,6,7,6,5,3,2,1,4,5,6,5,6,3,4,5,6,7,8,0,1,2,3,4,5,8,9,8,7,6,5],![4,5,3,8,5,6,7,6,5,6,4,3,2,5,6,7,6,7,4,5,6,7,8,9,1,0,1,2,3,4,9,10,9,8,7,6],![5,6,4,9,6,7,6,5,4,5,5,4,3,6,7,8,7,8,5,6,7,8,9,10,2,1,0,1,2,3,10,11,10,9,8,7],![6,5,5,8,7,6,5,4,3,4,6,5,4,7,8,9,6,7,6,7,8,9,10,9,3,2,1,0,1,2,11,12,11,10,9,8],![7,4,6,7,6,5,4,3,2,3,5,6,5,8,9,8,5,6,7,8,9,10,9,8,4,3,2,1,0,1,10,11,12,11,10,9],![6,3,7,6,5,4,3,2,1,2,4,5,6,7,8,7,4,5,8,9,10,9,8,7,5,4,3,2,1,0,9,10,11,10,9,8],![7,6,6,3,8,9,10,9,8,7,7,8,7,6,5,4,5,4,5,4,3,2,1,2,8,9,10,11,10,9,0,1,2,3,4,5],![6,7,7,4,7,8,9,10,9,8,8,9,8,5,6,5,6,5,6,5,4,3,2,3,9,10,11,12,11,10,1,0,1,2,3,4],![5,8,6,5,6,7,8,9,10,9,9,8,7,4,5,6,7,6,7,6,5,4,3,4,8,9,10,11,12,11,2,1,0,1,2,3],![4,9,5,6,5,6,7,8,9,10,8,7,6,3,4,5,8,7,6,7,6,5,4,5,7,8,9,10,11,10,3,2,1,0,1,2],![3,8,4,5,4,5,6,7,8,9,7,6,5,2,3,4,7,6,5,6,7,6,5,6,6,7,8,9,10,9,4,3,2,1,0,1],![2,7,3,4,3,4,5,6,7,8,6,5,4,1,2,3,6,5,4,5,6,7,6,5,5,6,7,8,9,8,5,4,3,2,1,0]]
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



def S : Finset (Fin 36) := {7, 8, 9, 29}
def rootM (other : Fin 36) : Fin 12 → Option (Fin 36) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 36) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 36)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 36) : List (PartialState (Fin 36)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 36 := 7
def portQ : Fin 36 := 29
def centerFace : Fin 5 := 0
def centerPos : Fin 12 := 7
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

def expected7 : List (PartialState (Fin 36)) := [(Finset.univ,![some 8,some 9,none,none,none,none,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,some 34,some 35,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,some 32,some 33,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,none,none,some 30,some 31,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,none,none,some 23,some 22,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,some 1,some 10,none,none,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,none,none,none,none,some 4,some 5,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,some 34,some 35,none,none,some 4,some 5,some 6,some 7])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def _sync2 : PLift (stream 7=expected7) := ⟨by decide +kernel⟩
theorem stream7_exact : stream 7=expected7 := _sync2.down
def input7 : List Char := OddContact.leafChars 196 0x363aab10518720904a2cc08040c34e3c34500499a7a29aab10040c3638a181f7965c345004aa29aabb2d18721d71b69960c08080cb1e5d558d1051adb1f8218a334e3c35d67a9a2798921d71b69960c08080c1051adb2baa18a334e3c35d679f82798921d71b69960c08080c363aabb2d18720904a2cc08040c1051adb2baa9a279890504433ce3638a181f7965544d208080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def l7 : PLift (foldStates (fun state => checkLeaf (R10Seed1.successors18)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected7 input7=some []) := ⟨by decide +kernel⟩
theorem enumeration7_checked : checkEnumeration (R10Seed1.successors18)
    edges [] allow prune S (rootM 7) faces input7=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 7) faces=expected7 from stream7_exact]
  exact l7.down

def expected29 : List (PartialState (Fin 36)) := [(Finset.univ,![some 8,some 9,none,none,none,none,none,none,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,some 34,some 35,none,none,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,some 32,some 33,none,none,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,some 32,some 33,some 34,some 35,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 34,some 35,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 32,some 33,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 30,some 31,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 30,some 31,some 32,some 33,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,none,none,some 32,some 33,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,none,none,some 30,some 31,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 21,some 20,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 23,some 22,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 23,some 22,some 30,some 31,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 13,some 14,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,some 34,some 35,some 13,some 14,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,none,none,some 26,some 27,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,some 32,some 33,none,none,some 26,some 27,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 30,some 31,some 26,some 27,some 28,some 29]),(Finset.univ,![some 8,some 9,some 1,some 10,none,none,none,none,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,some 1,some 10,none,none,some 32,some 33,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,some 1,some 10,none,none,none,none,some 32,some 33,some 28,some 29]),(Finset.univ,![some 8,some 9,some 1,some 10,none,none,none,none,some 30,some 31,some 28,some 29])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def _sync3 : PLift (stream 29=expected29) := ⟨by decide +kernel⟩
theorem stream29_exact : stream 29=expected29 := _sync3.down
def input29 : List Char := OddContact.leafChars 580 0x3638a181f71d20904a2cc08040c10518720904aa29aab81f7965c33ce3638a171b69960c08080c3638a1b2d71d20904a2cc08040c34e3c35d65544d208c61969b72db2baa9a0a04920718510080c10518721d71b69f8218a334e3c35d67a9a2798904a2cc08080c10518721d71b6abaa18a334e3c35d679f82798904a2cc08080c3638a181f7965c345004a2cc6196abaa9a2798920718510080c3638a798921d71b69960c08040ca6338034d3638a181f71d20904a2cc08040cb1e5d558d1051872090504433ce3638a181f796554b2d71b69960c08080c3638a181f71d20904a2cc08040c10518721d7218a334e3c35d679f82baa9a2798904a2cc08080c34e3c35d65544d208c61969b72181f7a9a2798920718510080c10518721d72db1f8218a334e3c35d67a9a2798904a2cc08080c3638a1b2d71d20904a2cc08040c10518721d72db2334e3c35d679f8218a9a2798904a2cc08080c34e3c35d65544d208c61969b72db238a182798920718510080c10518721d72db2baa18a334e3c35d679f82798904a2cc08080c363aabb2d71d20904a2cc08040c34e3c35d65544d208c61969b72db2baa9a2798920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def l29 : PLift (foldStates (fun state => checkLeaf (R10Seed1.successors18)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected29 input29=some []) := ⟨by decide +kernel⟩
theorem enumeration29_checked : checkEnumeration (R10Seed1.successors18)
    edges [] allow prune S (rootM 29) faces input29=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 29) faces=expected29 from stream29_exact]
  exact l29.down

#print axioms oracle_valid
#print axioms enumeration7_checked
#print axioms enumeration29_checked
end R10Seed1.Data18
