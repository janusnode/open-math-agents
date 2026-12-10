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

namespace R10Seed1.Data19
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(10,24),(11,12),(13,14),(14,15),(15,35),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(25,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35)]
abbrev H := OddContact.natEdgeGraph 36 edges
def center : Fin 36 := 8
def anchor : Fin 36 := 9
def neighbors : Fin 36 → Finset (Fin 36) := ![{2,4,13},{9,10,16},{0,12,18},{15,17,23},{0,5},{4,6},{5,7},{6,8},{7,9,31},{1,8},{1,11,24},{10,12},{2,11},{0,14},{13,15},{3,14,35},{1,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22},{10,25},{24,26,32},{25,27},{26,28},{27,29},{28,30},{29,31},{8,30},{25,33},{32,34},{33,35},{15,34}]

def face0Labels : Fin 12 → Fin 36 := ![0,2,12,11,10,1,9,8,7,6,5,4]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 36 := ![1,9,8,31,30,29,28,27,26,25,24,10]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 36 := ![0,2,12,11,10,1,16,17,3,15,14,13]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 36 := ![0,2,18,19,20,21,22,23,3,15,14,13]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def face4Labels : Fin 12 → Fin 36 := ![1,10,24,25,32,33,34,35,15,3,17,16]
def face4 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face4Labels (by decide) (by decide)

def indexed : Fin 5 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3,face4]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3,face4]
def faces : List (Fin 12 → Fin 36) := faceFunctions copies
def links : List (PhaseConstraint 5) := [(0,4,1,11),(2,1,3,1),(0,4,4,1)]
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
  apply OddContact.RowPhaseCertificatesFast.R_incidence2_3.unique sigma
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

private theorem family_ne01 : Set.range face0≠Set.range face1 := by
  intro h
  have hy : (0 : Fin 36)∈Set.range face0 := by decide
  have hn : (0 : Fin 36)∉Set.range face1 := by decide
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
  have hy : (9 : Fin 36)∈Set.range face1 := by decide
  have hn : (9 : Fin 36)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 36 := 10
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

def codes : Fin 36 → ℕ := ![21731037859774242779962342276084494987649022641331589181791805568,26589264017077561740819536899674762404392433067875883180886106186,75325225385638798547256507064648983968579906932149609046784,25074355358452593345388383869146813202131817287064114678926734415,498182647717639810089257330401932479423417090003943030784,6686494908387812791635246662841860953082270299623104070219219332,8358131139869969253725131871571459044573724740320571272901972421,10030558286170784252005166634919720928972562751440727778908987910,15044615287511948098033253464298474049025627671903858147031544391,1671624374734392307837290119939158313799044135667799312851800129,2272361144669138926322389098078440617536512273598127862815436875,16716236772786855031415560122630784374989687988292734691593208460,3346920355801391555481164939711970419019238847176049839907021506,23402730086990100291391013144124887448423732390266090952091762688,25074354959907971748861127818176919742416497583092016419065091021,58506825516397019837747738800730427589569813892393433825884823758,28411072733748283688165468892518603827589782795151186678788657217,5014872327111017779687525448074562503407862929832673003629720579,3343247354557371006289129651360157519792121013866517336072659074,30089226191016339056548715869763737852366321404613170231642236050,35104084469375853827955323996508425375720487599725636325574259923,36775720900130320902676018190075159690304687667243356606218978708,38447344577409766572255782267154904676122093727637389406369568213,5014871031836056509431742055648127246444601650217355728539889859,41790590437783985234269652528647766296184063415990644905278481034,53491956878939293974253864270398721847356083636458943752607729176,41790592131240208448951774890580103955321279116008554014819325529,43462215808518888014742929228765894503945219148975217457024837274,45133839485797193527458779188986057296982285858291994620414768859,46805463163051559643355856916870433044594426719855235080763590558,48477086838773804362805494542779776002298469417808926493399447519,13372991708312979219873335736945943969203204774953645346994029064,55163574276002602358367287087319027469147632476710977110546945625,56834790539487700621226666442040212686654186239745963765298497570,58480301473547177532390665553060752115888693886973337897725212771,58480707692164520179588407317713416688680164969054088788472296399]
def oracle : Fin 36 → Fin 36 → Option (List (Fin 36)) := packedTraceOracle (by decide) codes
def distance : Fin 36 → Fin 36 → ℕ := ![![0,5,1,4,1,2,3,4,5,6,4,3,2,1,2,3,6,5,2,3,4,5,6,5,5,6,7,8,9,8,7,6,7,6,5,4],![5,0,4,3,6,5,4,3,2,1,1,2,3,6,5,4,1,2,5,6,7,6,5,4,2,3,4,5,6,5,4,3,4,5,6,5],![1,4,0,5,2,3,4,5,6,5,3,2,1,2,3,4,5,6,1,2,3,4,5,6,4,5,6,7,8,9,8,7,6,7,6,5],![4,3,5,0,5,6,7,6,5,4,4,5,6,3,2,1,2,1,6,5,4,3,2,1,5,6,7,8,9,8,7,6,5,4,3,2],![1,6,2,5,0,1,2,3,4,5,5,4,3,2,3,4,7,6,3,4,5,6,7,6,6,7,8,9,8,7,6,5,8,7,6,5],![2,5,3,6,1,0,1,2,3,4,6,5,4,3,4,5,6,7,4,5,6,7,8,7,7,8,9,8,7,6,5,4,9,8,7,6],![3,4,4,7,2,1,0,1,2,3,5,6,5,4,5,6,5,6,5,6,7,8,9,8,6,7,8,7,6,5,4,3,8,9,8,7],![4,3,5,6,3,2,1,0,1,2,4,5,6,5,6,7,4,5,6,7,8,9,8,7,5,6,7,6,5,4,3,2,7,8,9,8],![5,2,6,5,4,3,2,1,0,1,3,4,5,6,7,6,3,4,7,8,9,8,7,6,4,5,6,5,4,3,2,1,6,7,8,7],![6,1,5,4,5,4,3,2,1,0,2,3,4,7,6,5,2,3,6,7,8,7,6,5,3,4,5,6,5,4,3,2,5,6,7,6],![4,1,3,4,5,6,5,4,3,2,0,1,2,5,6,5,2,3,4,5,6,7,6,5,1,2,3,4,5,6,5,4,3,4,5,6],![3,2,2,5,4,5,6,5,4,3,1,0,1,4,5,6,3,4,3,4,5,6,7,6,2,3,4,5,6,7,6,5,4,5,6,7],![2,3,1,6,3,4,5,6,5,4,2,1,0,3,4,5,4,5,2,3,4,5,6,7,3,4,5,6,7,8,7,6,5,6,7,6],![1,6,2,3,2,3,4,5,6,7,5,4,3,0,1,2,5,4,3,4,5,6,5,4,6,7,8,9,10,9,8,7,6,5,4,3],![2,5,3,2,3,4,5,6,7,6,6,5,4,1,0,1,4,3,4,5,6,5,4,3,7,6,7,8,9,10,9,8,5,4,3,2],![3,4,4,1,4,5,6,7,6,5,5,6,5,2,1,0,3,2,5,6,5,4,3,2,6,5,6,7,8,9,8,7,4,3,2,1],![6,1,5,2,7,6,5,4,3,2,2,3,4,5,4,3,0,1,6,7,6,5,4,3,3,4,5,6,7,6,5,4,5,6,5,4],![5,2,6,1,6,7,6,5,4,3,3,4,5,4,3,2,1,0,7,6,5,4,3,2,4,5,6,7,8,7,6,5,6,5,4,3],![2,5,1,6,3,4,5,6,7,6,4,3,2,3,4,5,6,7,0,1,2,3,4,5,5,6,7,8,9,10,9,8,7,8,7,6],![3,6,2,5,4,5,6,7,8,7,5,4,3,4,5,6,7,6,1,0,1,2,3,4,6,7,8,9,10,11,10,9,8,9,8,7],![4,7,3,4,5,6,7,8,9,8,6,5,4,5,6,5,6,5,2,1,0,1,2,3,7,8,9,10,11,12,11,10,9,8,7,6],![5,6,4,3,6,7,8,9,8,7,7,6,5,6,5,4,5,4,3,2,1,0,1,2,8,9,10,11,12,11,10,9,8,7,6,5],![6,5,5,2,7,8,9,8,7,6,6,7,6,5,4,3,4,3,4,3,2,1,0,1,7,8,9,10,11,10,9,8,7,6,5,4],![5,4,6,1,6,7,8,7,6,5,5,6,7,4,3,2,3,2,5,4,3,2,1,0,6,7,8,9,10,9,8,7,6,5,4,3],![5,2,4,5,6,7,6,5,4,3,1,2,3,6,7,6,3,4,5,6,7,8,7,6,0,1,2,3,4,5,6,5,2,3,4,5],![6,3,5,6,7,8,7,6,5,4,2,3,4,7,6,5,4,5,6,7,8,9,8,7,1,0,1,2,3,4,5,6,1,2,3,4],![7,4,6,7,8,9,8,7,6,5,3,4,5,8,7,6,5,6,7,8,9,10,9,8,2,1,0,1,2,3,4,5,2,3,4,5],![8,5,7,8,9,8,7,6,5,6,4,5,6,9,8,7,6,7,8,9,10,11,10,9,3,2,1,0,1,2,3,4,3,4,5,6],![9,6,8,9,8,7,6,5,4,5,5,6,7,10,9,8,7,8,9,10,11,12,11,10,4,3,2,1,0,1,2,3,4,5,6,7],![8,5,9,8,7,6,5,4,3,4,6,7,8,9,10,9,6,7,10,11,12,11,10,9,5,4,3,2,1,0,1,2,5,6,7,8],![7,4,8,7,6,5,4,3,2,3,5,6,7,8,9,8,5,6,9,10,11,10,9,8,6,5,4,3,2,1,0,1,6,7,8,9],![6,3,7,6,5,4,3,2,1,2,4,5,6,7,8,7,4,5,8,9,10,9,8,7,5,6,5,4,3,2,1,0,7,8,9,8],![7,4,6,5,8,9,8,7,6,5,3,4,5,6,5,4,5,6,7,8,9,8,7,6,2,1,2,3,4,5,6,7,0,1,2,3],![6,5,7,4,7,8,9,8,7,6,4,5,6,5,4,3,6,5,8,9,8,7,6,5,3,2,3,4,5,6,7,8,1,0,1,2],![5,6,6,3,6,7,8,9,8,7,5,6,7,4,3,2,5,4,7,8,7,6,5,4,4,3,4,5,6,7,8,9,2,1,0,1],![4,5,5,2,5,6,7,8,7,6,6,7,6,3,2,1,4,3,6,7,6,5,4,3,5,4,5,6,7,8,9,8,3,2,1,0]]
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



def S : Finset (Fin 36) := {7, 8, 9, 31}
def rootM (other : Fin 36) : Fin 12 → Option (Fin 36) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 36) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 36)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 36) : List (PartialState (Fin 36)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 36 := 7
def portQ : Fin 36 := 31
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

def expected7 : List (PartialState (Fin 36)) := [(Finset.univ,![some 8,some 9,none,none,none,none,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,none,none,some 32,some 33,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,none,none,some 23,some 22,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,some 1,some 10,none,none,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,some 1,some 10,some 24,some 25,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,some 1,some 10,some 24,some 25,some 32,some 33,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,none,none,none,none,some 4,some 5,some 6,some 7])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def _sync2 : PLift (stream 7=expected7) := ⟨by decide +kernel⟩
theorem stream7_exact : stream 7=expected7 := _sync2.down
def input7 : List Char := OddContact.leafChars 166 0x34e3e38a181969b71d79f20718512baa9a2798904a2cc08080c34e3e38a1b2d18721f79d71b69960a0504435d65544d208080caa069864da182c128d34e3c35e9a2798904a2cc08040c34e3c34500499a7a29821b2d18721f79d71b69960a2cc08080c34e3e38a181969b71d79f2071adb2baa9a2798904a2cc08080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def l7 : PLift (foldStates (fun state => checkLeaf (R10Seed1.successors19)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected7 input7=some []) := ⟨by decide +kernel⟩
theorem enumeration7_checked : checkEnumeration (R10Seed1.successors19)
    edges [] allow prune S (rootM 7) faces input7=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 7) faces=expected7 from stream7_exact]
  exact l7.down

def expected31 : List (PartialState (Fin 36)) := [(Finset.univ,![some 8,some 9,none,none,none,none,none,none,none,none,some 30,some 31]),(Finset.univ,![some 8,some 9,none,none,none,none,some 34,some 35,none,none,some 30,some 31]),(Finset.univ,![some 8,some 9,none,none,none,none,some 19,some 18,none,none,some 30,some 31]),(Finset.univ,![some 8,some 9,none,none,none,none,some 21,some 20,none,none,some 30,some 31]),(Finset.univ,![some 8,some 9,none,none,none,none,some 23,some 22,none,none,some 30,some 31]),(Finset.univ,![some 8,some 9,none,none,none,none,some 23,some 22,some 21,some 20,some 30,some 31]),(Finset.univ,![some 8,some 9,none,none,none,none,none,none,some 21,some 20,some 30,some 31]),(Finset.univ,![some 8,some 9,none,none,none,none,some 13,some 14,none,none,some 30,some 31]),(Finset.univ,![some 8,some 9,none,none,none,none,none,none,some 28,some 29,some 30,some 31]),(Finset.univ,![some 8,some 9,none,none,none,none,some 21,some 20,some 28,some 29,some 30,some 31]),(Finset.univ,![some 8,some 9,none,none,none,none,some 23,some 22,some 28,some 29,some 30,some 31]),(Finset.univ,![some 8,some 9,some 1,some 10,none,none,none,none,none,none,some 30,some 31]),(Finset.univ,![some 8,some 9,some 1,some 10,none,none,none,none,some 21,some 20,some 30,some 31]),(Finset.univ,![some 8,some 9,some 1,some 10,some 11,some 12,none,none,none,none,some 30,some 31])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def _sync3 : PLift (stream 31=expected31) := ⟨by decide +kernel⟩
theorem stream31_exact : stream 31=expected31 := _sync3.down
def input31 : List Char := OddContact.leafChars 340 0x34e3e38a181960a2ccaabb2d79f2090504435d65544d208080ca182c128da182c128d34e3c35e9a2798904a2cc08040c10518721f79d71b6998218a33c35d6569a2798904a2cc08080c10518721f79d72baa9a279890504433e38a181960a2cc08080c34eb2d79d71b69960a2cc08040c10518721f79456baa9a279890504433e38a181960a2cc08080c34e3c35e9a2798904a2cc08040c34e3c35e9a2798904a2cc08040c10518721f79d71b6998218a33c35d6569a2798904a2cc08080c10518721f7adb124e9a279890504433e38a181960a2cc08080c34e3e3b2d79f20904a2cc08040c10518721f7adb2baa9a279890504433e38a181960a2cc08080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def l31 : PLift (foldStates (fun state => checkLeaf (R10Seed1.successors19)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected31 input31=some []) := ⟨by decide +kernel⟩
theorem enumeration31_checked : checkEnumeration (R10Seed1.successors19)
    edges [] allow prune S (rootM 31) faces input31=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 31) faces=expected31 from stream31_exact]
  exact l31.down

#print axioms oracle_valid
#print axioms enumeration7_checked
#print axioms enumeration31_checked
end R10Seed1.Data19
