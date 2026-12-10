import PackedLeafInput
import Seed0PhaseCertificates
import PackedTraceSoundness
import Seed0Targets
import FiniteGraphHelpers
import OddAllPrunes
import OddRowRoots
import OddSupportChoice
import OddPhaseConstraints
import OddPhaseLabels

namespace StageH2.Row17
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(11,35),(12,31),(14,15),(15,16),(15,26),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25),(24,32),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35)]
abbrev H := OddContact.natEdgeGraph 36 edges
def center : Fin 36 := 15
def anchor : Fin 36 := 14
def neighbors : Fin 36 → Finset (Fin 36) := ![{2,4,13},{9,10,14},{0,12,18},{13,17,25},{0,5},{4,6},{5,7},{6,8},{7,9},{1,8},{1,11},{10,12,35},{2,11,31},{0,3},{1,15},{14,16,26},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{22,24},{23,25,32},{3,24},{15,27},{26,28},{27,29},{28,30},{29,31},{12,30},{24,33},{32,34},{33,35},{11,34}]

def face0Labels : Fin 12 → Fin 36 := ![0,2,12,11,10,1,14,15,16,17,3,13]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 36 := ![1,10,11,12,31,30,29,28,27,26,15,14]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 36 := ![0,2,12,11,10,1,9,8,7,6,5,4]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 36 := ![0,2,12,11,35,34,33,32,24,25,3,13]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def face4Labels : Fin 12 → Fin 36 := ![0,2,18,19,20,21,22,23,24,25,3,13]
def face4 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face4Labels (by decide) (by decide)

def indexed : Fin 5 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3,face4]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3,face4]
def faces : List (Fin 12 → Fin 36) := faceFunctions copies
def links : List (PhaseConstraint 5) := [(0,2,1,3),(2,0,3,0),(0,0,4,0)]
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
  apply OddContact.RowPhaseCertificatesFast.R_incidence2_1.unique sigma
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

private theorem family_ne01 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (14 : Fin 36)∈Set.range face0 := by decide
  have hn : (14 : Fin 36)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face3 := by
  intro h
  have hy : (10 : Fin 36)∈Set.range face0 := by decide
  have hn : (10 : Fin 36)∉Set.range face3 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face2≠Set.range face3 := by
  intro h
  have hy : (10 : Fin 36)∈Set.range face2 := by decide
  have hn : (10 : Fin 36)∉Set.range face3 := by decide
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

def codes : Fin 36 → ℕ := ![3343316402676461280502755606167652710358398197752947373054894208,16716236772788375364202784192373479022667491538174098064207814730,20059408802123400284004548453150514515436160313893201395283141376,22044536048475759629217139043606092076441162859007323088995800141,91501706696720384,6686494709114742012566223979915583004412977397727704450363048324,8358118386393439390408583288480689162921696241269701552832270789,13372976664753702450653504838869494153653388425709348102935699974,15044613095508169525374199118836058335423245876278159261132681799,1671623677278685503141555994978895751093572943011975696706965569,18387860450061739702589055338306549482699897096353999785006772299,58506826413113664642224467850020759494577896410998060044031935116,18387862442796248312198221012147569406185673502383061812956897986,1224034838418219149859944015121396232977328609811464865972224,1671623677619240067778418975832407042338285677506891444811206721,23402744054786918205780837311081095795251496203294011494120874896,25075171182405882818522443413282466907889562398809494033180988369,5014871032152285729167310442512948023143535562805008521717625859,3343247354557371006289129651360157519792121013866517336072659074,30089238745219809829954845031739635372777423220034143909097055378,31761665891520624831088667391826624284069774019877955441481561299,33484711586215598205735270753723492590022136742267429970291279124,38447344378136707485199858231451972515349101955964710535191942485,40118968055416141277179373755063390777075023876061300524088124952,53491956975462187724208920485540063972760089973258885734271915609,40118966162321206978378954404220384968730359954732921348942475459,25074356354818708226319851687236859272946837632998815043585635279,43462215808518888014742929231466537907490655813997035713917994650,48477074086878022795723831494943672955544397731104140881841477341,50148710318335859684981739825978247276385839222436902279016736542,51820333994058104407331171223283381918402695767366887066988050399,20059486018881579308926105018283241842152981368157540935487505164,55163575073091465468015436925169586696664502247997982295394977880,56834790738760759708281882517620948736810150793184971522966694048,58480301672820248494146684942227049377896162456800399412695546083,58480707293156197088765506507333539125277149608050974559197508299]
def oracle : Fin 36 → Fin 36 → Option (List (Fin 36)) := packedTraceOracle (by decide) codes
def distance : Fin 36 → Fin 36 → ℕ := ![![0,5,1,2,1,2,3,4,5,6,4,3,2,1,6,5,4,3,2,3,4,5,6,5,4,3,6,7,6,5,4,3,5,6,5,4],![5,0,4,5,6,5,4,3,2,1,1,2,3,6,1,2,3,4,5,6,7,8,9,8,7,6,3,4,5,6,5,4,6,5,4,3],![1,4,0,3,2,3,4,5,6,5,3,2,1,2,5,6,5,4,1,2,3,4,5,6,5,4,7,6,5,4,3,2,6,5,4,3],![2,5,3,0,3,4,5,6,7,6,6,5,4,1,4,3,2,1,4,5,6,5,4,3,2,1,4,5,6,7,6,5,3,4,5,6],![1,6,2,3,0,1,2,3,4,5,5,4,3,2,7,6,5,4,3,4,5,6,7,6,5,4,7,8,7,6,5,4,6,7,6,5],![2,5,3,4,1,0,1,2,3,4,6,5,4,3,6,7,6,5,4,5,6,7,8,7,6,5,8,9,8,7,6,5,7,8,7,6],![3,4,4,5,2,1,0,1,2,3,5,6,5,4,5,6,7,6,5,6,7,8,9,8,7,6,7,8,9,8,7,6,8,9,8,7],![4,3,5,6,3,2,1,0,1,2,4,5,6,5,4,5,6,7,6,7,8,9,10,9,8,7,6,7,8,9,8,7,9,8,7,6],![5,2,6,7,4,3,2,1,0,1,3,4,5,6,3,4,5,6,7,8,9,10,11,10,9,8,5,6,7,8,7,6,8,7,6,5],![6,1,5,6,5,4,3,2,1,0,2,3,4,7,2,3,4,5,6,7,8,9,10,9,8,7,4,5,6,7,6,5,7,6,5,4],![4,1,3,6,5,6,5,4,3,2,0,1,2,5,2,3,4,5,4,5,6,7,8,7,6,7,4,5,6,5,4,3,5,4,3,2],![3,2,2,5,4,5,6,5,4,3,1,0,1,4,3,4,5,6,3,4,5,6,7,6,5,6,5,6,5,4,3,2,4,3,2,1],![2,3,1,4,3,4,5,6,5,4,2,1,0,3,4,5,6,5,2,3,4,5,6,7,6,5,6,5,4,3,2,1,5,4,3,2],![1,6,2,1,2,3,4,5,6,7,5,4,3,0,5,4,3,2,3,4,5,6,5,4,3,2,5,6,7,6,5,4,4,5,6,5],![6,1,5,4,7,6,5,4,3,2,2,3,4,5,0,1,2,3,6,7,8,9,8,7,6,5,2,3,4,5,6,5,7,6,5,4],![5,2,6,3,6,7,6,5,4,3,3,4,5,4,1,0,1,2,7,8,9,8,7,6,5,4,1,2,3,4,5,6,6,7,6,5],![4,3,5,2,5,6,7,6,5,4,4,5,6,3,2,1,0,1,6,7,8,7,6,5,4,3,2,3,4,5,6,7,5,6,7,6],![3,4,4,1,4,5,6,7,6,5,5,6,5,2,3,2,1,0,5,6,7,6,5,4,3,2,3,4,5,6,7,6,4,5,6,7],![2,5,1,4,3,4,5,6,7,6,4,3,2,3,6,7,6,5,0,1,2,3,4,5,6,5,8,7,6,5,4,3,7,6,5,4],![3,6,2,5,4,5,6,7,8,7,5,4,3,4,7,8,7,6,1,0,1,2,3,4,5,6,9,8,7,6,5,4,6,7,6,5],![4,7,3,6,5,6,7,8,9,8,6,5,4,5,8,9,8,7,2,1,0,1,2,3,4,5,10,9,8,7,6,5,5,6,7,6],![5,8,4,5,6,7,8,9,10,9,7,6,5,6,9,8,7,6,3,2,1,0,1,2,3,4,9,10,9,8,7,6,4,5,6,7],![6,9,5,4,7,8,9,10,11,10,8,7,6,5,8,7,6,5,4,3,2,1,0,1,2,3,8,9,10,9,8,7,3,4,5,6],![5,8,6,3,6,7,8,9,10,9,7,6,7,4,7,6,5,4,5,4,3,2,1,0,1,2,7,8,9,10,9,8,2,3,4,5],![4,7,5,2,5,6,7,8,9,8,6,5,6,3,6,5,4,3,6,5,4,3,2,1,0,1,6,7,8,9,8,7,1,2,3,4],![3,6,4,1,4,5,6,7,8,7,7,6,5,2,5,4,3,2,5,6,5,4,3,2,1,0,5,6,7,8,7,6,2,3,4,5],![6,3,7,4,7,8,7,6,5,4,4,5,6,5,2,1,2,3,8,9,10,9,8,7,6,5,0,1,2,3,4,5,7,8,7,6],![7,4,6,5,8,9,8,7,6,5,5,6,5,6,3,2,3,4,7,8,9,10,9,8,7,6,1,0,1,2,3,4,8,9,8,7],![6,5,5,6,7,8,9,8,7,6,6,5,4,7,4,3,4,5,6,7,8,9,10,9,8,7,2,1,0,1,2,3,9,8,7,6],![5,6,4,7,6,7,8,9,8,7,5,4,3,6,5,4,5,6,5,6,7,8,9,10,9,8,3,2,1,0,1,2,8,7,6,5],![4,5,3,6,5,6,7,8,7,6,4,3,2,5,6,5,6,7,4,5,6,7,8,9,8,7,4,3,2,1,0,1,7,6,5,4],![3,4,2,5,4,5,6,7,6,5,3,2,1,4,5,6,7,6,3,4,5,6,7,8,7,6,5,4,3,2,1,0,6,5,4,3],![5,6,6,3,6,7,8,9,8,7,5,4,5,4,7,6,5,4,7,6,5,4,3,2,1,2,7,8,9,8,7,6,0,1,2,3],![6,5,5,4,7,8,9,8,7,6,4,3,4,5,6,7,6,5,6,7,6,5,4,3,2,3,8,9,8,7,6,5,1,0,1,2],![5,4,4,5,6,7,8,7,6,5,3,2,3,6,5,6,7,6,5,6,7,6,5,4,3,4,7,8,7,6,5,4,2,1,0,1],![4,3,3,6,5,6,7,6,5,4,2,1,2,5,4,5,6,7,4,5,6,7,6,5,4,5,6,7,6,5,4,3,3,2,1,0]]
def lengths (u v : Fin 36) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def neighbors_valid_box : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := neighbors_valid_box.down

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



def S : Finset (Fin 36) := {14, 15, 16, 26}
def rootM (other : Fin 36) : Fin 12 → Option (Fin 36) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 36) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 36)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 36) : List (PartialState (Fin 36)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 36 := 16
def portQ : Fin 36 := 26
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

def expected16 : List (PartialState (Fin 36)) := [(Finset.univ,![some 15,some 14,none,none,none,none,none,none,none,none,some 17,some 16]),(Finset.univ,![some 15,some 14,none,none,some 21,some 20,none,none,none,none,some 17,some 16]),(Finset.univ,![some 15,some 14,some 1,some 10,none,none,none,none,none,none,some 17,some 16]),(Finset.univ,![some 15,some 14,none,none,none,none,none,none,some 13,some 3,some 17,some 16])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream16_exact_box : PLift (stream 16=expected16) := ⟨by decide +kernel⟩
theorem stream16_exact : stream 16=expected16 := stream16_exact_box.down
def input16 : List Char := OddContact.leafChars 120 0x36baa9a2798e04a2cc7de75c6da3d04436585d65544d208080c10518720904e3d046db2baa9a0a2e38a18185d65544d208080c3436585d656798e04a2cc08040c3436588218a32ca04e9a7a29aabb2d4503da6dc75e7cc08080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves16_checked : PLift (foldStates (fun state => checkLeaf (StageH2.Targets.successors17)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected16 input16=some []) := ⟨by decide +kernel⟩
theorem enumeration16_checked : checkEnumeration (StageH2.Targets.successors17)
    edges [] allow prune S (rootM 16) faces input16=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 16) faces=expected16 from stream16_exact]
  exact leaves16_checked.down

def expected26 : List (PartialState (Fin 36)) := [(Finset.univ,![some 15,some 14,none,none,none,none,none,none,none,none,some 27,some 26]),(Finset.univ,![some 15,some 14,none,none,some 21,some 20,none,none,none,none,some 27,some 26]),(Finset.univ,![some 15,some 14,none,none,none,none,some 21,some 20,none,none,some 27,some 26]),(Finset.univ,![some 15,some 14,none,none,none,none,some 23,some 22,none,none,some 27,some 26]),(Finset.univ,![some 15,some 14,none,none,none,none,some 32,some 33,none,none,some 27,some 26]),(Finset.univ,![some 15,some 14,none,none,none,none,some 4,some 5,none,none,some 27,some 26]),(Finset.univ,![some 15,some 14,none,none,none,none,none,none,some 29,some 28,some 27,some 26]),(Finset.univ,![some 15,some 14,some 1,some 10,none,none,none,none,none,none,some 27,some 26])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream26_exact_box : PLift (stream 26=expected26) := ⟨by decide +kernel⟩
theorem stream26_exact : stream 26=expected26 := stream26_exact_box.down
def input26 : List Char := OddContact.leafChars 208 0x10518720904e3da6edb2baa9a0a2e38a18185d65544d208080c10518720904e9a7a29aab75c6da3d04436588218a32cc08080c129a2798e3da6dc75e7cc08040c343658829a2798e04a2cc08040c3436585e9a2798e04a2cc08040c10518720904e9a7a29554b2d6da3d04436588218a32cc08080c3436585d656798e04a2cc08040c10518720904e9a7a29aabb2d6da3d04436588218a32cc08080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves26_checked : PLift (foldStates (fun state => checkLeaf (StageH2.Targets.successors17)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected26 input26=some []) := ⟨by decide +kernel⟩
theorem enumeration26_checked : checkEnumeration (StageH2.Targets.successors17)
    edges [] allow prune S (rootM 26) faces input26=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 26) faces=expected26 from stream26_exact]
  exact leaves26_checked.down

#print axioms oracle_valid
#print axioms enumeration16_checked
#print axioms enumeration26_checked
end StageH2.Row17
