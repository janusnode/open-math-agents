import PackedLeafInput
import Seed2PhaseCertificates
import PackedTraceSoundness
import Seed2Targets
import FiniteGraphHelpers
import OddAllPrunes
import OddRowRoots
import OddSupportChoice
import OddPhaseConstraints
import OddPhaseLabels

namespace StageH4.Row23
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
abbrev H := OddContact.natEdgeGraph 36 edges
def center : Fin 36 := 8
def anchor : Fin 36 := 9
def neighbors : Fin 36 → Finset (Fin 36) := ![{4,10,13},{9,12,14},{11,12,18},{13,17,23},{0,5},{4,6},{5,7},{6,8},{7,9,29},{1,8},{0,11,35},{2,10,24},{1,2},{0,3},{1,15},{14,16},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23,30},{3,22},{11,25},{24,26},{25,27},{26,28},{27,29},{8,28},{22,31},{30,32},{31,33},{32,34},{33,35},{10,34}]

def face0Labels : Fin 12 → Fin 36 := ![0,4,5,6,7,8,9,1,12,2,11,10]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 36 := ![1,9,8,29,28,27,26,25,24,11,2,12]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 36 := ![0,10,11,2,12,1,14,15,16,17,3,13]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 36 := ![0,10,11,2,18,19,20,21,22,23,3,13]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def face4Labels : Fin 12 → Fin 36 := ![0,10,35,34,33,32,31,30,22,23,3,13]
def face4 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face4Labels (by decide) (by decide)

def indexed : Fin 5 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3,face4]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3,face4]
def faces : List (Fin 12 → Fin 36) := faceFunctions copies
def links : List (PhaseConstraint 5) := [(0,5,1,2),(2,3,3,3),(0,0,4,0)]
def stored : Fin 5 → Fin 2 := ![1,1,0,0,0]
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
  apply OddContact.RowPhaseCertificatesFast.R_incidence2_7.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 36) : Fin 2 := if A=face0Labels then 1 else (if A=face1Labels then 1 else (if A=face2Labels then 0 else (if A=face3Labels then 0 else (if A=face4Labels then 0 else (0)))))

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
  have hy : (4 : Fin 36)∈Set.range face0 := by decide
  have hn : (4 : Fin 36)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face3 := by
  intro h
  have hy : (4 : Fin 36)∈Set.range face0 := by decide
  have hn : (4 : Fin 36)∉Set.range face3 := by decide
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

def codes : Fin 36 → ℕ := ![16716236777238425330543171113707126670604533702795381329685160576,20059484127271250063912605193978169843013645286653215777731690572,18387860460816954563444406183259620874025354556772580502228706059,21731171571762366970479164026367331987489693339920828581100180557,121596936225931122794546578081994747326875294272323584,6686494709163392479069695076256747265124437026886011132853633412,8358118386442078164898955737598507794154503582590973717939245509,10029742063720763670895007120689966869366400713173918023060849158,11701365741485955694537876257366605451303435373608000183510798919,1671623677448962775310671164442997377695795958439870184894500929,58506828650269443183466364183998210059162996190389252223592870592,16716236760340649926947664009942295835086727078349164424781635722,3343247354533045773031027992643477179757030519619924778778107970,298836630468849389320061938253642359598328914008261525504,1671625071849627691105371612337131437117693111593694685071937601,23402744235329488129909571145332889773555954182698836079115559824,28417602513689002901316179276086030230300699648693534745237451729,5014871032152208543612088904202580391038369109884330688278967299,3343249047964943663096318137333622520883768912573247348953063554,30089238944444230142475795127927697797239347479760145043579544722,31761666090745045140755122102602767104872055832143448804873811155,33484711785440018332714020798136760335702687610633658855597884694,38630178416893194864753185220219561684642878487020031190553679191,5022625145111252029547819328144367245100329828334084707912003779,18387860450406095099166723669160392950889716312217597582095725259,40118968254737102726015767334903486943476100316924364833077429784,41790591932015788136386223303994990425781085245609068811455403609,43462215609294467702177377642180781135375916011902264240652265242,45133839286572773214893227602400954069617793991751190319939303259,13372989418739935788861203858373115626764878065300625421768884744,51820333993887827122112934291936228824300407876134495747403507094,53491957571725339917728360200685029180280511652880741642203162526,55163574873870465904424324451763990330686337348549504286760769633,56834790539536351273316231120431026620609470580902514793535121570,58480301473595828184480230231450927156417343279082294999906138339,58480709584212705323876105827703292888964098138837072620716335754]
def oracle : Fin 36 → Fin 36 → Option (List (Fin 36)) := packedTraceOracle (by decide) codes
def distance : Fin 36 → Fin 36 → ℕ := ![![0,5,3,2,1,2,3,4,5,6,1,2,4,1,6,5,4,3,4,5,6,5,4,3,3,4,5,6,7,6,5,6,5,4,3,2],![5,0,2,5,6,5,4,3,2,1,4,3,1,6,1,2,3,4,3,4,5,6,7,6,4,5,6,5,4,3,8,9,8,7,6,5],![3,2,0,5,4,5,6,5,4,3,2,1,1,4,3,4,5,6,1,2,3,4,5,6,2,3,4,5,6,5,6,7,6,5,4,3],![2,5,5,0,3,4,5,6,7,6,3,4,6,1,4,3,2,1,6,5,4,3,2,1,5,6,7,8,9,8,3,4,5,6,5,4],![1,6,4,3,0,1,2,3,4,5,2,3,5,2,7,6,5,4,5,6,7,6,5,4,4,5,6,7,6,5,6,7,6,5,4,3],![2,5,5,4,1,0,1,2,3,4,3,4,6,3,6,7,6,5,6,7,8,7,6,5,5,6,7,6,5,4,7,8,7,6,5,4],![3,4,6,5,2,1,0,1,2,3,4,5,5,4,5,6,7,6,7,8,9,8,7,6,6,7,6,5,4,3,8,9,8,7,6,5],![4,3,5,6,3,2,1,0,1,2,5,6,4,5,4,5,6,7,6,7,8,9,8,7,7,6,5,4,3,2,9,10,9,8,7,6],![5,2,4,7,4,3,2,1,0,1,6,5,3,6,3,4,5,6,5,6,7,8,9,8,6,5,4,3,2,1,10,11,10,9,8,7],![6,1,3,6,5,4,3,2,1,0,5,4,2,7,2,3,4,5,4,5,6,7,8,7,5,6,5,4,3,2,9,10,9,8,7,6],![1,4,2,3,2,3,4,5,6,5,0,1,3,2,5,6,5,4,3,4,5,6,5,4,2,3,4,5,6,7,6,5,4,3,2,1],![2,3,1,4,3,4,5,6,5,4,1,0,2,3,4,5,6,5,2,3,4,5,6,5,1,2,3,4,5,6,7,6,5,4,3,2],![4,1,1,6,5,6,5,4,3,2,3,2,0,5,2,3,4,5,2,3,4,5,6,7,3,4,5,6,5,4,7,8,7,6,5,4],![1,6,4,1,2,3,4,5,6,7,2,3,5,0,5,4,3,2,5,6,5,4,3,2,4,5,6,7,8,7,4,5,6,5,4,3],![6,1,3,4,7,6,5,4,3,2,5,4,2,5,0,1,2,3,4,5,6,7,6,5,5,6,7,6,5,4,7,8,9,8,7,6],![5,2,4,3,6,7,6,5,4,3,6,5,3,4,1,0,1,2,5,6,7,6,5,4,6,7,8,7,6,5,6,7,8,9,8,7],![4,3,5,2,5,6,7,6,5,4,5,6,4,3,2,1,0,1,6,7,6,5,4,3,7,8,9,8,7,6,5,6,7,8,7,6],![3,4,6,1,4,5,6,7,6,5,4,5,5,2,3,2,1,0,7,6,5,4,3,2,6,7,8,9,8,7,4,5,6,7,6,5],![4,3,1,6,5,6,7,6,5,4,3,2,2,5,4,5,6,7,0,1,2,3,4,5,3,4,5,6,7,6,5,6,7,6,5,4],![5,4,2,5,6,7,8,7,6,5,4,3,3,6,5,6,7,6,1,0,1,2,3,4,4,5,6,7,8,7,4,5,6,7,6,5],![6,5,3,4,7,8,9,8,7,6,5,4,4,5,6,7,6,5,2,1,0,1,2,3,5,6,7,8,9,8,3,4,5,6,7,6],![5,6,4,3,6,7,8,9,8,7,6,5,5,4,7,6,5,4,3,2,1,0,1,2,6,7,8,9,10,9,2,3,4,5,6,7],![4,7,5,2,5,6,7,8,9,8,5,6,6,3,6,5,4,3,4,3,2,1,0,1,7,8,9,10,11,10,1,2,3,4,5,6],![3,6,6,1,4,5,6,7,8,7,4,5,7,2,5,4,3,2,5,4,3,2,1,0,6,7,8,9,10,9,2,3,4,5,6,5],![3,4,2,5,4,5,6,7,6,5,2,1,3,4,5,6,7,6,3,4,5,6,7,6,0,1,2,3,4,5,8,7,6,5,4,3],![4,5,3,6,5,6,7,6,5,6,3,2,4,5,6,7,8,7,4,5,6,7,8,7,1,0,1,2,3,4,9,8,7,6,5,4],![5,6,4,7,6,7,6,5,4,5,4,3,5,6,7,8,9,8,5,6,7,8,9,8,2,1,0,1,2,3,10,9,8,7,6,5],![6,5,5,8,7,6,5,4,3,4,5,4,6,7,6,7,8,9,6,7,8,9,10,9,3,2,1,0,1,2,11,10,9,8,7,6],![7,4,6,9,6,5,4,3,2,3,6,5,5,8,5,6,7,8,7,8,9,10,11,10,4,3,2,1,0,1,12,11,10,9,8,7],![6,3,5,8,5,4,3,2,1,2,7,6,4,7,4,5,6,7,6,7,8,9,10,9,5,4,3,2,1,0,11,12,11,10,9,8],![5,8,6,3,6,7,8,9,10,9,6,7,7,4,7,6,5,4,5,4,3,2,1,2,8,9,10,11,12,11,0,1,2,3,4,5],![6,9,7,4,7,8,9,10,11,10,5,6,8,5,8,7,6,5,6,5,4,3,2,3,7,8,9,10,11,12,1,0,1,2,3,4],![5,8,6,5,6,7,8,9,10,9,4,5,7,6,9,8,7,6,7,6,5,4,3,4,6,7,8,9,10,11,2,1,0,1,2,3],![4,7,5,6,5,6,7,8,9,8,3,4,6,5,8,9,8,7,6,7,6,5,4,5,5,6,7,8,9,10,3,2,1,0,1,2],![3,6,4,5,4,5,6,7,8,7,2,3,5,4,7,8,7,6,5,6,7,6,5,6,4,5,6,7,8,9,4,3,2,1,0,1],![2,5,3,4,3,4,5,6,7,6,1,2,4,3,6,7,6,5,4,5,6,7,6,5,3,4,5,6,7,8,5,4,3,2,1,0]]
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

def expected7 : List (PartialState (Fin 36)) := [(Finset.univ,![some 8,some 9,none,none,none,none,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,some 32,some 33,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,some 30,some 31,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,none,none,some 30,some 31,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,none,none,some 21,some 20,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,some 1,some 12,none,none,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,none,none,none,none,some 4,some 5,some 6,some 7])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream7_exact_box : PLift (stream 7=expected7) := ⟨by decide +kernel⟩
theorem stream7_exact : stream 7=expected7 := stream7_exact_box.down
def input7 : List Char := OddContact.leafChars 174 0x3434503ce0499a7a29aab10040c3435d679f8218a328b61969b71d20904ca29aabb2d18510080c2a38a181f7965c34503ce04c0924d4569a2798920718510080c3435d67a9a2798920718510040c2a38a181f7a798920718510040c3435d679f82798920718510040c3435d679f8218a328b61969b71d2099a7a29aabb2d18510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves7_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors23
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected7 input7=some []) := ⟨by decide +kernel⟩
theorem enumeration7_checked : checkEnumeration StageH4.successors23
    edges [] allow prune S (rootM 7) faces input7=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 7) faces=expected7 from stream7_exact]
  exact leaves7_checked.down

def expected29 : List (PartialState (Fin 36)) := [(Finset.univ,![some 8,some 9,none,none,none,none,none,none,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,some 32,some 33,none,none,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,some 30,some 31,none,none,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,some 30,some 31,some 32,some 33,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 32,some 33,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 30,some 31,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,none,none,some 30,some 31,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 21,some 20,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 23,some 22,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 23,some 22,some 30,some 31,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 13,some 3,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,none,none,some 26,some 27,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,some 30,some 31,none,none,some 26,some 27,some 28,some 29]),(Finset.univ,![some 8,some 9,some 1,some 12,none,none,none,none,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,some 1,some 12,none,none,none,none,some 30,some 31,some 28,some 29])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream29_exact_box : PLift (stream 29=expected29) := ⟨by decide +kernel⟩
theorem stream29_exact : stream 29=expected29 := stream29_exact_box.down
def input29 : List Char := OddContact.leafChars 454 0x2a38a181f71b69960b0924d45567abaa9a0c04920718510080c3435d679f8218a328b61969b72db2baa9a0c04920718510080c2a38a181faab69960b0924d45565c34503ce04920718510080c3435d679f8218a328b08c0499a7a29aab69b71d20718510080cb1744d0cd2a38a181f71b69960b0924d45565c34503ce04920718510080cb1e5d558d3435d679f8218a328b61969b72db144d208c04920718510080c2a38a181f71b69960b0924d45565c34503ce04920718510080c2a38a181fb2d71b69960b0924d45567a9a2798920718510080c2a38a1b2d71b69960b0924d45565c34503ce04920718510080c2a38a1b2d71b69960b0924d45565c34503ce04920718510080c2a38a181faabb2d71b69960b0924d45567a798920718510080c2a38a1aabb2d71b69960b0924d455679f82798920718510080c3435d679f8218a328b61969b72db2baa9a2798920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves29_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors23
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected29 input29=some []) := ⟨by decide +kernel⟩
theorem enumeration29_checked : checkEnumeration StageH4.successors23
    edges [] allow prune S (rootM 29) faces input29=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 29) faces=expected29 from stream29_exact]
  exact leaves29_checked.down

#print axioms oracle_valid
#print axioms enumeration7_checked
#print axioms enumeration29_checked
end StageH4.Row23
