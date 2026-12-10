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

namespace StageH4.Row24
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,35),(11,29),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
abbrev H := OddContact.natEdgeGraph 36 edges
def center : Fin 36 := 15
def anchor : Fin 36 := 14
def neighbors : Fin 36 → Finset (Fin 36) := ![{4,10,13},{9,12,14},{11,12,18},{13,17,23},{0,5},{4,6},{5,7},{6,8},{7,9},{1,8},{0,11,35},{2,10,29},{1,2},{0,3},{1,15},{14,16,24},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23,30},{3,22},{15,25},{24,26},{25,27},{26,28},{27,29},{11,28},{22,31},{30,32},{31,33},{32,34},{33,35},{10,34}]

def face0Labels : Fin 12 → Fin 36 := ![0,10,11,2,12,1,14,15,16,17,3,13]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 36 := ![1,12,2,11,29,28,27,26,25,24,15,14]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 36 := ![0,4,5,6,7,8,9,1,12,2,11,10]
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
def links : List (PhaseConstraint 5) := [(0,2,1,3),(2,0,3,0),(0,0,4,0)]
def stored : Fin 5 → Fin 2 := ![0,0,1,0,0]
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
  apply OddContact.RowPhaseCertificatesFast.R_incidence2_8.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 36) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 1 else (if A=face3Labels then 0 else (if A=face4Labels then 0 else (0)))))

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
  have hy : (12 : Fin 36)∈Set.range face0 := by decide
  have hn : (12 : Fin 36)∉Set.range face3 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face2≠Set.range face3 := by
  intro h
  have hy : (4 : Fin 36)∈Set.range face2 := by decide
  have hn : (4 : Fin 36)∉Set.range face3 := by decide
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

def codes : Fin 36 → ℕ := ![16716236777384341654081190696656174433727534554295774719293825664,20059484127344226223286170380206059181131988329673406439723941964,18387860460793009320640677415046302324867666694051186064950567691,21731171571762367341652767110711023555210188269880157486638224461,91501706696720384,6686494709114742012566223979915583004412977397727704450363048324,8358118386393427518606876850703459766382083239341576574234546629,10029742063672113204436137514745863854938012520560908063582224902,11701365740999449174081164776207117468417078797681256061034336839,1671623677278685503141555994978895751093572943011975696706965569,58506828650532840854307380634344714099897562680324591033652392640,16716236760989071898743874780925175912277449202201528075519795338,3343247354557370913489362769728136418182636601709245893638889538,298836630473198034633775409766241824661495344501927706624,1671625071849710834304672938103471330490057478300446586677497921,23402744235333288962100639203779448273422253843448263767572407184,28417602513689002901316179276086030230300699648693534745237451729,5014871031836133713824019216005503474728092536157200412073276419,3343249047964943663096318137333622520883768912573247348953063554,30089238944444230142475795127927697797239347479760145043579544722,31761666090745045140755122102602767104872055832143448804873811155,33484711785440018335613117673945741344102330986077945851375338774,38630178416893195050339986762391407468503125951999695643322701143,5022625145111252029547819328144367245100329828334084707912003779,25074355159423535807552402372049955866120593895405090946770858959,43462202855817931994280819468019275738023543795368689179765605912,45133839087300088178012803111390269039206788149017677557171336795,46805462960738196974637731489585662523540149324512453660445886108,48477086641081493569086066953845714922881838220250738892096264029,18387860450503016320150462885540287813188036252691245445275235019,51820333993887827122112934291936228824300407876134495747403507094,53491957571773230217793617685336881741018711349889162787002378142,55163574873870465901525227575955009322286693973105217290983315553,56834790539536351273271629630033965374326399144357218070523160738,58480301473595828184480230231450927156417343279082294999906138339,58480709584212705323876105827703292888964098138837072620716335754]
def oracle : Fin 36 → Fin 36 → Option (List (Fin 36)) := packedTraceOracle (by decide) codes
def distance : Fin 36 → Fin 36 → ℕ := ![![0,5,3,2,1,2,3,4,5,6,1,2,4,1,6,5,4,3,4,5,6,5,4,3,6,7,6,5,4,3,5,6,5,4,3,2],![5,0,2,5,6,5,4,3,2,1,4,3,1,6,1,2,3,4,3,4,5,6,7,6,3,4,5,6,5,4,8,9,8,7,6,5],![3,2,0,5,4,5,6,5,4,3,2,1,1,4,3,4,5,6,1,2,3,4,5,6,5,6,5,4,3,2,6,7,6,5,4,3],![2,5,5,0,3,4,5,6,7,6,3,4,6,1,4,3,2,1,6,5,4,3,2,1,4,5,6,7,6,5,3,4,5,6,5,4],![1,6,4,3,0,1,2,3,4,5,2,3,5,2,7,6,5,4,5,6,7,6,5,4,7,8,7,6,5,4,6,7,6,5,4,3],![2,5,5,4,1,0,1,2,3,4,3,4,6,3,6,7,6,5,6,7,8,7,6,5,8,9,8,7,6,5,7,8,7,6,5,4],![3,4,6,5,2,1,0,1,2,3,4,5,5,4,5,6,7,6,7,8,9,8,7,6,7,8,9,8,7,6,8,9,8,7,6,5],![4,3,5,6,3,2,1,0,1,2,5,6,4,5,4,5,6,7,6,7,8,9,8,7,6,7,8,9,8,7,9,10,9,8,7,6],![5,2,4,7,4,3,2,1,0,1,6,5,3,6,3,4,5,6,5,6,7,8,9,8,5,6,7,8,7,6,10,11,10,9,8,7],![6,1,3,6,5,4,3,2,1,0,5,4,2,7,2,3,4,5,4,5,6,7,8,7,4,5,6,7,6,5,9,10,9,8,7,6],![1,4,2,3,2,3,4,5,6,5,0,1,3,2,5,6,5,4,3,4,5,6,5,4,7,6,5,4,3,2,6,5,4,3,2,1],![2,3,1,4,3,4,5,6,5,4,1,0,2,3,4,5,6,5,2,3,4,5,6,5,6,5,4,3,2,1,7,6,5,4,3,2],![4,1,1,6,5,6,5,4,3,2,3,2,0,5,2,3,4,5,2,3,4,5,6,7,4,5,6,5,4,3,7,8,7,6,5,4],![1,6,4,1,2,3,4,5,6,7,2,3,5,0,5,4,3,2,5,6,5,4,3,2,5,6,7,6,5,4,4,5,6,5,4,3],![6,1,3,4,7,6,5,4,3,2,5,4,2,5,0,1,2,3,4,5,6,7,6,5,2,3,4,5,6,5,7,8,9,8,7,6],![5,2,4,3,6,7,6,5,4,3,6,5,3,4,1,0,1,2,5,6,7,6,5,4,1,2,3,4,5,6,6,7,8,9,8,7],![4,3,5,2,5,6,7,6,5,4,5,6,4,3,2,1,0,1,6,7,6,5,4,3,2,3,4,5,6,7,5,6,7,8,7,6],![3,4,6,1,4,5,6,7,6,5,4,5,5,2,3,2,1,0,7,6,5,4,3,2,3,4,5,6,7,6,4,5,6,7,6,5],![4,3,1,6,5,6,7,6,5,4,3,2,2,5,4,5,6,7,0,1,2,3,4,5,6,7,6,5,4,3,5,6,7,6,5,4],![5,4,2,5,6,7,8,7,6,5,4,3,3,6,5,6,7,6,1,0,1,2,3,4,7,8,7,6,5,4,4,5,6,7,6,5],![6,5,3,4,7,8,9,8,7,6,5,4,4,5,6,7,6,5,2,1,0,1,2,3,8,9,8,7,6,5,3,4,5,6,7,6],![5,6,4,3,6,7,8,9,8,7,6,5,5,4,7,6,5,4,3,2,1,0,1,2,7,8,9,8,7,6,2,3,4,5,6,7],![4,7,5,2,5,6,7,8,9,8,5,6,6,3,6,5,4,3,4,3,2,1,0,1,6,7,8,9,8,7,1,2,3,4,5,6],![3,6,6,1,4,5,6,7,8,7,4,5,7,2,5,4,3,2,5,4,3,2,1,0,5,6,7,8,7,6,2,3,4,5,6,5],![6,3,5,4,7,8,7,6,5,4,7,6,4,5,2,1,2,3,6,7,8,7,6,5,0,1,2,3,4,5,7,8,9,10,9,8],![7,4,6,5,8,9,8,7,6,5,6,5,5,6,3,2,3,4,7,8,9,8,7,6,1,0,1,2,3,4,8,9,10,9,8,7],![6,5,5,6,7,8,9,8,7,6,5,4,6,7,4,3,4,5,6,7,8,9,8,7,2,1,0,1,2,3,9,10,9,8,7,6],![5,6,4,7,6,7,8,9,8,7,4,3,5,6,5,4,5,6,5,6,7,8,9,8,3,2,1,0,1,2,10,9,8,7,6,5],![4,5,3,6,5,6,7,8,7,6,3,2,4,5,6,5,6,7,4,5,6,7,8,7,4,3,2,1,0,1,9,8,7,6,5,4],![3,4,2,5,4,5,6,7,6,5,2,1,3,4,5,6,7,6,3,4,5,6,7,6,5,4,3,2,1,0,8,7,6,5,4,3],![5,8,6,3,6,7,8,9,10,9,6,7,7,4,7,6,5,4,5,4,3,2,1,2,7,8,9,10,9,8,0,1,2,3,4,5],![6,9,7,4,7,8,9,10,11,10,5,6,8,5,8,7,6,5,6,5,4,3,2,3,8,9,10,9,8,7,1,0,1,2,3,4],![5,8,6,5,6,7,8,9,10,9,4,5,7,6,9,8,7,6,7,6,5,4,3,4,9,10,9,8,7,6,2,1,0,1,2,3],![4,7,5,6,5,6,7,8,9,8,3,4,6,5,8,9,8,7,6,7,6,5,4,5,10,9,8,7,6,5,3,2,1,0,1,2],![3,6,4,5,4,5,6,7,8,7,2,3,5,4,7,8,7,6,5,6,7,6,5,6,9,8,7,6,5,4,4,3,2,1,0,1],![2,5,3,4,3,4,5,6,7,6,1,2,4,3,6,7,6,5,4,5,6,7,6,5,8,7,6,5,4,3,5,4,3,2,1,0]]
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



def S : Finset (Fin 36) := {14, 15, 16, 24}
def rootM (other : Fin 36) : Fin 12 → Option (Fin 36) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 36) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 36)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 36) : List (PartialState (Fin 36)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 36 := 16
def portQ : Fin 36 := 24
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

def expected16 : List (PartialState (Fin 36)) := [(Finset.univ,![some 15,some 14,none,none,none,none,none,none,none,none,some 17,some 16]),(Finset.univ,![some 15,some 14,none,none,some 32,some 33,none,none,none,none,some 17,some 16]),(Finset.univ,![some 15,some 14,some 1,some 12,none,none,none,none,none,none,some 17,some 16]),(Finset.univ,![some 15,some 14,none,none,none,none,none,none,some 13,some 3,some 17,some 16])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream16_exact_box : PLift (stream 16=expected16) := ⟨by decide +kernel⟩
theorem stream16_exact : stream 16=expected16 := stream16_exact_box.down
def input16 : List Char := OddContact.leafChars 136 0x36baa9a2798e3d04435d679f8218a328b08c04920718510080c3435d679f8218a328b08ca29aabb2d4503ce04920718510080c3435d679f82798e3d046db2baa18a328b08c04920718510080c3435d65544d208c04e9a7a29aabb2d4503d865a6dc74b28080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves16_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors24
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected16 input16=some []) := ⟨by decide +kernel⟩
theorem enumeration16_checked : checkEnumeration StageH4.successors24
    edges [] allow prune S (rootM 16) faces input16=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 16) faces=expected16 from stream16_exact]
  exact leaves16_checked.down

def expected24 : List (PartialState (Fin 36)) := [(Finset.univ,![some 15,some 14,none,none,none,none,none,none,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,some 32,some 33,none,none,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 32,some 33,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 30,some 31,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 21,some 20,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 4,some 5,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,none,none,some 27,some 26,some 25,some 24]),(Finset.univ,![some 15,some 14,some 1,some 12,none,none,none,none,none,none,some 25,some 24])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream24_exact_box : PLift (stream 24=expected24) := ⟨by decide +kernel⟩
theorem stream24_exact : stream 24=expected24 := stream24_exact_box.down
def input24 : List Char := OddContact.leafChars 272 0x3435d679f8218a328b75c6da66db2baa9a0c04920718510080c28b75c6ebaa9a2798e3d04435d65544d208c04920718510080c3434503ce04c0924d455679f8218a328b75c6da66db0510080c2a38a181f796569a2798e3d865a6dc74b08c04920718510080c3435d67a9a2798e3d866db1f8218a328b08c04920718510080c3435d679f829a2798e3d866db218a328b08c04920718510080c3435d679f82798e3d866db2baa18a328b08c04920718510080c28b0924d45565c34503d866db2baa9a2798e04920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves24_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors24
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected24 input24=some []) := ⟨by decide +kernel⟩
theorem enumeration24_checked : checkEnumeration StageH4.successors24
    edges [] allow prune S (rootM 24) faces input24=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 24) faces=expected24 from stream24_exact]
  exact leaves24_checked.down

#print axioms oracle_valid
#print axioms enumeration16_checked
#print axioms enumeration24_checked
end StageH4.Row24
