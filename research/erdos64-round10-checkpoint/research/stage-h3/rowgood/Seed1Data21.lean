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

namespace R10Seed1.Data21
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(4,30),(5,6),(6,7),(7,8),(7,37),(8,9),(10,11),(10,29),(11,12),(13,14),(14,15),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]
abbrev H := OddContact.natEdgeGraph 38 edges
def center : Fin 38 := 4
def anchor : Fin 38 := 5
def neighbors : Fin 38 → Finset (Fin 38) := ![{2,4,13},{9,10,16},{0,12,18},{15,17,23},{0,5,30},{4,6},{5,7},{6,8,37},{7,9},{1,8},{1,11,29},{10,12},{2,11},{0,14},{13,15},{3,14,24},{1,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22},{15,25},{24,26},{25,27},{26,28},{27,29},{10,28},{4,31},{30,32},{31,33},{32,34},{33,35},{34,36},{35,37},{7,36}]

def face0Labels : Fin 12 → Fin 38 := ![0,2,12,11,10,1,9,8,7,6,5,4]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 38 := ![4,5,6,7,37,36,35,34,33,32,31,30]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 38 := ![0,2,12,11,10,1,16,17,3,15,14,13]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 38 := ![0,2,18,19,20,21,22,23,3,15,14,13]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def face4Labels : Fin 12 → Fin 38 := ![1,10,29,28,27,26,25,24,15,3,17,16]
def face4 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face4Labels (by decide) (by decide)

def indexed : Fin 5 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3,face4]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3,face4]
def faces : List (Fin 12 → Fin 38) := faceFunctions copies
def links : List (PhaseConstraint 5) := [(0,8,1,3),(2,1,3,1),(0,4,4,1)]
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
  apply OddContact.RowPhaseCertificatesFast.R_incidence2_5.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 38) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 0 else (if A=face3Labels then 0 else (if A=face4Labels then 0 else (0)))))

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
  have hy : (9 : Fin 38)∈Set.range face0 := by decide
  have hn : (9 : Fin 38)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face3 := by
  intro h
  have hy : (12 : Fin 38)∈Set.range face0 := by decide
  have hn : (12 : Fin 38)∉Set.range face3 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face2≠Set.range face3 := by
  intro h
  have hy : (12 : Fin 38)∈Set.range face2 := by decide
  have hn : (12 : Fin 38)∉Set.range face3 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 38 := 0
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

def codes : Fin 38 → ℕ := ![27387882328533934633839893682558076148206876077905668520901076066432,61622735239201486713136501617544936341377652302687749457948310544458,291902799020926134945101521416173533692125449990185728,116398447658029561886316508759613107051815354441318117827812373886031,34235505888665686331082366738498152972107644649593394292360776515584,41081771254561059966284906958976498888541883294745449260411838808452,47928793258712020725308041128293351976626355040677107761817117282757,253337911341260507625819006106810585062652588442112724198847267496454,47928794074934519396726784468630876374714105377022499085322796954183,54775764657067796289660188411373082822164514824141542091508651659329,6846970645901316385426088147811503296397411009948497450045744132171,68469706637557408229259198404747621922182975985521858916202083566220,13693941164267210569656987001799282169969798953434163823481738240706,83143204255837028780872634168024040916900302553088,89010617567735446431448012542205394655245174906950360333612939531213,20541199056719760139835393370867320094518707709023401710461762986190,6846970582133495820891011794121011606916998673017852041395806933057,109551524008690007922903688207409904710411693094049932337323686245379,13693941164266991641735632728528516358976154523085250980396499738754,123245470478402924775620641105764169550959627940047073337775485953170,130092441060536420596674041262738548396200476111414292599358556026067,136939411642669916429233867716732928918583248701010631648007369082260,157480271150830537571689824976328286173694834719876113799022196381141,20540911746400487462603447140371382429430988204757294050319180509379,102704558732002680566277629393950721466788838609430788563899973956559,164327293971203948351478138953860777904419824925323417145411046049304,184868153479364520855066834746510718411096638994535179241054659778265,191715175483515432957686115043074479407147156766602649099119377368858,198562146881871378419144567542715146267327323955095908771320650651485,68469705821335420009789772037595598904366192327213816687406241849994,27433016167818318512711981306658146246872125123680726639261919494404,205623085294595353014087280185113679603963533473442716228920649836446,225950029203928987282286503433286328304316094254837605811627682035679,232796999378050870303020067139393572792455508307191625287634604132512,239643943847441195565762406409039470419444408356828833769492811487457,246489243214008662036926344536350678667144524647750150543509806000418,253229255999916279465056983991966658688674851072402388159683355892069,253230927620704049970920514850676643775424728348752626314342926414279]
def oracle : Fin 38 → Fin 38 → Option (List (Fin 38)) := packedTraceOracle (by decide) codes
def distance : Fin 38 → Fin 38 → ℕ := ![![0,5,1,4,1,2,3,4,5,6,4,3,2,1,2,3,6,5,2,3,4,5,6,5,4,5,6,7,6,5,2,3,4,5,6,7,6,5],![5,0,4,3,6,5,4,3,2,1,1,2,3,6,5,4,1,2,5,6,7,6,5,4,5,6,5,4,3,2,7,8,9,8,7,6,5,4],![1,4,0,5,2,3,4,5,6,5,3,2,1,2,3,4,5,6,1,2,3,4,5,6,5,6,7,6,5,4,3,4,5,6,7,8,7,6],![4,3,5,0,5,6,7,6,5,4,4,5,6,3,2,1,2,1,6,5,4,3,2,1,2,3,4,5,6,5,6,7,8,9,10,9,8,7],![1,6,2,5,0,1,2,3,4,5,5,4,3,2,3,4,7,6,3,4,5,6,7,6,5,6,7,8,7,6,1,2,3,4,5,6,5,4],![2,5,3,6,1,0,1,2,3,4,6,5,4,3,4,5,6,7,4,5,6,7,8,7,6,7,8,9,8,7,2,3,4,5,6,5,4,3],![3,4,4,7,2,1,0,1,2,3,5,6,5,4,5,6,5,6,5,6,7,8,9,8,7,8,9,8,7,6,3,4,5,6,5,4,3,2],![4,3,5,6,3,2,1,0,1,2,4,5,6,5,6,7,4,5,6,7,8,9,8,7,8,9,8,7,6,5,4,5,6,5,4,3,2,1],![5,2,6,5,4,3,2,1,0,1,3,4,5,6,7,6,3,4,7,8,9,8,7,6,7,8,7,6,5,4,5,6,7,6,5,4,3,2],![6,1,5,4,5,4,3,2,1,0,2,3,4,7,6,5,2,3,6,7,8,7,6,5,6,7,6,5,4,3,6,7,8,7,6,5,4,3],![4,1,3,4,5,6,5,4,3,2,0,1,2,5,6,5,2,3,4,5,6,7,6,5,6,5,4,3,2,1,6,7,8,9,8,7,6,5],![3,2,2,5,4,5,6,5,4,3,1,0,1,4,5,6,3,4,3,4,5,6,7,6,7,6,5,4,3,2,5,6,7,8,9,8,7,6],![2,3,1,6,3,4,5,6,5,4,2,1,0,3,4,5,4,5,2,3,4,5,6,7,6,7,6,5,4,3,4,5,6,7,8,9,8,7],![1,6,2,3,2,3,4,5,6,7,5,4,3,0,1,2,5,4,3,4,5,6,5,4,3,4,5,6,7,6,3,4,5,6,7,8,7,6],![2,5,3,2,3,4,5,6,7,6,6,5,4,1,0,1,4,3,4,5,6,5,4,3,2,3,4,5,6,7,4,5,6,7,8,9,8,7],![3,4,4,1,4,5,6,7,6,5,5,6,5,2,1,0,3,2,5,6,5,4,3,2,1,2,3,4,5,6,5,6,7,8,9,10,9,8],![6,1,5,2,7,6,5,4,3,2,2,3,4,5,4,3,0,1,6,7,6,5,4,3,4,5,6,5,4,3,8,9,10,9,8,7,6,5],![5,2,6,1,6,7,6,5,4,3,3,4,5,4,3,2,1,0,7,6,5,4,3,2,3,4,5,6,5,4,7,8,9,10,9,8,7,6],![2,5,1,6,3,4,5,6,7,6,4,3,2,3,4,5,6,7,0,1,2,3,4,5,6,7,8,7,6,5,4,5,6,7,8,9,8,7],![3,6,2,5,4,5,6,7,8,7,5,4,3,4,5,6,7,6,1,0,1,2,3,4,7,8,9,8,7,6,5,6,7,8,9,10,9,8],![4,7,3,4,5,6,7,8,9,8,6,5,4,5,6,5,6,5,2,1,0,1,2,3,6,7,8,9,8,7,6,7,8,9,10,11,10,9],![5,6,4,3,6,7,8,9,8,7,7,6,5,6,5,4,5,4,3,2,1,0,1,2,5,6,7,8,9,8,7,8,9,10,11,12,11,10],![6,5,5,2,7,8,9,8,7,6,6,7,6,5,4,3,4,3,4,3,2,1,0,1,4,5,6,7,8,7,8,9,10,11,12,11,10,9],![5,4,6,1,6,7,8,7,6,5,5,6,7,4,3,2,3,2,5,4,3,2,1,0,3,4,5,6,7,6,7,8,9,10,11,10,9,8],![4,5,5,2,5,6,7,8,7,6,6,7,6,3,2,1,4,3,6,7,6,5,4,3,0,1,2,3,4,5,6,7,8,9,10,11,10,9],![5,6,6,3,6,7,8,9,8,7,5,6,7,4,3,2,5,4,7,8,7,6,5,4,1,0,1,2,3,4,7,8,9,10,11,12,11,10],![6,5,7,4,7,8,9,8,7,6,4,5,6,5,4,3,6,5,8,9,8,7,6,5,2,1,0,1,2,3,8,9,10,11,12,11,10,9],![7,4,6,5,8,9,8,7,6,5,3,4,5,6,5,4,5,6,7,8,9,8,7,6,3,2,1,0,1,2,9,10,11,12,11,10,9,8],![6,3,5,6,7,8,7,6,5,4,2,3,4,7,6,5,4,5,6,7,8,9,8,7,4,3,2,1,0,1,8,9,10,11,10,9,8,7],![5,2,4,5,6,7,6,5,4,3,1,2,3,6,7,6,3,4,5,6,7,8,7,6,5,4,3,2,1,0,7,8,9,10,9,8,7,6],![2,7,3,6,1,2,3,4,5,6,6,5,4,3,4,5,8,7,4,5,6,7,8,7,6,7,8,9,8,7,0,1,2,3,4,5,6,5],![3,8,4,7,2,3,4,5,6,7,7,6,5,4,5,6,9,8,5,6,7,8,9,8,7,8,9,10,9,8,1,0,1,2,3,4,5,6],![4,9,5,8,3,4,5,6,7,8,8,7,6,5,6,7,10,9,6,7,8,9,10,9,8,9,10,11,10,9,2,1,0,1,2,3,4,5],![5,8,6,9,4,5,6,5,6,7,9,8,7,6,7,8,9,10,7,8,9,10,11,10,9,10,11,12,11,10,3,2,1,0,1,2,3,4],![6,7,7,10,5,6,5,4,5,6,8,9,8,7,8,9,8,9,8,9,10,11,12,11,10,11,12,11,10,9,4,3,2,1,0,1,2,3],![7,6,8,9,6,5,4,3,4,5,7,8,9,8,9,10,7,8,9,10,11,12,11,10,11,12,11,10,9,8,5,4,3,2,1,0,1,2],![6,5,7,8,5,4,3,2,3,4,6,7,8,7,8,9,6,7,8,9,10,11,10,9,10,11,10,9,8,7,6,5,4,3,2,1,0,1],![5,4,6,7,4,3,2,1,2,3,5,6,7,6,7,8,5,6,7,8,9,10,9,8,9,10,9,8,7,6,5,6,5,4,3,2,1,0]]
def lengths (u v : Fin 38) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := by decide

def next (u v : Fin 38) : Fin 38 :=
  ⟨packedCell codes u v % 38, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 38) : Prop :=
  (∀ v : Fin 38, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 38, distance u v≤38) ∧
  (∀ v : Fin 38, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)
instance (u : Fin 38) : Decidable (RowGood u) := by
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good32 : RowGood 32 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good33 : RowGood 33 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good34 : RowGood 34 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good35 : RowGood 35 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good36 : RowGood 36 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_good37 : RowGood 37 := by decide
theorem all_rows : ∀ u : Fin 38, RowGood u := by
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
  · exact row_good32
  · exact row_good33
  · exact row_good34
  · exact row_good35
  · exact row_good36
  · exact row_good37
theorem distance_zero (u v : Fin 38) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 38) : distance u v≤38 := (all_rows u).2.1 v
theorem local_step (u v : Fin 38) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 38) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    38 u (distance_bound u v)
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



def S : Finset (Fin 38) := {0, 4, 5, 30}
def rootM (other : Fin 38) : Fin 12 → Option (Fin 38) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 38) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 38)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 38) : List (PartialState (Fin 38)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 38 := 0
def portQ : Fin 38 := 30
def centerFace : Fin 5 := 0
def centerPos : Fin 12 := 11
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

def expected0 : List (PartialState (Fin 38)) := [(Finset.univ,![some 4,some 5,none,none,none,none,none,none,none,none,some 2,some 0]),(Finset.univ,![some 4,some 5,none,none,some 27,some 26,none,none,none,none,some 2,some 0]),(Finset.univ,![some 4,some 5,none,none,none,none,none,none,some 19,some 18,some 2,some 0]),(Finset.univ,![some 4,some 5,none,none,some 27,some 26,none,none,some 19,some 18,some 2,some 0]),(Finset.univ,![some 4,some 5,none,none,none,none,some 21,some 20,some 19,some 18,some 2,some 0]),(Finset.univ,![some 4,some 5,some 6,some 7,none,none,none,none,none,none,some 2,some 0]),(Finset.univ,![some 4,some 5,some 6,some 7,none,none,none,none,some 19,some 18,some 2,some 0]),(Finset.univ,![some 4,some 5,some 6,some 7,none,none,some 21,some 20,some 19,some 18,some 2,some 0]),(Finset.univ,![some 4,some 5,some 6,some 7,some 37,some 36,none,none,none,none,some 2,some 0]),(Finset.univ,![some 4,some 5,some 6,some 7,some 37,some 36,none,none,some 19,some 18,some 2,some 0]),(Finset.univ,![some 4,some 5,some 6,some 7,some 37,some 36,some 21,some 20,some 19,some 18,some 2,some 0]),(Finset.univ,![some 4,some 5,none,none,none,none,none,none,some 11,some 12,some 2,some 0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem stream0_exact : stream 0=expected0 := by decide
def input0 : List Char := OddContact.leafChars 224 0x11e7e08628e4947185a29aabb2d2ca0504435d65544d208080c34e3c35d65648e28607de10040c4110cf61969b71d28b302493b6c9238a181f7841461c824180cbd230008daa52061cdaa52061cdbd230008d11e7e08628e4947185a29aab5565c33d865a6dc74a2cc08080c11e7e08628e4947185a296dab2d4d45565c345004a2cc08080c11e7e08628e4947185a29aabb2d4d45565c345004a2cc08080cbd230008dbd230008d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leaves0_checked : foldStates (fun state => checkLeaf (R10Seed1.successors21)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected0 input0=some [] := by decide
theorem enumeration0_checked : checkEnumeration (R10Seed1.successors21)
    edges [] allow prune S (rootM 0) faces input0=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 0) faces=expected0 from stream0_exact]
  exact leaves0_checked

def expected30 : List (PartialState (Fin 38)) := [(Finset.univ,![some 4,some 5,none,none,none,none,none,none,none,none,some 31,some 30]),(Finset.univ,![some 4,some 5,none,none,some 27,some 26,none,none,none,none,some 31,some 30]),(Finset.univ,![some 4,some 5,none,none,none,none,some 29,some 28,none,none,some 31,some 30]),(Finset.univ,![some 4,some 5,none,none,none,none,some 27,some 26,none,none,some 31,some 30]),(Finset.univ,![some 4,some 5,none,none,none,none,some 23,some 22,none,none,some 31,some 30]),(Finset.univ,![some 4,some 5,none,none,none,none,some 17,some 16,none,none,some 31,some 30]),(Finset.univ,![some 4,some 5,none,none,none,none,none,none,some 33,some 32,some 31,some 30]),(Finset.univ,![some 4,some 5,none,none,some 27,some 26,none,none,some 33,some 32,some 31,some 30]),(Finset.univ,![some 4,some 5,none,none,none,none,some 29,some 28,some 33,some 32,some 31,some 30]),(Finset.univ,![some 4,some 5,none,none,none,none,some 27,some 26,some 33,some 32,some 31,some 30]),(Finset.univ,![some 4,some 5,none,none,none,none,some 23,some 22,some 33,some 32,some 31,some 30]),(Finset.univ,![some 4,some 5,some 6,some 7,none,none,none,none,none,none,some 31,some 30]),(Finset.univ,![some 4,some 5,some 6,some 7,some 8,some 9,none,none,none,none,some 31,some 30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem stream30_exact : stream 30=expected30 := by decide
def input30 : List Char := OddContact.leafChars 350 0x1051879648e28607efbadb090504433d865a6dc74a2cc08080caa52061cd11e7e08565c345004a2cc08040c34e3c34500492079648e28607de105a29aab6dc74a2cc08080c34e3d865a6dc76baa9a0511e7e08628e494720904a2cc08080c11e7e086db1a6dc74a2cc08040c11e7e086db2baa9a051872090504433d865a6dc74a2cc08080c1051879648e28607efb9004a75c6da6583c35d65544d208080c11e7efb965c345004a2cc08040c34e3c34500492079648e28607de105a29aab6dc74a2cc08080c34e3d865a6dc76baa9a0511e7e08628e494720904a2cc08080c11e7efbadb1a6dc74a2cc08040c11e7efbadb2baa9a051872090504433d865a6dc74a2cc08080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leaves30_checked : foldStates (fun state => checkLeaf (R10Seed1.successors21)
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected30 input30=some [] := by decide
theorem enumeration30_checked : checkEnumeration (R10Seed1.successors21)
    edges [] allow prune S (rootM 30) faces input30=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 30) faces=expected30 from stream30_exact]
  exact leaves30_checked

#print axioms oracle_valid
#print axioms enumeration0_checked
#print axioms enumeration30_checked
end R10Seed1.Data21
