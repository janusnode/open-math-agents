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

namespace StageH4.Row25
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,39),(14,15),(15,16),(15,24),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]
abbrev H := OddContact.natEdgeGraph 40 edges
def center : Fin 40 := 15
def anchor : Fin 40 := 14
def neighbors : Fin 40 → Finset (Fin 40) := ![{4,10,13},{9,12,14},{11,12,18},{13,17,23},{0,5},{4,6},{5,7},{6,8},{7,9},{1,8},{0,11},{2,10},{1,2,31},{0,3,39},{1,15},{14,16,24},{15,17,32},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22},{15,25},{24,26},{25,27},{26,28},{27,29},{28,30},{29,31},{12,30},{16,33},{32,34},{33,35},{34,36},{35,37},{36,38},{37,39},{13,38}]

def face0Labels : Fin 12 → Fin 40 := ![0,10,11,2,12,1,14,15,16,17,3,13]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 40 := ![1,12,31,30,29,28,27,26,25,24,15,14]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 40 := ![3,13,39,38,37,36,35,34,33,32,16,17]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 40 := ![0,4,5,6,7,8,9,1,12,2,11,10]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def face4Labels : Fin 12 → Fin 40 := ![0,10,11,2,18,19,20,21,22,23,3,13]
def face4 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face4Labels (by decide) (by decide)

def indexed : Fin 5 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3,face4]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3,face4]
def faces : List (Fin 12 → Fin 40) := faceFunctions copies
def links : List (PhaseConstraint 5) := [(0,4,1,1),(2,0,4,10),(0,0,3,0)]
def stored : Fin 5 → Fin 2 := ![0,0,0,1,0]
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
  apply OddContact.RowPhaseCertificatesFast.R_incidence2_9.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 40) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 0 else (if A=face3Labels then 1 else (if A=face4Labels then 0 else (0)))))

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

private theorem family_ne01 : Set.range face0≠Set.range face3 := by
  intro h
  have hy : (14 : Fin 40)∈Set.range face0 := by decide
  have hn : (14 : Fin 40)∉Set.range face3 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face4 := by
  intro h
  have hy : (12 : Fin 40)∈Set.range face0 := by decide
  have hn : (12 : Fin 40)∉Set.range face4 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face3≠Set.range face4 := by
  intro h
  have hy : (4 : Fin 40)∈Set.range face3 := by decide
  have hn : (4 : Fin 40)∉Set.range face4 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 40 := 0
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face3 face4 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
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

def codes : Fin 40 → ℕ := ![364587489557444086559963156946592014508146632411146349948623783594336896,336542512020856078985968385096403805985759329370173436918569788732129356,308497106574725907662499659528685892943888340874394615537179338931446539,364587489661920466754865573063375946308907721849052436446915690574435405,91501706696720384,112180766017675195529098254015423397830316437935550322018021589853946244,140225957522094193684443782175103472386019123997556983834243021948604869,168271149078751033208606302995600764124175995388329208599606034393760262,196316343874178946733292950809395148837649716502050818901386360925229639,28045191504418798882274563503855849457579109474216174084554981579690049,1096001889284879624770948066566096767673028592306508313280,280451914835235029162909947148651588353286018569782914596467020034220170,56090276024925241024738611983473795098781169757665640785990710320177218,1093762467732044539029858750549366828052277050384423060093969056259637248,420677872566280588322704843166368282050373468580277584268460626085154881,448723064070700582847122883596937421969057272519794998738546935512228752,476769860333848074715647395879489005904782650759938214297886183221687249,84135596244364201269735231347193742025741459116259696315399081969857539,56090383008837597764549127013729360317524236553407476011675905818108034,504813447079538379880942143070113250380038303217899563919597359351276690,588949021592794577254694868925148612139622314571552041299737000759604435,616994213097213376136969618015805917369227484362364020041141418395780374,645039404601632175019255873532754884461689758103896272939886032191313239,84135574513256396646823690518641619084177321586531343435093583158063299,420677872566281983477371712986900189230206241830242361493780219861726159,673084596106051176288231256442741559108581598912156229903174168343578136,701129787610470171329934958009271252547187914837359892823036136637437529,729174979114888970212203584162725447912305225387379971763892719498938010,757220170619307769094098157240875432752334837274321643841124769278580573,841355531164733474044858058388100288303248180173355446504337571318982558,869400936636982763769365275663369836313595321978685114334873746367444959,336542298053027478124648033273703272027442142720700141028492353960198924,448839462570589080622509182627448551263954206983802320273412734601724944,898322540375500163710250626645937330572992852055653713550535369072707616,981581702628130729672794645070452499649636941016247181281303372960766049,1009626892461333962525719322010667773072406943867976854475240071016097956,1037671977007956535529601145442234716467225645483024533391182140120914149,1065710323213417077467051142491901740755526042119491974630300947884697894,1093317415584494678453422533438807132903970408940992529778939413076539879,1093324262544873831442782022147744907595644484146850422587442454276133709]
def oracle : Fin 40 → Fin 40 → Option (List (Fin 40)) := packedTraceOracle (by decide) codes
def distance : Fin 40 → Fin 40 → ℕ := ![![0,5,3,2,1,2,3,4,5,6,1,2,4,1,6,5,4,3,4,5,6,5,4,3,6,7,8,9,8,7,6,5,5,6,7,6,5,4,3,2],![5,0,2,5,6,5,4,3,2,1,4,3,1,6,1,2,3,4,3,4,5,6,7,6,3,4,5,6,5,4,3,2,4,5,6,7,8,9,8,7],![3,2,0,5,4,5,6,5,4,3,2,1,1,4,3,4,5,6,1,2,3,4,5,6,5,6,7,6,5,4,3,2,6,7,8,9,8,7,6,5],![2,5,5,0,3,4,5,6,7,6,3,4,6,1,4,3,2,1,6,5,4,3,2,1,4,5,6,7,8,9,8,7,3,4,5,6,5,4,3,2],![1,6,4,3,0,1,2,3,4,5,2,3,5,2,7,6,5,4,5,6,7,6,5,4,7,8,9,10,9,8,7,6,6,7,8,7,6,5,4,3],![2,5,5,4,1,0,1,2,3,4,3,4,6,3,6,7,6,5,6,7,8,7,6,5,8,9,10,11,10,9,8,7,7,8,9,8,7,6,5,4],![3,4,6,5,2,1,0,1,2,3,4,5,5,4,5,6,7,6,7,8,9,8,7,6,7,8,9,10,9,8,7,6,8,9,10,9,8,7,6,5],![4,3,5,6,3,2,1,0,1,2,5,6,4,5,4,5,6,7,6,7,8,9,8,7,6,7,8,9,8,7,6,5,7,8,9,10,9,8,7,6],![5,2,4,7,4,3,2,1,0,1,6,5,3,6,3,4,5,6,5,6,7,8,9,8,5,6,7,8,7,6,5,4,6,7,8,9,10,9,8,7],![6,1,3,6,5,4,3,2,1,0,5,4,2,7,2,3,4,5,4,5,6,7,8,7,4,5,6,7,6,5,4,3,5,6,7,8,9,10,9,8],![1,4,2,3,2,3,4,5,6,5,0,1,3,2,5,6,5,4,3,4,5,6,5,4,7,8,9,8,7,6,5,4,6,7,8,7,6,5,4,3],![2,3,1,4,3,4,5,6,5,4,1,0,2,3,4,5,6,5,2,3,4,5,6,5,6,7,8,7,6,5,4,3,7,8,9,8,7,6,5,4],![4,1,1,6,5,6,5,4,3,2,3,2,0,5,2,3,4,5,2,3,4,5,6,7,4,5,6,5,4,3,2,1,5,6,7,8,9,8,7,6],![1,6,4,1,2,3,4,5,6,7,2,3,5,0,5,4,3,2,5,6,5,4,3,2,5,6,7,8,9,8,7,6,4,5,6,5,4,3,2,1],![6,1,3,4,7,6,5,4,3,2,5,4,2,5,0,1,2,3,4,5,6,7,6,5,2,3,4,5,6,5,4,3,3,4,5,6,7,8,7,6],![5,2,4,3,6,7,6,5,4,3,6,5,3,4,1,0,1,2,5,6,7,6,5,4,1,2,3,4,5,6,5,4,2,3,4,5,6,7,6,5],![4,3,5,2,5,6,7,6,5,4,5,6,4,3,2,1,0,1,6,7,6,5,4,3,2,3,4,5,6,7,6,5,1,2,3,4,5,6,5,4],![3,4,6,1,4,5,6,7,6,5,4,5,5,2,3,2,1,0,7,6,5,4,3,2,3,4,5,6,7,8,7,6,2,3,4,5,6,5,4,3],![4,3,1,6,5,6,7,6,5,4,3,2,2,5,4,5,6,7,0,1,2,3,4,5,6,7,8,7,6,5,4,3,7,8,9,10,9,8,7,6],![5,4,2,5,6,7,8,7,6,5,4,3,3,6,5,6,7,6,1,0,1,2,3,4,7,8,9,8,7,6,5,4,8,9,10,11,10,9,8,7],![6,5,3,4,7,8,9,8,7,6,5,4,4,5,6,7,6,5,2,1,0,1,2,3,8,9,10,9,8,7,6,5,7,8,9,10,9,8,7,6],![5,6,4,3,6,7,8,9,8,7,6,5,5,4,7,6,5,4,3,2,1,0,1,2,7,8,9,10,9,8,7,6,6,7,8,9,8,7,6,5],![4,7,5,2,5,6,7,8,9,8,5,6,6,3,6,5,4,3,4,3,2,1,0,1,6,7,8,9,10,9,8,7,5,6,7,8,7,6,5,4],![3,6,6,1,4,5,6,7,8,7,4,5,7,2,5,4,3,2,5,4,3,2,1,0,5,6,7,8,9,10,9,8,4,5,6,7,6,5,4,3],![6,3,5,4,7,8,7,6,5,4,7,6,4,5,2,1,2,3,6,7,8,7,6,5,0,1,2,3,4,5,6,5,3,4,5,6,7,8,7,6],![7,4,6,5,8,9,8,7,6,5,8,7,5,6,3,2,3,4,7,8,9,8,7,6,1,0,1,2,3,4,5,6,4,5,6,7,8,9,8,7],![8,5,7,6,9,10,9,8,7,6,9,8,6,7,4,3,4,5,8,9,10,9,8,7,2,1,0,1,2,3,4,5,5,6,7,8,9,10,9,8],![9,6,6,7,10,11,10,9,8,7,8,7,5,8,5,4,5,6,7,8,9,10,9,8,3,2,1,0,1,2,3,4,6,7,8,9,10,11,10,9],![8,5,5,8,9,10,9,8,7,6,7,6,4,9,6,5,6,7,6,7,8,9,10,9,4,3,2,1,0,1,2,3,7,8,9,10,11,12,11,10],![7,4,4,9,8,9,8,7,6,5,6,5,3,8,5,6,7,8,5,6,7,8,9,10,5,4,3,2,1,0,1,2,8,9,10,11,12,11,10,9],![6,3,3,8,7,8,7,6,5,4,5,4,2,7,4,5,6,7,4,5,6,7,8,9,6,5,4,3,2,1,0,1,7,8,9,10,11,10,9,8],![5,2,2,7,6,7,6,5,4,3,4,3,1,6,3,4,5,6,3,4,5,6,7,8,5,6,5,4,3,2,1,0,6,7,8,9,10,9,8,7],![5,4,6,3,6,7,8,7,6,5,6,7,5,4,3,2,1,2,7,8,7,6,5,4,3,4,5,6,7,8,7,6,0,1,2,3,4,5,6,5],![6,5,7,4,7,8,9,8,7,6,7,8,6,5,4,3,2,3,8,9,8,7,6,5,4,5,6,7,8,9,8,7,1,0,1,2,3,4,5,6],![7,6,8,5,8,9,10,9,8,7,8,9,7,6,5,4,3,4,9,10,9,8,7,6,5,6,7,8,9,10,9,8,2,1,0,1,2,3,4,5],![6,7,9,6,7,8,9,10,9,8,7,8,8,5,6,5,4,5,10,11,10,9,8,7,6,7,8,9,10,11,10,9,3,2,1,0,1,2,3,4],![5,8,8,5,6,7,8,9,10,9,6,7,9,4,7,6,5,6,9,10,9,8,7,6,7,8,9,10,11,12,11,10,4,3,2,1,0,1,2,3],![4,9,7,4,5,6,7,8,9,10,5,6,8,3,8,7,6,5,8,9,8,7,6,5,8,9,10,11,12,11,10,9,5,4,3,2,1,0,1,2],![3,8,6,3,4,5,6,7,8,9,4,5,7,2,7,6,5,4,7,8,7,6,5,4,7,8,9,10,11,10,9,8,6,5,4,3,2,1,0,1],![2,7,5,2,3,4,5,6,7,8,3,4,6,1,6,5,4,3,6,7,6,5,4,3,6,7,8,9,10,9,8,7,5,6,5,4,3,2,1,0]]
def lengths (u v : Fin 40) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def neighbors_valid_box : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := neighbors_valid_box.down

def next (u v : Fin 40) : Fin 40 :=
  ⟨packedCell codes u v % 40, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 40) : Prop :=
  (∀ v : Fin 40, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 40, distance u v≤40) ∧
  (∀ v : Fin 40, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)

instance (u : Fin 40) : Decidable (RowGood u) := by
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b36 : PLift (RowGood 36) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b37 : PLift (RowGood 37) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b38 : PLift (RowGood 38) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b39 : PLift (RowGood 39) := ⟨by decide +kernel⟩
theorem all_rows : ∀ u : Fin 40, RowGood u := by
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
  · exact b36.down
  · exact b37.down
  · exact b38.down
  · exact b39.down
theorem distance_zero (u v : Fin 40) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 40) : distance u v≤40 := (all_rows u).2.1 v
theorem local_step (u v : Fin 40) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 40) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    40 u (distance_bound u v)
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



def S : Finset (Fin 40) := {14, 15, 16, 24}
def rootM (other : Fin 40) : Fin 12 → Option (Fin 40) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 40) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 40)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 40) : List (PartialState (Fin 40)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 40 := 16
def portQ : Fin 40 := 24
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

def expected16 : List (PartialState (Fin 40)) := [(Finset.univ,![some 15,some 14,none,none,none,none,none,none,none,none,some 17,some 16]),(Finset.univ,![some 15,some 14,some 1,some 12,none,none,none,none,none,none,some 17,some 16]),(Finset.univ,![some 15,some 14,some 1,some 12,some 31,some 30,none,none,none,none,some 17,some 16]),(Finset.univ,![some 15,some 14,none,none,none,none,none,none,some 13,some 3,some 17,some 16]),(Finset.univ,![some 15,some 14,none,none,none,none,some 38,some 39,some 13,some 3,some 17,some 16])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream16_exact_box : PLift (stream 16=expected16) := ⟨by decide +kernel⟩
theorem stream16_exact : stream 16=expected16 := stream16_exact_box.down
def input16 : List Char := OddContact.leafChars 114 0x28b0924d45565c34508218a39259adb2ba8e04920718510080cbe70c034d28b08c7debafc314433679a59238a18103ce04920718510080cb1f08130d28b08c7de75c6da6583d0471c2fbadb2ba8e04920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves16_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors25
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected16 input16=some []) := ⟨by decide +kernel⟩
theorem enumeration16_checked : checkEnumeration StageH4.successors25
    edges [] allow prune S (rootM 16) faces input16=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 16) faces=expected16 from stream16_exact]
  exact leaves16_checked.down

def expected24 : List (PartialState (Fin 40)) := [(Finset.univ,![some 15,some 14,none,none,none,none,none,none,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 21,some 20,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 4,some 5,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 36,some 37,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,none,none,some 27,some 26,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 4,some 5,some 27,some 26,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 36,some 37,some 27,some 26,some 25,some 24]),(Finset.univ,![some 15,some 14,some 1,some 12,none,none,none,none,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,some 1,some 12,none,none,some 36,some 37,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,some 1,some 12,some 2,some 11,none,none,none,none,some 25,some 24])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream24_exact_box : PLift (stream 24=expected24) := ⟨by decide +kernel⟩
theorem stream24_exact : stream 24=expected24 := stream24_exact_box.down
def input24 : List Char := OddContact.leafChars 252 0x3679a59238a18104435d65544d208c04e3d8671c2fb8b28080cb1f08130db1f08130d3434508218a392db2ba8e3d865a6dc75e7cc04920718510080c3434503ce04c7de75c6c510040c3679a59238a18103ceaabb2dbaf6dc75e7cc04920718510080c3434508218a392db2ba8e3d865a6dc75e7cc04920718510080c28b08c7de75c6da671c0510040c3434503d865a6dc75e7cc0924d456db2ba8e04920718510080c28b0924d45565c34503d8671c2fbadb2ba8e04920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves24_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors25
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected24 input24=some []) := ⟨by decide +kernel⟩
theorem enumeration24_checked : checkEnumeration StageH4.successors25
    edges [] allow prune S (rootM 24) faces input24=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 24) faces=expected24 from stream24_exact]
  exact leaves24_checked.down

#print axioms oracle_valid
#print axioms enumeration16_checked
#print axioms enumeration24_checked
end StageH4.Row25
