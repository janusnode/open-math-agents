import PackedLeafInput
import Seed2PhaseCertificates
import PackedTraceSoundness
import Seed2Targets
import FiniteGraphHelpers
import OddAllPrunes
import OddRowRoots
import OddSupportChoice
import OddPhaseConstraints

namespace StageH4.Row11
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29)]
abbrev H := OddContact.natEdgeGraph 30 edges
def center : Fin 30 := 3
def anchor : Fin 30 := 13
def neighbors : Fin 30 → Finset (Fin 30) := ![{4,10,13},{9,12,14},{11,12,18},{13,17,23},{0,5},{4,6},{5,7},{6,8},{7,9,29},{1,8},{0,11},{2,10,24},{1,2},{0,3},{1,15},{14,16},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22},{11,25},{24,26},{25,27},{26,28},{27,29},{8,28}]

def face0Labels : Fin 12 → Fin 30 := ![0,10,11,2,12,1,14,15,16,17,3,13]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 30 := ![0,10,11,2,18,19,20,21,22,23,3,13]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 30 := ![0,4,5,6,7,8,9,1,12,2,11,10]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 30 := ![1,9,8,29,28,27,26,25,24,11,2,12]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def indexed : Fin 4 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3]
def faces : List (Fin 12 → Fin 30) := faceFunctions copies
def links : List (PhaseConstraint 4) := [(0,3,1,3),(2,5,3,2)]
def stored : Fin 4 → Fin 2 := ![0,0,1,1]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  unfold SharedPhaseConstraint
  decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.R_incidence1_8.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 30) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 1 else (if A=face3Labels then 1 else (0))))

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
  have hy : (12 : Fin 30)∈Set.range face0 := by decide
  have hn : (12 : Fin 30)∉Set.range face1 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (14 : Fin 30)∈Set.range face0 := by decide
  have hn : (14 : Fin 30)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face1≠Set.range face2 := by
  intro h
  have hy : (18 : Fin 30)∈Set.range face1 := by decide
  have hn : (18 : Fin 30)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 30 := 11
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

def codes : Fin 30 → ℕ := ![97336936984847582233341892051259133378787434225246848,218927938759816846299677406490828864380763943040761932,291523829326461522712573617160608551024992465143472907,316229238594913692229165456891511840057465033831797837,121596936225931122794546578081994747326875294272323584,145951770685432293697249786283498219461860521289990532,170277279418627259399135945603330073310785453484691909,194602608318612946850720651104992502037692105715384838,705434454865416387887484863331792460615736613274423879,194602598214605468803123007985561256583832532003590209,4180915410174879144753069565603052083803648837071552,57012482914117920410328355186853528738700873341345930,24325418838896601363728440336561115907849472996286530,1061940184267959332068792674785182459101184,24325326050444810601462360626101316685055845103046721,340554564637572148210688652739642281567334126705501072,364879890683062450208165945226709717140894646091969489,389128012323891817282957281907665004316217729606235139,48650652096998260080408780371651610154442030290837634,437855868819533348245999197582096771204492479605843090,462181194865023646235023554203309320234867191591548115,486506520910513859174225212042995901067990218695066902,510831846955998628924784128214988490773960647266620759,72975978143544968728504137313897544649242769867157699,608133151110001017121774884077134591801183400295707339,632458475710190639546502070430467472379461163695572504,656783708984580912998131183025217699208127489182635609,681103097679669555544047522909813763645285265488586522,705048433299453820124346087441457041638173691884713819,705054372092678293254120669083000450452324198641598984]
def oracle : Fin 30 → Fin 30 → Option (List (Fin 30)) := packedTraceOracle (by decide) codes
def distance : Fin 30 → Fin 30 → ℕ := ![![0,5,3,2,1,2,3,4,5,6,1,2,4,1,6,5,4,3,4,5,6,5,4,3,3,4,5,6,7,6],![5,0,2,5,6,5,4,3,2,1,4,3,1,6,1,2,3,4,3,4,5,6,7,6,4,5,6,5,4,3],![3,2,0,5,4,5,6,5,4,3,2,1,1,4,3,4,5,6,1,2,3,4,5,6,2,3,4,5,6,5],![2,5,5,0,3,4,5,6,7,6,3,4,6,1,4,3,2,1,6,5,4,3,2,1,5,6,7,8,9,8],![1,6,4,3,0,1,2,3,4,5,2,3,5,2,7,6,5,4,5,6,7,6,5,4,4,5,6,7,6,5],![2,5,5,4,1,0,1,2,3,4,3,4,6,3,6,7,6,5,6,7,8,7,6,5,5,6,7,6,5,4],![3,4,6,5,2,1,0,1,2,3,4,5,5,4,5,6,7,6,7,8,9,8,7,6,6,7,6,5,4,3],![4,3,5,6,3,2,1,0,1,2,5,6,4,5,4,5,6,7,6,7,8,9,8,7,7,6,5,4,3,2],![5,2,4,7,4,3,2,1,0,1,6,5,3,6,3,4,5,6,5,6,7,8,9,8,6,5,4,3,2,1],![6,1,3,6,5,4,3,2,1,0,5,4,2,7,2,3,4,5,4,5,6,7,8,7,5,6,5,4,3,2],![1,4,2,3,2,3,4,5,6,5,0,1,3,2,5,6,5,4,3,4,5,6,5,4,2,3,4,5,6,7],![2,3,1,4,3,4,5,6,5,4,1,0,2,3,4,5,6,5,2,3,4,5,6,5,1,2,3,4,5,6],![4,1,1,6,5,6,5,4,3,2,3,2,0,5,2,3,4,5,2,3,4,5,6,7,3,4,5,6,5,4],![1,6,4,1,2,3,4,5,6,7,2,3,5,0,5,4,3,2,5,6,5,4,3,2,4,5,6,7,8,7],![6,1,3,4,7,6,5,4,3,2,5,4,2,5,0,1,2,3,4,5,6,7,6,5,5,6,7,6,5,4],![5,2,4,3,6,7,6,5,4,3,6,5,3,4,1,0,1,2,5,6,7,6,5,4,6,7,8,7,6,5],![4,3,5,2,5,6,7,6,5,4,5,6,4,3,2,1,0,1,6,7,6,5,4,3,7,8,9,8,7,6],![3,4,6,1,4,5,6,7,6,5,4,5,5,2,3,2,1,0,7,6,5,4,3,2,6,7,8,9,8,7],![4,3,1,6,5,6,7,6,5,4,3,2,2,5,4,5,6,7,0,1,2,3,4,5,3,4,5,6,7,6],![5,4,2,5,6,7,8,7,6,5,4,3,3,6,5,6,7,6,1,0,1,2,3,4,4,5,6,7,8,7],![6,5,3,4,7,8,9,8,7,6,5,4,4,5,6,7,6,5,2,1,0,1,2,3,5,6,7,8,9,8],![5,6,4,3,6,7,8,9,8,7,6,5,5,4,7,6,5,4,3,2,1,0,1,2,6,7,8,9,10,9],![4,7,5,2,5,6,7,8,9,8,5,6,6,3,6,5,4,3,4,3,2,1,0,1,7,8,9,10,11,10],![3,6,6,1,4,5,6,7,8,7,4,5,7,2,5,4,3,2,5,4,3,2,1,0,6,7,8,9,10,9],![3,4,2,5,4,5,6,7,6,5,2,1,3,4,5,6,7,6,3,4,5,6,7,6,0,1,2,3,4,5],![4,5,3,6,5,6,7,6,5,6,3,2,4,5,6,7,8,7,4,5,6,7,8,7,1,0,1,2,3,4],![5,6,4,7,6,7,6,5,4,5,4,3,5,6,7,8,9,8,5,6,7,8,9,8,2,1,0,1,2,3],![6,5,5,8,7,6,5,4,3,4,5,4,6,7,6,7,8,9,6,7,8,9,10,9,3,2,1,0,1,2],![7,4,6,9,6,5,4,3,2,3,6,5,5,8,5,6,7,8,7,8,9,10,11,10,4,3,2,1,0,1],![6,3,5,8,5,4,3,2,1,2,7,6,4,7,4,5,6,7,6,7,8,9,10,9,5,4,3,2,1,0]]
def lengths (u v : Fin 30) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def neighbors_valid_box : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := neighbors_valid_box.down

def next (u v : Fin 30) : Fin 30 :=
  ⟨packedCell codes u v % 30, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 30) : Prop :=
  (∀ v : Fin 30, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 30, distance u v≤30) ∧
  (∀ v : Fin 30, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)

instance (u : Fin 30) : Decidable (RowGood u) := by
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
theorem all_rows : ∀ u : Fin 30, RowGood u := by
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
theorem distance_zero (u v : Fin 30) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 30) : distance u v≤30 := (all_rows u).2.1 v
theorem local_step (u v : Fin 30) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 30) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    30 u (distance_bound u v)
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



def S : Finset (Fin 30) := {3, 13, 17, 23}
def rootM (other : Fin 30) : Fin 12 → Option (Fin 30) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 30) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 30)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 30) : List (PartialState (Fin 30)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 30 := 17
def portQ : Fin 30 := 23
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

def expected17 : List (PartialState (Fin 30)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,some 27,some 26,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 14,some 15,some 16,some 17])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream17_exact_box : PLift (stream 17=expected17) := ⟨by decide +kernel⟩
theorem stream17_exact : stream 17=expected17 := stream17_exact_box.down
def input17 : List Char := OddContact.leafChars 108 0x3608628e494e04920718510040c8a39259a775c6da6585d65544d24503ce34c2ca2481c61440c20400173434509e669b71d20718510040c3608628e49669d04435d65544d208b61969b71d20718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves17_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors11
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected17 input17=some []) := ⟨by decide +kernel⟩
theorem enumeration17_checked : checkEnumeration StageH4.successors11
    edges [] allow prune S (rootM 17) faces input17=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 17) faces=expected17 from stream17_exact]
  exact leaves17_checked.down

def expected23 : List (PartialState (Fin 30)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 29,some 28,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 27,some 26,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 29,some 28,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,some 29,some 28,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 20,some 21,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,some 29,some 28,some 22,some 23])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream23_exact_box : PLift (stream 23=expected23) := ⟨by decide +kernel⟩
theorem stream23_exact : stream 23=expected23 := stream23_exact_box.down
def input23 : List Char := OddContact.leafChars 266 0x2a28e495d71b69960b0924d45565c34503ce04920718510080c8a39259a775c6da6585d65544d24503ce34c2ca2481c61440c20400573608628e49545565c34503ce04c08b61969b71d20718510080c28b61969b7165544d208c04e3d04433608628c920718510080c99d24720d28b61969b71d9648e28603435d65544d208c04920718510080c3435d69e669b71d20718510040c3608628dd71b69960b0924d45565c34503ce04920718510080c3608628e49669d65c34503ce04c08b61969b71d20718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves23_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors11
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected23 input23=some []) := ⟨by decide +kernel⟩
theorem enumeration23_checked : checkEnumeration StageH4.successors11
    edges [] allow prune S (rootM 23) faces input23=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 23) faces=expected23 from stream23_exact]
  exact leaves23_checked.down

#print axioms oracle_valid
#print axioms enumeration17_checked
#print axioms enumeration23_checked
end StageH4.Row11
