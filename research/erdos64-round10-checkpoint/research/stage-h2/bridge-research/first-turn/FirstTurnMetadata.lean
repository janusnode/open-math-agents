import FirstTurnTargets
import PackedTraceSoundness
import CoveredActualRow
namespace ThetaThreeFirstTurn.Meta
open SimpleGraph Function OddContact Fin.NatCast
abbrev edges := sourceEdges
abbrev H := sourceGraph
def codes : Fin 21 → ℕ := ![1730106279874289334835557439853826112,26584559915737616991946582532695793728,1350326855376046530946665464376074305,2700654510579257041860866090231144578,4050980558582600755552965056856338627,5401307411443467676364262856375419140,6751634264304334742443670167654519109,8144158670345598961266142748584993160,12152941673232622654107600974606266953,13503268528569369651165520442314236554,14853595381469536102370480518062715595,823368957691810545664,4051032069464128367175325994443354307,16204581573613714666136243310188086028,17596446801323215161101204348128777037,18946773652926799377123269193739330448,22955556416891395487887183187206272081,24305878119921698979210703194338436242,25655875383626506558071768982521459923,400548614795731613311257126312607744,26605658772774268503677788936722452545]
def distance : Fin 21 → Fin 21 → ℕ := ![![0,1,2,3,4,5,6,5,4,3,2,1,4,5,6,5,4,3,2,1,2],![1,0,1,2,3,4,5,6,5,4,3,2,3,4,5,6,5,4,3,2,1],![2,1,0,1,2,3,4,5,6,5,4,3,2,3,4,5,6,5,4,3,2],![3,2,1,0,1,2,3,4,5,6,5,4,1,2,3,4,5,6,5,4,3],![4,3,2,1,0,1,2,3,4,5,6,5,2,3,4,5,6,7,6,5,4],![5,4,3,2,1,0,1,2,3,4,5,6,3,4,5,6,7,8,7,6,5],![6,5,4,3,2,1,0,1,2,3,4,5,4,5,6,7,8,9,8,7,6],![5,6,5,4,3,2,1,0,1,2,3,4,5,6,7,8,9,8,7,6,7],![4,5,6,5,4,3,2,1,0,1,2,3,6,7,8,9,8,7,6,5,6],![3,4,5,6,5,4,3,2,1,0,1,2,7,8,9,8,7,6,5,4,5],![2,3,4,5,6,5,4,3,2,1,0,1,6,7,8,7,6,5,4,3,4],![1,2,3,4,5,6,5,4,3,2,1,0,5,6,7,6,5,4,3,2,3],![4,3,2,1,2,3,4,5,6,7,6,5,0,1,2,3,4,5,6,5,4],![5,4,3,2,3,4,5,6,7,8,7,6,1,0,1,2,3,4,5,6,5],![6,5,4,3,4,5,6,7,8,9,8,7,2,1,0,1,2,3,4,5,6],![5,6,5,4,5,6,7,8,9,8,7,6,3,2,1,0,1,2,3,4,7],![4,5,6,5,6,7,8,9,8,7,6,5,4,3,2,1,0,1,2,3,6],![3,4,5,6,7,8,9,8,7,6,5,4,5,4,3,2,1,0,1,2,5],![2,3,4,5,6,7,8,7,6,5,4,3,6,5,4,3,2,1,0,1,4],![1,2,3,4,5,6,7,6,5,4,3,2,5,6,5,4,3,2,1,0,3],![2,1,2,3,4,5,6,7,6,5,4,3,4,5,6,7,6,5,4,3,0]]
def next (u v : Fin 21) : Fin 21 := ⟨packedCell codes u v % 21,Nat.mod_lt _ (by decide)⟩
def oracle : Fin 21 → Fin 21 → Option (List (Fin 21)) := packedTraceOracle (by decide) codes
def lengths (u v : Fin 21) : Option ℕ := some (distance u v)
def RowGood (u : Fin 21) : Prop :=
  (∀ v : Fin 21, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 21, distance u v≤21) ∧
  (∀ v : Fin 21, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)
instance (u : Fin 21) : Decidable (RowGood u) := by unfold RowGood; infer_instance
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
theorem all_rows : ∀ u : Fin 21, RowGood u := by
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
theorem distance_zero (u v : Fin 21) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 21) : distance u v≤21 := (all_rows u).2.1 v
theorem local_step (u v : Fin 21) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h
theorem oracle_facts (u v : Fin 21) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    21 u (distance_bound u v)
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
def center : Fin 21 := 1
def portP : Fin 21 := 0
def portQ : Fin 21 := 20
def unused : Fin 21 := 2
def S : Finset (Fin 21) := {0,1,2,20}
def facesData : Fin 2 → Fin 12 → Fin 21 := ![![0,1,2,3,4,5,6,7,8,9,10,11],![0,1,2,3,12,13,14,15,16,17,18,19]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def faces_injective_box : PLift (∀ i, Injective (facesData i)) := ⟨by decide +kernel⟩
theorem faces_injective : ∀ i, Injective (facesData i) := faces_injective_box.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def faces_next_box : PLift (∀ i j, H.Adj (facesData i j) (facesData i (j+1))) := ⟨by decide +kernel⟩
theorem faces_next : ∀ i j, H.Adj (facesData i j) (facesData i (j+1)) := faces_next_box.down
def faceCopy (i : Fin 2) : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H (facesData i) (faces_injective i) (faces_next i)
def faces : List ((cycleGraph 12).Copy H) := (List.finRange 2).map faceCopy
def neighbors : Fin 21 → Finset (Fin 21) := ![{1,11,19},{0,2,20},{1,3},{2,4,12},{3,5},{4,6},{5,7},{6,8},{7,9},{8,10},{9,11},{0,10},{3,13},{12,14},{13,15},{14,16},{15,17},{16,18},{17,19},{0,18},{1}]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def neighbors_valid_box : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := neighbors_valid_box.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def bounds_box : PLift (∀ e∈edges, e.1<21 ∧ e.2<21 ∧ e.1≠e.2) := ⟨by decide +kernel⟩
theorem bounds : ∀ e∈edges, e.1<21 ∧ e.2<21 ∧ e.1≠e.2 := bounds_box.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def adjP_box : PLift (H.Adj portP center) := ⟨by decide +kernel⟩
theorem adjP : H.Adj portP center := adjP_box.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def adjQ_box : PLift (H.Adj center portQ) := ⟨by decide +kernel⟩
theorem adjQ : H.Adj center portQ := adjQ_box.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def adjUnused_box : PLift (H.Adj center unused) := ⟨by decide +kernel⟩
theorem adjUnused : H.Adj center unused := adjUnused_box.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def ports_ne_box : PLift (portP≠portQ) := ⟨by decide +kernel⟩
theorem ports_ne : portP≠portQ := ports_ne_box.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def unusedP_box : PLift (unused≠portP) := ⟨by decide +kernel⟩
theorem unusedP : unused≠portP := unusedP_box.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def unusedQ_box : PLift (unused≠portQ) := ⟨by decide +kernel⟩
theorem unusedQ : unused≠portQ := unusedQ_box.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def S_eq_box : PLift (S=insert unused (CoveredContact.assignmentSupport (CoveredContact.rootContact portP center portQ))) := ⟨by decide +kernel⟩
theorem S_eq : S=insert unused (CoveredContact.assignmentSupport (CoveredContact.rootContact portP center portQ)) := S_eq_box.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def cover_box : PLift (CoveredContact.supportAfter S (CoveredContact.faceFunctions faces)=Finset.univ) := ⟨by decide +kernel⟩
theorem cover : CoveredContact.supportAfter S (CoveredContact.faceFunctions faces)=Finset.univ := cover_box.down
theorem face_miss : ∀ A∈faces, ∃ (i : Fin 12) (u : Fin 21),
    CoveredContact.rootContact portP center portQ i=some u ∧ u∉Set.range A := by
  intro A hA
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
  fin_cases j <;> exact ⟨2,portQ,by decide,by decide⟩
#print axioms oracle_valid
#print axioms lengths_valid
#print axioms face_miss
end ThetaThreeFirstTurn.Meta
