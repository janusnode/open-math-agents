import RowPrefix12Data
import CycleOrientation
import OddMateFromFaces
import OddPhaseConstraints
import OddRowTransition
import OddRowRoots
/-! A concrete actual-G exhaustion theorem for the checked Prefix12 row.
All stored phases, matching edges, support incidence, root cases, and positive
path/prune data are proved here or imported from the checked finite row data.
The eighteen contact outcomes are not asserted eliminated by this theorem. -/
namespace OddContact.Prefix12Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
open SimpleGraph Function ThetaThreeMatching DistinctSupportIncidence
open ThetaFiveMissing.Orientation
open Fin.NatCast
abbrev D := ThetaFiveMissing.RowPrefix12Data.H
abbrev A0 := ThetaFiveMissing.RowPrefix12Data.face0
abbrev A1 := ThetaFiveMissing.RowPrefix12Data.face1
abbrev A2 := ThetaFiveMissing.RowPrefix12Data.face2
abbrev copies := ThetaFiveMissing.RowPrefix12Data.faceCopies

private def indexed : Fin 3 → (cycleGraph 12).Copy D := ![A0,A1,A2]
private def links : List (PhaseConstraint 3) := [(0,0,1,0),(0,0,2,0)]

private theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  unfold SharedPhaseConstraint
  decide
private theorem phases_unique : ∀ sigma : Fin 3 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=fun _ => 0 := by
  decide

theorem actual_phases {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length) (f : D.Copy G) :
    (∀ a i, mate hm (f (indexed a i))=f (indexed a (i+1)) ↔ i.val%2=0) ∧
    (∀ a i, mate hm (f (indexed a i))=f (phaseNeighbor (fun j => indexed a j) 0 i)) :=
  stored_phases_of_constraints hm hvt hmin f indexed links (fun _ => 0) links_shared phases_unique

private theorem face01_ne : Set.range A0≠Set.range A1 := by
  intro h
  have hy : (4 : Fin 26)∈Set.range A0 := by decide
  have hn : (4 : Fin 26)∉Set.range A1 := by decide
  rw [h] at hy
  exact hn hy
private theorem face02_ne : Set.range A0≠Set.range A2 := by
  intro h
  have hy : (4 : Fin 26)∈Set.range A0 := by decide
  have hn : (4 : Fin 26)∉Set.range A2 := by decide
  rw [h] at hy
  exact hn hy
private theorem face12_ne : Set.range A1≠Set.range A2 := by
  intro h
  have hy : (1 : Fin 26)∈Set.range A1 := by decide
  have hn : (1 : Fin 26)∉Set.range A2 := by decide
  rw [h] at hy
  exact hn hy

private def family : SupportFamily D (0 : Fin 26) 3 :=
  familyOfTriple A0 A1 A2 (by decide) (by decide) (by decide) face01_ne face02_ne face12_ne
private def known : Fin 2 → (cycleGraph 12).Copy D := ![A0,A1]

private theorem known_at_center : ∀ A∈copies, (1 : Fin 26)∈Set.range A →
    ∃ j : Fin 2, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,ThetaFiveMissing.RowPrefix12Data.faceCopies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact False.elim ((by decide : (1 : Fin 26)∉Set.range A2) hm)

theorem choose_cycle {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : HasMate G) (hdeg : ∀ v, G.degree v=3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length) (f : D.Copy G) :
    ∃ K : (cycleGraph 12).Copy G,
      K 0=f 1 ∧ K 1=f 10 ∧ mate hm (K 0)=K 1 ∧
      (∀ A∈copies, Set.range K≠Set.range (f.comp A)) ∧
      (K 11=f 9 ∨ K 11=f 14) := by
  classical
  have hp := (actual_phases hm hvt hmin f).2 (0 : Fin 3) (5 : Fin 12)
  have hanchor : mate hm (f 1)=f 10 := hp
  obtain ⟨E,h0,h1,hmatch,hnew⟩ := fresh_matched_cycle hm hvt hmin family f hanchor
    copies known (by decide : 2<3) known_at_center
  let K := centerFirst E
  have hK0 : K 0=f 1 := by simpa only [K,centerFirst_zero] using h1
  have hK1 : K 1=f 10 := by simpa only [K,centerFirst_one] using h0
  have hKM : mate hm (K 0)=K 1 := matching_centerFirst hm hvt E hmatch
  have hKN : ∀ A∈copies, Set.range K≠Set.range (f.comp A) := by
    intro A hA he
    exact hnew A hA ((range_centerFirst E).symm.trans he)
  have hN := ThetaTwoCoverage.neighborFinset_of_three hdeg (f 1) (f 10) (f 9) (f 14)
    (f.toHom.map_rel' (by decide)) (f.toHom.map_rel' (by decide)) (f.toHom.map_rel' (by decide))
    (fun h => (by decide : (10 : Fin 26)≠9) (f.injective h))
    (fun h => (by decide : (10 : Fin 26)≠14) (f.injective h))
    (fun h => (by decide : (9 : Fin 26)≠14) (f.injective h))
  have hpred : K 11∈G.neighborFinset (f 1) := by
    apply (G.mem_neighborFinset _ _).mpr
    rw [←hK0]
    exact K.toHom.map_rel' (by decide)
  rw [hN] at hpred
  simp only [Finset.mem_insert,Finset.mem_singleton] at hpred
  refine ⟨K,hK0,hK1,hKM,hKN,?_⟩
  rcases hpred with h | h | h
  · have he : (11 : Fin 12)=1 := K.injective (h.trans hK1.symm)
    exact False.elim ((by decide : (11 : Fin 12)≠1) he)
  · exact Or.inl h
  · exact Or.inr h

private theorem root_support9 : rowRootSupport (1 : Fin 26) 10 9 14=ThetaFiveMissing.RowPrefix12Data.S := by decide
private theorem root_support14 : rowRootSupport (1 : Fin 26) 10 14 9=ThetaFiveMissing.RowPrefix12Data.S := by decide
private theorem faces_cover : supportAfter ThetaFiveMissing.RowPrefix12Data.S
    ThetaFiveMissing.RowPrefix12Data.faces=Finset.univ := by decide

/-- Actual G contacts belong to the exact checked18-state row (12+6).
There is no oracle, scalar, phase-table, or root-case premise in this theorem. -/
theorem contacts_exhausted {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : HasMate G) (hdeg : ∀ v, G.degree v=3) (hbip : G.IsBipartite)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length) (f : D.Copy G) :
    ∃ K : (cycleGraph 12).Copy G, ∃ contact : Fin 12 → Option (Fin 26),
      K 0=f 1 ∧ K 1=f 10 ∧ (∀ A∈copies, Set.range K≠Set.range (f.comp A)) ∧
      ExactContacts f K contact ∧
      ((Finset.univ,contact)∈ThetaFiveMissing.RowPrefix12Data.expected9 ∨
       (Finset.univ,contact)∈ThetaFiveMissing.RowPrefix12Data.expected14) := by
  obtain ⟨K,h0,h1,hM,hnew,hport⟩ := choose_cycle hm hdeg hvt hmin f
  have hphase : ∀ A∈copies, ∀ i : Fin 12,
      mate hm (f (A i))=f (A (i+1)) ↔ i.val%2=(0 : Fin 2).val := by
    intro A hA i
    have hp := (actual_phases hm hvt hmin f).1
    simp only [copies,ThetaFiveMissing.RowPrefix12Data.faceCopies,List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl | rfl | rfl
    · exact hp 0 i
    · exact hp 1 i
    · exact hp 2 i
  have hprune : ∀ contact, ExactContacts f K contact → ∀ T a, Fits contact T a →
      ThetaFiveMissing.RowPrefix12Data.prune (T,a)=true := by
    intro contact hc T a hfit
    exact allNecessaryPrune_sound (fun v => (hdeg v).le) hbip hmin
      ThetaFiveMissing.RowPrefix12Data.neighbors ThetaFiveMissing.RowPrefix12Data.neighbors_valid
      ThetaFiveMissing.RowPrefix12Data.oracle ThetaFiveMissing.RowPrefix12Data.oracle_valid
      ThetaFiveMissing.RowPrefix12Data.lengths ThetaFiveMissing.RowPrefix12Data.lengths_valid
      ThetaFiveMissing.RowPrefix12Data.anchor f K h1 hc T a hfit
  rcases hport with hp | hp
  · have hr := rowRoot_exact hmin f K (1 : Fin 26) 10 9 14 h0 h1 hp
      (by decide) (by decide) (by decide)
    rw [root_support9] at hr
    obtain ⟨contact,hc,_,hmem⟩ := actual_contacts_phased hm (fun v => (hdeg v).le) hvt hmin
      f K hM copies hnew (fun _ => 0) hphase ThetaFiveMissing.RowPrefix12Data.S
      (ThetaFiveMissing.RowPrefix12Data.rootM 9) hr faces_cover
      ThetaFiveMissing.RowPrefix12Data.prune hprune
    change (Finset.univ,contact)∈ThetaFiveMissing.RowPrefix12Data.stream 9 at hmem
    rw [ThetaFiveMissing.RowPrefix12Data.stream9_exact] at hmem
    exact ⟨K,contact,h0,h1,hnew,hc,Or.inl hmem⟩
  · have hr := rowRoot_exact hmin f K (1 : Fin 26) 10 14 9 h0 h1 hp
      (by decide) (by decide) (by decide)
    rw [root_support14] at hr
    obtain ⟨contact,hc,_,hmem⟩ := actual_contacts_phased hm (fun v => (hdeg v).le) hvt hmin
      f K hM copies hnew (fun _ => 0) hphase ThetaFiveMissing.RowPrefix12Data.S
      (ThetaFiveMissing.RowPrefix12Data.rootM 14) hr faces_cover
      ThetaFiveMissing.RowPrefix12Data.prune hprune
    change (Finset.univ,contact)∈ThetaFiveMissing.RowPrefix12Data.stream 14 at hmem
    rw [ThetaFiveMissing.RowPrefix12Data.stream14_exact] at hmem
    exact ⟨K,contact,h0,h1,hnew,hc,Or.inr hmem⟩

#print axioms actual_phases
#print axioms choose_cycle
#print axioms contacts_exhausted
end OddContact.Prefix12Actual
