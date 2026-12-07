import FullTurnContactIntervals

/-! Sound partial-pattern pruning and merging.  A partial assignment's `none`
means unknown until all old labels are covered; it never means fresh merely
because one old cycle omitted that position. -/

namespace FullTurnCertificate
open Function SimpleGraph
open Fin.NatCast

section Partial
variable {U : Type*} [DecidableEq U]

def Recorded (S : Finset U) (m : Fin 12 → Option U) : Prop :=
  ∀ i u, m i=some u → u∈S

def Fits (contact : Fin 12 → Option U) (S : Finset U) (m : Fin 12 → Option U) : Prop :=
  Recorded S m ∧ ∀ i u, u∈S → (contact i=some u ↔ m i=some u)

def CompatibleAt (S : Finset U) (m : Fin 12 → Option U)
    (T : Finset U) (n : Fin 12 → Option U) (i : Fin 12) : Prop :=
    (match m i,n i with | some u,some v => u=v | _,_ => True) ∧
    (match m i with | some u => u∈T → n i=some u | none => True) ∧
    (match n i with | some u => u∈S → m i=some u | none => True)

def Compatible (S : Finset U) (m : Fin 12 → Option U)
    (T : Finset U) (n : Fin 12 → Option U) : Prop :=
  ∀ i, CompatibleAt S m T n i

instance [Fintype U] (S : Finset U) (m : Fin 12 → Option U) : Decidable (Recorded S m) := by
  unfold Recorded
  infer_instance

instance [Fintype U] (contact : Fin 12 → Option U) (S : Finset U)
    (m : Fin 12 → Option U) : Decidable (Fits contact S m) := by
  unfold Fits
  infer_instance

instance (S : Finset U) (m : Fin 12 → Option U)
    (T : Finset U) (n : Fin 12 → Option U) (i : Fin 12) : Decidable (CompatibleAt S m T n i) := by
  unfold CompatibleAt
  cases m i <;> cases n i <;> infer_instance

instance (S : Finset U) (m : Fin 12 → Option U)
    (T : Finset U) (n : Fin 12 → Option U) : Decidable (Compatible S m T n) := by
  unfold Compatible
  infer_instance

omit [DecidableEq U] in
theorem Fits.forced {contact : Fin 12 → Option U} {S : Finset U}
    {m : Fin 12 → Option U} (h : Fits contact S m) {i : Fin 12} {u : U}
    (hm : m i=some u) : contact i=some u :=
  (h.2 i u (h.1 i u hm)).mpr hm

omit [DecidableEq U] in
/-- Every actual contact record passes the finite pairwise compatibility
filter.  Rejecting an incompatible branch is therefore sound. -/
theorem compatible_of_fits {contact : Fin 12 → Option U} {S T : Finset U}
    {m n : Fin 12 → Option U} (hm : Fits contact S m) (hn : Fits contact T n) :
    Compatible S m T n := by
  intro i
  refine ⟨?_,?_,?_⟩
  · cases hi : m i with
    | none => trivial
    | some u =>
      cases hj : n i with
      | none => trivial
      | some v => exact Option.some.inj ((hm.forced hi).symm.trans (hn.forced hj))
  · cases hi : m i with
    | none => trivial
    | some u =>
      intro hu
      exact (hn.2 i u hu).mp (hm.forced hi)
  · cases hi : n i with
    | none => trivial
    | some u =>
      intro hu
      exact (hm.2 i u hu).mp (hn.forced hi)

def mergeAssignment (m n : Fin 12 → Option U) (i : Fin 12) : Option U :=
  match m i with
  | none => n i
  | some u => some u

/-- Merging two actual partial patterns preserves exactness on the union of
their old supports.  Unassigned positions remain unknown. -/
theorem merge_fits {contact : Fin 12 → Option U} {S T : Finset U}
    {m n : Fin 12 → Option U} (hm : Fits contact S m) (hn : Fits contact T n) :
    Fits contact (S∪T) (mergeAssignment m n) := by
  constructor
  · intro i u hu
    cases hi : m i with
    | none =>
      have hn' : n i=some u := by simpa [mergeAssignment,hi] using hu
      exact Finset.mem_union.mpr (Or.inr (hn.1 i u hn'))
    | some v =>
      have he : v=u := by simpa [mergeAssignment,hi] using hu
      subst u
      exact Finset.mem_union.mpr (Or.inl (hm.1 i v hi))
  · intro i u hu
    constructor
    · intro hc
      by_cases hs : u∈S
      · have hi := (hm.2 i u hs).mp hc
        simp [mergeAssignment,hi]
      · have ht : u∈T := (Finset.mem_union.mp hu).resolve_left hs
        have hni := (hn.2 i u ht).mp hc
        cases hi : m i with
        | none => simp [mergeAssignment,hi,hni]
        | some v =>
          have hv : v=u := Option.some.inj ((hm.forced hi).symm.trans hc)
          subst v
          simp [mergeAssignment,hi]
    · intro hmerge
      cases hi : m i with
      | none =>
        have hni : n i=some u := by simpa [mergeAssignment,hi] using hmerge
        exact hn.forced hni
      | some v =>
        have hv : v=u := by simpa [mergeAssignment,hi] using hmerge
        subst v
        exact hm.forced hi

omit [DecidableEq U] in
/-- Once the processed supports cover every old vertex, the completed
partial assignment is the ENTIRE exact contact map, including all fresh positions. -/
theorem fits_univ_eq [Fintype U] {contact m : Fin 12 → Option U}
    (hm : Fits contact Finset.univ m) : contact=m := by
  funext i
  cases hc : contact i with
  | none =>
    cases hi : m i with
    | none => rfl
    | some u =>
      have hs := hm.forced hi
      rw [hc] at hs
      cases hs
  | some u =>
    have hs := (hm.2 i u (Finset.mem_univ u)).mp hc
    exact hs.symm

def OldInjective (contact : Fin 12 → Option U) : Prop :=
  ∀ i j u, contact i=some u → contact j=some u → i=j

omit [DecidableEq U] in
theorem exactContacts_oldInjective {V : Type*} {f : U → V} {E : Fin 12 → V}
    {contact : Fin 12 → Option U} (hE : Injective E) (hc : ExactContacts f E contact) :
    OldInjective contact := by
  intro i j u hi hj
  apply hE
  exact ((hc i u).mp hi).trans ((hc j u).mp hj).symm

def assignmentSupport [Fintype U] (m : Fin 12 → Option U) : Finset U :=
  Finset.univ.filter (fun u => ∃ i, m i=some u)

/-- The forced old turn can initialize the search without declaring any
other position fresh.  Injectivity makes the forced old labels exact. -/
theorem fits_of_extends [Fintype U] {contact m : Fin 12 → Option U}
    (hinj : OldInjective contact)
    (hext : ∀ i u, m i=some u → contact i=some u) :
    Fits contact (assignmentSupport m) m := by
  constructor
  · intro i u hi
    simp only [assignmentSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i,hi⟩
  · intro i u hu
    simp only [assignmentSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    constructor
    · intro hi
      obtain ⟨j,hj⟩ := hu
      have hij := hinj i j u hi (hext j u hj)
      simpa only [hij] using hj
    · exact hext i u

end Partial

section Intervals
variable {U : Type*} [DecidableEq U]

def patternAssignment (A : Fin 12 → U) (p : OverlapPattern) (i : Fin 12) : Option U :=
  match p with
  | none => none
  | some (t,s,flip,k) =>
      if (i-t).val≤overlapLength k then
        some (A (DodecagonTheta.reindex s flip (i-t))) else none

def cycleSupport (A : Fin 12 → U) : Finset U := Finset.univ.image A

omit [DecidableEq U] in
theorem patternAssignment_eq_some_iff {A : Fin 12 → U} (hA : Injective A)
    (p : OverlapPattern) (i j : Fin 12) :
    patternAssignment A p i=some (A j) ↔ OverlapRel p i j := by
  cases p with
  | none => simp [patternAssignment,OverlapRel]
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    by_cases hi : (i-t).val≤overlapLength k
    · simp [patternAssignment,OverlapRel,hi,hA.eq_iff,eq_comm]
    · simp [patternAssignment,OverlapRel,hi]

theorem patternAssignment_recorded (A : Fin 12 → U) (p : OverlapPattern) :
    Recorded (cycleSupport A) (patternAssignment A p) := by
  intro i u hu
  cases p with
  | none => simp [patternAssignment] at hu
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    by_cases hi : (i-t).val≤overlapLength k
    · have he : A (DodecagonTheta.reindex s flip (i-t))=u := by
        simpa [patternAssignment,hi] using hu
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,he⟩
    · simp [patternAssignment,hi] at hu

/-- Exact oriented overlap data from the universal graph lemma gives the
semantic invariant used by the finite compatibility/merge checker. -/
theorem fits_of_overlapPattern {contact : Fin 12 → Option U} {A : Fin 12 → U}
    (hA : Injective A) (p : OverlapPattern)
    (hp : ∀ i j, contact i=some (A j) ↔ OverlapRel p i j) :
    Fits contact (cycleSupport A) (patternAssignment A p) := by
  refine ⟨patternAssignment_recorded A p,?_⟩
  intro i u hu
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
  exact (hp i j).trans (patternAssignment_eq_some_iff hA p i j).symm

#print axioms compatible_of_fits
#print axioms merge_fits
#print axioms fits_univ_eq
#print axioms fits_of_extends
#print axioms fits_of_overlapPattern
end Intervals
end FullTurnCertificate
