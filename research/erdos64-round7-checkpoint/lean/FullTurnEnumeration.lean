import FullTurnPatternMerge
import FullTurnRootedPatterns

/-! A complete finite-pattern enumerator with a proved semantic invariant.
The pruning predicate is explicit and must preserve every actual fitting state.
No closed Boolean result is used to assume universal graph completeness. -/

namespace FullTurnCertificate
open Function

section Enumeration
variable {U : Type*} [Fintype U] [DecidableEq U]

abbrev PartialState (U : Type*) := Finset U × (Fin 12 → Option U)

def allOverlapPatterns : List OverlapPattern := none ::
  (List.finRange 12).flatMap (fun t =>
    (List.finRange 12).flatMap (fun s =>
      [false,true].flatMap (fun flip =>
        (List.finRange 3).map (fun k => some (t,s,flip,k)))))

theorem mem_allOverlapPatterns (p : OverlapPattern) : p∈allOverlapPatterns := by
  cases p with
  | none => exact List.mem_cons_self
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨t,by simp,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨s,by simp,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨flip,by cases flip <;> simp,?_⟩
    exact List.mem_map.mpr ⟨k,by simp,rfl⟩

def findPatternAnchor (A : Fin 12 → U) (m : Fin 12 → Option U) :
    Option (Fin 12 × Fin 12) :=
  ((List.finRange 12).flatMap (fun i => (List.finRange 12).map (fun j => (i,j)))).find?
    (fun ij => decide (m ij.1=some (A ij.2)))

def candidatePatterns (A : Fin 12 → U) (m : Fin 12 → Option U) : List OverlapPattern :=
  anchoredOverlapPatterns allOverlapPatterns A m (findPatternAnchor A m)

def supportAfter (S : Finset U) : List (Fin 12 → U) → Finset U
  | [] => S
  | A::rest => supportAfter (S∪cycleSupport A) rest

def enumerateStates (prune : PartialState U → Bool) (S : Finset U)
    (m : Fin 12 → Option U) : List (Fin 12 → U) → List (PartialState U)
  | [] => if prune (S,m) then [(S,m)] else []
  | A::rest => (candidatePatterns A m).flatMap (fun p =>
      let n := patternAssignment A p
      if Compatible S m (cycleSupport A) n then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m n
        if prune (nextS,nextM) then enumerateStates prune nextS nextM rest else []
      else [])

omit [Fintype U] in
/-- Each actual contact record survives EVERY verified merge and sound
partial prune.  The output support is the union of all processed supports. -/
theorem enumerateStates_complete (contact : Fin 12 → Option U)
    (prune : PartialState U → Bool)
    (hprune : ∀ S m, Fits contact S m → prune (S,m)=true)
    (faces : List (Fin 12 → U))
    (hinj : ∀ A∈faces, Injective A)
    (hpatterns : ∀ A∈faces, ∃ p : OverlapPattern, ∀ i j,
      contact i=some (A j) ↔ OverlapRel p i j)
    (S : Finset U) (m : Fin 12 → Option U) (hm : Fits contact S m) :
    ∃ result : Fin 12 → Option U,
      (supportAfter S faces,result)∈enumerateStates prune S m faces ∧
      Fits contact (supportAfter S faces) result := by
  induction faces generalizing S m with
  | nil =>
    refine ⟨m,?_,hm⟩
    simp only [supportAfter,enumerateStates,hprune S m hm,↓reduceIte,
      List.mem_singleton]
  | cons A rest ih =>
    obtain ⟨p,hp⟩ := hpatterns A List.mem_cons_self
    have hA : Injective A := hinj A List.mem_cons_self
    have hn := fits_of_overlapPattern hA p hp
    have hcompat := compatible_of_fits hm hn
    have hnext := merge_fits hm hn
    obtain ⟨result,hmem,hfits⟩ := ih
      (fun B hB => hinj B (List.mem_cons_of_mem A hB))
      (fun B hB => hpatterns B (List.mem_cons_of_mem A hB))
      (S∪cycleSupport A) (mergeAssignment m (patternAssignment A p)) hnext
    refine ⟨result,?_,hfits⟩
    rw [enumerateStates]
    apply List.mem_flatMap.mpr
    refine ⟨p,mem_anchoredOverlapPatterns hm A p hp allOverlapPatterns
      (mem_allOverlapPatterns p) (findPatternAnchor A m),?_⟩
    change (supportAfter S (A::rest),result)∈
      (if Compatible S m (cycleSupport A) (patternAssignment A p) then
        if prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p)) then
          enumerateStates prune (S∪cycleSupport A) (mergeAssignment m (patternAssignment A p)) rest
        else []
      else [])
    rw [if_pos hcompat]
    simp only [hprune _ _ hnext,↓reduceIte]
    exact hmem

/-- When the old supports cover every label, the enumerator outputs the
actual COMPLETE contact map, including every genuinely fresh position. -/
theorem enumerateContacts_complete (contact : Fin 12 → Option U)
    (prune : PartialState U → Bool)
    (hprune : ∀ S m, Fits contact S m → prune (S,m)=true)
    (faces : List (Fin 12 → U))
    (hinj : ∀ A∈faces, Injective A)
    (hpatterns : ∀ A∈faces, ∃ p : OverlapPattern, ∀ i j,
      contact i=some (A j) ↔ OverlapRel p i j)
    (S : Finset U) (m : Fin 12 → Option U) (hm : Fits contact S m)
    (hcover : supportAfter S faces=Finset.univ) :
    (Finset.univ,contact)∈enumerateStates prune S m faces := by
  obtain ⟨result,hmem,hfits⟩ :=
    enumerateStates_complete contact prune hprune faces hinj hpatterns S m hm
  rw [hcover] at hmem hfits
  have heq : contact=result := fits_univ_eq hfits
  rwa [←heq] at hmem

/-- A fully unconditional baseline enumerator is already complete.  Faster
pruned instances must discharge the explicit `hprune` premise above. -/
theorem unpruned_enumeration_complete (contact : Fin 12 → Option U)
    (faces : List (Fin 12 → U))
    (hinj : ∀ A∈faces, Injective A)
    (hpatterns : ∀ A∈faces, ∃ p : OverlapPattern, ∀ i j,
      contact i=some (A j) ↔ OverlapRel p i j)
    (S : Finset U) (m : Fin 12 → Option U) (hm : Fits contact S m)
    (hcover : supportAfter S faces=Finset.univ) :
    (Finset.univ,contact)∈enumerateStates (fun _ => true) S m faces :=
  enumerateContacts_complete contact (fun _ => true) (fun _ _ _ => rfl)
    faces hinj hpatterns S m hm hcover

#print axioms enumerateStates_complete
#print axioms enumerateContacts_complete
#print axioms unpruned_enumeration_complete
end Enumeration
end FullTurnCertificate
