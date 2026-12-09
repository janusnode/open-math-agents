import OddGraphEnumeration
import OddMatchingPhase
/-!
Filtering the complete odd-overlap enumeration by any separately proved
necessary pattern callback. Matching-phase filtering is derived from actual
canonical matching data, not inserted as a search assumption.
-/
namespace OddContact
open SimpleGraph Function

section Filtered
variable {U : Type*} [Fintype U] [DecidableEq U]

def enumerateFilteredStates
    (allow : (Fin 12 → U) → OverlapPattern → Bool)
    (prune : PartialState U → Bool) (S : Finset U)
    (m : Fin 12 → Option U) : List (Fin 12 → U) → List (PartialState U)
  | [] => if prune (S,m) then [(S,m)] else []
  | A::rest => ((candidatePatterns A m).filter (allow A)).flatMap (fun p =>
      let n := patternAssignment A p
      if Compatible S m (cycleSupport A) n then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m n
        if prune (nextS,nextM) then enumerateFilteredStates allow prune nextS nextM rest else []
      else [])

omit [Fintype U] in
theorem enumerateFilteredStates_complete (contact : Fin 12 → Option U)
    (allow : (Fin 12 → U) → OverlapPattern → Bool)
    (prune : PartialState U → Bool)
    (hprune : ∀ S m, Fits contact S m → prune (S,m)=true)
    (faces : List (Fin 12 → U)) (hinj : ∀ A∈faces, Injective A)
    (hpatterns : ∀ A∈faces, ∃ p : OverlapPattern,
      (∀ i j, contact i=some (A j) ↔ OverlapRel p i j) ∧ allow A p=true)
    (S : Finset U) (m : Fin 12 → Option U) (hm : Fits contact S m) :
    ∃ result : Fin 12 → Option U,
      (supportAfter S faces,result)∈enumerateFilteredStates allow prune S m faces ∧
      Fits contact (supportAfter S faces) result := by
  induction faces generalizing S m with
  | nil =>
    refine ⟨m,?_,hm⟩
    simp only [supportAfter,enumerateFilteredStates,hprune S m hm,↓reduceIte,List.mem_singleton]
  | cons A rest ih =>
    obtain ⟨p,hp,hallow⟩ := hpatterns A List.mem_cons_self
    have hA : Injective A := hinj A List.mem_cons_self
    have hn := fits_of_overlapPattern hA p hp
    have hcompat := compatible_of_fits hm hn
    have hnext := merge_fits hm hn
    obtain ⟨result,hmem,hfits⟩ := ih
      (fun B hB => hinj B (List.mem_cons_of_mem A hB))
      (fun B hB => hpatterns B (List.mem_cons_of_mem A hB))
      (S∪cycleSupport A) (mergeAssignment m (patternAssignment A p)) hnext
    refine ⟨result,?_,hfits⟩
    rw [enumerateFilteredStates]
    apply List.mem_flatMap.mpr
    refine ⟨p,List.mem_filter.mpr ⟨mem_anchoredOverlapPatterns hm A p hp allOverlapPatterns
      (mem_allOverlapPatterns p) (findPatternAnchor A m),hallow⟩,?_⟩
    change (supportAfter S (A::rest),result)∈
      (if Compatible S m (cycleSupport A) (patternAssignment A p) then
        if prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p)) then
          enumerateFilteredStates allow prune (S∪cycleSupport A)
            (mergeAssignment m (patternAssignment A p)) rest
        else [] else [])
    rw [if_pos hcompat]
    simp only [hprune _ _ hnext,↓reduceIte]
    exact hmem

theorem enumerateFilteredContacts_complete (contact : Fin 12 → Option U)
    (allow : (Fin 12 → U) → OverlapPattern → Bool)
    (prune : PartialState U → Bool)
    (hprune : ∀ S m, Fits contact S m → prune (S,m)=true)
    (faces : List (Fin 12 → U)) (hinj : ∀ A∈faces, Injective A)
    (hpatterns : ∀ A∈faces, ∃ p : OverlapPattern,
      (∀ i j, contact i=some (A j) ↔ OverlapRel p i j) ∧ allow A p=true)
    (S : Finset U) (m : Fin 12 → Option U) (hm : Fits contact S m)
    (hcover : supportAfter S faces=Finset.univ) :
    (Finset.univ,contact)∈enumerateFilteredStates allow prune S m faces := by
  obtain ⟨result,hmem,hfits⟩ :=
    enumerateFilteredStates_complete contact allow prune hprune faces hinj hpatterns S m hm
  rw [hcover] at hmem hfits
  have heq : contact=result := fits_univ_eq hfits
  rwa [←heq] at hmem
end Filtered

/-- Actual matching data justify the face-specific phase callback. -/
lemma actual_faces_phasedPatterns {U V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v ≤ 3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (hE : ThetaThreeMatching.mate hm (E 0)=E 1)
    (faces : List ((cycleGraph 12).Copy H))
    (hnew : ∀ A∈faces, Set.range E ≠ Set.range (f.comp A))
    (phase : (Fin 12 → U) → Fin 2)
    (hphase : ∀ A∈faces, ∀ i : Fin 12,
      ThetaThreeMatching.mate hm (f (A i))=f (A (i+1)) ↔
        i.val%2=(phase (fun j => A j)).val)
    {contact : Fin 12 → Option U} (hc : ExactContacts f E contact) :
    ∀ A∈faceFunctions faces, ∃ p : OverlapPattern,
      (∀ i j, contact i=some (A j) ↔ OverlapRel p i j) ∧
      patternMatePhase (phase A) p=true := by
  intro A hA
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hA
  obtain ⟨p,hp⟩ := oriented_overlap_exists hdeg hmin hm hvt E (f.comp B) (hnew B hB)
  refine ⟨p,?_,?_⟩
  · intro i j
    exact (hc i (B j)).trans (hp i j)
  · exact patternMatePhase_required hm hvt hmin E (f.comp B)
      (phase (fun j => B j)) hE (hphase B hB) p hp

/-- Complete actual-G phase-filtered enumeration; any further state pruning
still needs its own graph-necessary proof. -/
theorem actual_contacts_phased {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v ≤ 3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (hE : ThetaThreeMatching.mate hm (E 0)=E 1)
    (faces : List ((cycleGraph 12).Copy H))
    (hnew : ∀ A∈faces, Set.range E ≠ Set.range (f.comp A))
    (phase : (Fin 12 → U) → Fin 2)
    (hphase : ∀ A∈faces, ∀ i : Fin 12,
      ThetaThreeMatching.mate hm (f (A i))=f (A (i+1)) ↔
        i.val%2=(phase (fun j => A j)).val)
    (S : Finset U) (m : Fin 12 → Option U) (hroot : RootExact f E S m)
    (hcover : supportAfter S (faceFunctions faces)=Finset.univ)
    (prune : PartialState U → Bool)
    (hprune : ∀ contact, ExactContacts f E contact →
      ∀ T a, Fits contact T a → prune (T,a)=true) :
    ∃ contact : Fin 12 → Option U,
      ExactContacts f E contact ∧ Fits contact S m ∧
      (Finset.univ,contact)∈enumerateFilteredStates
        (fun A => patternMatePhase (phase A)) prune S m (faceFunctions faces) := by
  obtain ⟨contact,hc⟩ := exists_exactContacts f.injective E
  have hfit := rootExact_fits hc hroot
  refine ⟨contact,hc,hfit,?_⟩
  exact enumerateFilteredContacts_complete contact (fun A => patternMatePhase (phase A))
    prune (hprune contact hc) (faceFunctions faces) (faceFunctions_injective faces)
    (actual_faces_phasedPatterns hm hdeg hvt hmin f E hE faces hnew phase hphase hc)
    S m hfit hcover

#print axioms enumerateFilteredContacts_complete
#print axioms actual_contacts_phased
end OddContact
