import FullTurnRefinementTree

namespace FullTurnCertificate
open SimpleGraph Function

instance {n : ℕ} (S : Finset (Fin n)) (faces : List (RefinementFace n)) :
    Decidable (SupportPlanValid S faces) := by
  induction faces generalizing S with
  | nil => unfold SupportPlanValid; infer_instance
  | cons F rest ih =>
    unfold SupportPlanValid
    have : Decidable (SupportPlanValid F.nextSupport rest) := ih _
    infer_instance

theorem evidence_of_checked_refinementTree {n : ℕ} {α : Type*}
    (edges : List (ℕ × ℕ)) (targets : List NextTarget)
    (contact : Fin 12 → Option (Fin n))
    (leaf : PartialState (Fin n) → α → Option α)
    (hleaf : ∀ state input rest, leaf state input=some rest →
      LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets)
    (prune : PartialState (Fin n) → Bool)
    (hprune : ∀ S m, Fits contact S m → prune (S,m)=true)
    (faces : List (RefinementFace n))
    (hinj : ∀F∈faces, Injective F.face)
    (hpatterns : ∀F∈faces, ∃p : OverlapPattern,
      ∀i j, contact i=some (F.face j) ↔ OverlapRel p i j)
    (S : Finset (Fin n)) (hvalid : SupportPlanValid S faces)
    (tree : AssignmentTree n) (hm : Fits contact S tree.assignment)
    {input rest : α} (checked : checkRefinementTree leaf prune S faces tree input=some rest) :
    LeafEvidence (extensionEdges edges (cycleLabel contact)) targets := by
  induction faces generalizing S tree input rest with
  | nil =>
    have hS : S=Finset.univ := hvalid
    have hp := hprune S tree.assignment hm
    have hleafChecked : leaf (S,tree.assignment) input=some rest := by
      simpa only [checkRefinementTree,hp,↓reduceIte] using checked
    have hfull : contact=tree.assignment := fits_univ_eq (hS ▸ hm)
    have he := hleaf (S,tree.assignment) input rest hleafChecked
    simpa only [hfull] using he
  | cons F faces ih =>
    obtain ⟨hT,hS,hvalidRest⟩ := hvalid
    have hcheck : checkRefinementChildren prune S tree.assignment F
        (candidatePatterns F.face tree.assignment) tree.children=true := by
      by_contra hf
      simp [checkRefinementTree,hf] at checked
    have hfold : tree.children.foldlM (fun tail child =>
        checkRefinementTree leaf prune F.nextSupport faces child tail) input=some rest := by
      simpa only [checkRefinementTree,hcheck,↓reduceIte] using checked
    obtain ⟨p,hp⟩ := hpatterns F List.mem_cons_self
    have hA := hinj F List.mem_cons_self
    have hfit : Fits contact F.support (patternAssignment F.face p) := by
      rw [hT]
      exact fits_of_overlapPattern hA p hp
    have hc := compatible_of_fits hm hfit
    have hnext : Fits contact F.nextSupport
        (mergeAssignment tree.assignment (patternAssignment F.face p)) := by
      rw [hS]
      exact merge_fits hm hfit
    have hpass := hprune F.nextSupport _ hnext
    have hmem : p∈candidatePatterns F.face tree.assignment := by
      exact mem_anchoredOverlapPatterns hm F.face p hp allOverlapPatterns
        (mem_allOverlapPatterns p) (findPatternAnchor F.face tree.assignment)
    obtain ⟨child,hchild,he⟩ := child_of_checked_refinement prune S tree.assignment F
      hcheck hmem hc hpass
    have hchildFit : Fits contact F.nextSupport child.assignment := by
      rw [he]
      exact hnext
    obtain ⟨before,after,hchildCheck⟩ := success_of_foldlM_mem _ hfold hchild
    exact ih (fun B hB => hinj B (List.mem_cons_of_mem _ hB))
      (fun B hB => hpatterns B (List.mem_cons_of_mem _ hB))
      F.nextSupport hvalidRest child hchildFit hchildCheck

#print axioms evidence_of_checked_refinementTree
end FullTurnCertificate
