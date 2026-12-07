import FullTurnRefinementSound
import FullTurnLengthCertificate

/-! Each opaque subtree proof supplies evidence for every admissible fitting
contact. Larger certificates combine these proofs at independently checked
ordered branch boundaries, without re-evaluating a monolithic decision. -/
namespace FullTurnCertificate
open SimpleGraph Function

def RefinementEvidence {n : ℕ} (edges : List (ℕ × ℕ)) (targets : List NextTarget)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (faces : List (RefinementFace n)) (tree : AssignmentTree n) : Prop :=
  ∀contact : Fin 12 → Option (Fin n),
    (∀S m,Fits contact S m → prune (S,m)=true) →
    (∀F∈faces,Injective F.face) →
    (∀F∈faces,∃p : OverlapPattern,∀i j,contact i=some (F.face j) ↔ OverlapRel p i j) →
    SupportPlanValid S faces → Fits contact S tree.assignment →
    LeafEvidence (extensionEdges edges (cycleLabel contact)) targets

theorem refinementEvidence_checked {n : ℕ} {α : Type*}
    (edges : List (ℕ × ℕ)) (targets : List NextTarget)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (faces : List (RefinementFace n)) (tree : AssignmentTree n)
    (leaf : PartialState (Fin n) → α → Option α)
    (hleaf : ∀state input rest,leaf state input=some rest →
      LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets)
    (input rest : α)
    (checked : checkRefinementTree leaf prune S faces tree input=some rest) :
    RefinementEvidence edges targets prune S faces tree := by
  intro contact hprune hinj hpatterns hvalid hm
  exact evidence_of_checked_refinementTree edges targets contact leaf hleaf prune hprune
    faces hinj hpatterns S hvalid tree hm checked

theorem refinementEvidence_leaf {n : ℕ} (edges : List (ℕ × ℕ))
    (targets : List NextTarget) (prune : PartialState (Fin n) → Bool)
    (S : Finset (Fin n)) (tree : AssignmentTree n) (code : List Char)
    (h : checkLeaf targets (extensionEdges edges (cycleLabel tree.assignment)) code=some []) :
    RefinementEvidence edges targets prune S [] tree := by
  intro contact _ _ _ hvalid hm
  have hS : S=Finset.univ := hvalid
  have hfull : contact=tree.assignment := fits_univ_eq (hS ▸ hm)
  have he := leafEvidence_of_checked h
  simpa only [hfull] using he

theorem refinementEvidence_node {n : ℕ} (edges : List (ℕ × ℕ))
    (targets : List NextTarget) (prune : PartialState (Fin n) → Bool)
    (S : Finset (Fin n)) (F : RefinementFace n) (rest : List (RefinementFace n))
    (tree : AssignmentTree n)
    (hnode : checkRefinementChildren prune S tree.assignment F
      (candidatePatterns F.face tree.assignment) tree.children=true)
    (hchildren : ∀child∈tree.children,
      RefinementEvidence edges targets prune F.nextSupport rest child) :
    RefinementEvidence edges targets prune S (F::rest) tree := by
  intro contact hprune hinj hpatterns hvalid hm
  obtain ⟨hT,hS,hvalidRest⟩ := hvalid
  obtain ⟨p,hp⟩ := hpatterns F List.mem_cons_self
  have hfit : Fits contact F.support (patternAssignment F.face p) := by
    rw [hT]
    exact fits_of_overlapPattern (hinj F List.mem_cons_self) p hp
  have hc := compatible_of_fits hm hfit
  have hnext : Fits contact F.nextSupport
      (mergeAssignment tree.assignment (patternAssignment F.face p)) := by
    rw [hS]
    exact merge_fits hm hfit
  have hmem : p∈candidatePatterns F.face tree.assignment :=
    mem_anchoredOverlapPatterns hm F.face p hp allOverlapPatterns
      (mem_allOverlapPatterns p) (findPatternAnchor F.face tree.assignment)
  obtain ⟨child,hchild,he⟩ := child_of_checked_refinement prune S tree.assignment F
    hnode hmem hc (hprune F.nextSupport _ hnext)
  have hm' : Fits contact F.nextSupport child.assignment := by rw [he]; exact hnext
  exact hchildren child hchild contact hprune
    (fun B hB => hinj B (List.mem_cons_of_mem _ hB))
    (fun B hB => hpatterns B (List.mem_cons_of_mem _ hB)) hvalidRest hm'

theorem rawPatch_transition_of_lengthEvidence {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (neighbors : Fin p.target.vertexCount → Finset (Fin p.target.vertexCount))
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (hn : neighborHintsValid (natEdgeGraph p.target.vertexCount p.target.edges) neighbors)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths) (targets : List NextTarget)
    (S : Finset (Fin p.target.vertexCount)) (faces : List (RefinementFace p.target.vertexCount))
    (tree : AssignmentTree p.target.vertexCount)
    (hS : S=assignmentSupport (patchRootAssignment p hp))
    (hroot : tree.assignment=patchRootAssignment p hp)
    (hvalid : SupportPlanValid S faces)
    (hfaces : faces.map RefinementFace.face=patchFaceFunctions p hp)
    (hcert : RefinementEvidence p.target.edges targets (lengthDegreePrune neighbors lengths) S faces tree)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm,hpatterns,_⟩ := rawPatch_extend_at_turn avoid.degree avoid.girth
    avoid.no16 avoid.noTheta3 avoid.noTheta5 cover p hp f
  have hm' : Fits contact S tree.assignment := by rw [hS,hroot]; exact hm
  have hinj : ∀F∈faces,Injective F.face := by
    intro F hF
    apply patchFaceFunctions_injective p hp
    rw [←hfaces]
    exact List.mem_map.mpr ⟨F,hF,rfl⟩
  have hpatterns' : ∀F∈faces,∃pattern : OverlapPattern,
      ∀i j,contact i=some (F.face j) ↔ OverlapRel pattern i j := by
    intro F hF
    apply hpatterns F.face
    rw [←hfaces]
    exact List.mem_map.mpr ⟨F,hF,rfl⟩
  have he := hcert contact
    (fun S m hfit => lengthDegreePrune_sound avoid.degree avoid.girth
      neighbors hn oracle ho lengths hl f E hc S m hfit)
    hinj hpatterns' hvalid hm'
  obtain ⟨R⟩ := extension_edge_realization p.target.edges hp.2.1 f E hc
  exact next_of_leafEvidence R avoid he

#print axioms refinementEvidence_checked
#print axioms refinementEvidence_node
#print axioms rawPatch_transition_of_lengthEvidence
end FullTurnCertificate
