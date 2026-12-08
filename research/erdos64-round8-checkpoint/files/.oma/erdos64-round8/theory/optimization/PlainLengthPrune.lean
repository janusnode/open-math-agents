import FullTurnHybridRefinement
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast

def plainLengthPrune {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (state : PartialState U) : Bool :=
  lengthPruneBool lengths state.2

theorem plainLengthPrune_of_lengthPruneBool {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (S : Finset U) (m : Fin 12 → Option U)
    (h : lengthPruneBool lengths m=true) : plainLengthPrune lengths (S,m)=true := h

theorem plainLengthPrune_sound {U V : Type*} [DecidableEq U]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (S : Finset U) (m : Fin 12 → Option U)
    (hm : Fits contact S m) : plainLengthPrune lengths (S,m)=true :=
  plainLengthPrune_of_lengthPruneBool lengths S m
    (lengthPruneBool_of_metricPruneBool oracle lengths hl m
      (metricPruneBool_sound hmin oracle ho f E hc hm))

theorem rawPatch_transition_of_plainLengthFolded {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths) (targets : List NextTarget) {α : Type*}
    (leaf : PartialState (Fin p.target.vertexCount) → α → Option α)
    (hleaf : ∀ state input rest, leaf state input=some rest →
      LeafEvidence (extensionEdges p.target.edges (cycleLabel state.2)) targets)
    (input rest : α)
    (checked : foldEnumeration leaf (plainLengthPrune lengths)
      (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp)
      (patchFaceFunctions p hp) input=some rest)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm,hpatterns,_⟩ := rawPatch_extend_at_turn avoid.degree avoid.girth
    avoid.no16 avoid.noTheta3 avoid.noTheta5 cover p hp f
  have hmem := enumerateContacts_complete contact (plainLengthPrune lengths)
    (fun S m hfit => plainLengthPrune_sound avoid.girth oracle ho lengths hl f E hc S m hfit)
    (patchFaceFunctions p hp) (patchFaceFunctions_injective p hp) hpatterns
    (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp) hm
    (patchFaceFunctions_cover p hp)
  have hfold : foldStates leaf
      (enumerateStates (plainLengthPrune lengths) (assignmentSupport (patchRootAssignment p hp))
        (patchRootAssignment p hp) (patchFaceFunctions p hp)) input=some rest := by
    simpa only [foldEnumeration_eq] using checked
  have he := evidence_of_foldStates_mem hleaf hfold hmem
  obtain ⟨R⟩ := extension_edge_realization p.target.edges hp.2.1 f E hc
  exact next_of_leafEvidence R avoid he

theorem rawPatch_transition_of_plainLengthEvidence {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths) (targets : List NextTarget)
    (S : Finset (Fin p.target.vertexCount)) (faces : List (RefinementFace p.target.vertexCount))
    (tree : AssignmentTree p.target.vertexCount)
    (hS : S=assignmentSupport (patchRootAssignment p hp))
    (hroot : tree.assignment=patchRootAssignment p hp)
    (hvalid : SupportPlanValid S faces)
    (hfaces : faces.map RefinementFace.face=patchFaceFunctions p hp)
    (hcert : RefinementEvidence p.target.edges targets (plainLengthPrune lengths) S faces tree)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm,hpatterns,_⟩ := rawPatch_extend_at_turn avoid.degree avoid.girth
    avoid.no16 avoid.noTheta3 avoid.noTheta5 cover p hp f
  have hm' : Fits contact S tree.assignment := by rw [hS,hroot]; exact hm
  have hinj : ∀ F∈faces, Injective F.face := by
    intro F hF
    apply patchFaceFunctions_injective p hp
    rw [←hfaces]
    exact List.mem_map.mpr ⟨F,hF,rfl⟩
  have hpatterns' : ∀ F∈faces, ∃ pattern : OverlapPattern,
      ∀ i j, contact i=some (F.face j) ↔ OverlapRel pattern i j := by
    intro F hF
    apply hpatterns F.face
    rw [←hfaces]
    exact List.mem_map.mpr ⟨F,hF,rfl⟩
  have he := hcert contact
    (fun S m hfit => plainLengthPrune_sound avoid.girth oracle ho lengths hl f E hc S m hfit)
    hinj hpatterns' hvalid hm'
  obtain ⟨R⟩ := extension_edge_realization p.target.edges hp.2.1 f E hc
  exact next_of_leafEvidence R avoid he

#print axioms plainLengthPrune_sound
#print axioms rawPatch_transition_of_plainLengthFolded
#print axioms rawPatch_transition_of_plainLengthEvidence
end FullTurnCertificate
