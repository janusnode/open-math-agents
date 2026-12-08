import FullTurnHybridRefinement
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast

def literalArcRows : List (Fin 12 × List (Fin 12 × ℕ)) := [(0,[(1,1),(2,2),(3,3),(4,4),(5,5),(6,6)]),(1,[(2,1),(3,2),(4,3),(5,4),(6,5),(7,6)]),(2,[(3,1),(4,2),(5,3),(6,4),(7,5),(8,6)]),(3,[(4,1),(5,2),(6,3),(7,4),(8,5),(9,6)]),(4,[(5,1),(6,2),(7,3),(8,4),(9,5),(10,6)]),(5,[(6,1),(7,2),(8,3),(9,4),(10,5),(11,6)]),(6,[(7,1),(8,2),(9,3),(10,4),(11,5),(0,6)]),(7,[(8,1),(9,2),(10,3),(11,4),(0,5),(1,6)]),(8,[(9,1),(10,2),(11,3),(0,4),(1,5),(2,6)]),(9,[(10,1),(11,2),(0,3),(1,4),(2,5),(3,6)]),(10,[(11,1),(0,2),(1,3),(2,4),(3,5),(4,6)]),(11,[(0,1),(1,2),(2,3),(3,4),(4,5),(5,6)])]

def literalArcPrune {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (state : PartialState U) : Bool :=
  literalArcRows.all (fun row => match state.2 row.1 with
    | none => true
    | some u => row.2.all (fun entry =>
      match state.2 entry.1 with
      | none => true
      | some v => match lengths u v with
        | none => true
        | some length => if length+entry.2<12 then decide (length=entry.2) else true))

theorem literalArcPrune_of_lengthPruneBool {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (S : Finset U) (m : Fin 12 → Option U)
    (h : lengthPruneBool lengths m=true) : literalArcPrune lengths (S,m)=true := by
  have hvalid : ∀ row∈literalArcRows, ∀ entry∈row.2,
      (entry.1-row.1).val=entry.2 ∧ entry.2≤6 := by decide
  unfold literalArcPrune
  dsimp only
  apply List.all_eq_true.mpr
  intro row hrow
  cases hu : m row.1 with
  | none => rfl
  | some u =>
    apply List.all_eq_true.mpr
    intro entry hentry
    obtain ⟨hd,hle⟩ := hvalid row hrow entry hentry
    have hp := List.all_eq_true.mp ((List.all_eq_true.mp h) row.1 (by simp)) entry.1 (by simp)
    cases hv : m entry.1 with
    | none => rfl
    | some v =>
      cases hl : lengths u v with
      | none => simp only [hl]
      | some length =>
        by_cases hs : length+entry.2<12
        · simp only [hl,if_pos hs,decide_eq_true_eq]
          simpa only [lengthPairBool,hu,hv,hd,if_pos hle,hl,if_pos hs,decide_eq_true_eq] using hp
        · simp only [hl,if_neg hs]

theorem literalArcPrune_sound {U V : Type*} [DecidableEq U]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (S : Finset U) (m : Fin 12 → Option U)
    (hm : Fits contact S m) : literalArcPrune lengths (S,m)=true :=
  literalArcPrune_of_lengthPruneBool lengths S m
    (lengthPruneBool_of_metricPruneBool oracle lengths hl m
      (metricPruneBool_sound hmin oracle ho f E hc hm))

theorem rawPatch_transition_of_literalArcFolded {V : Type*} [Fintype V]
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
    (checked : foldEnumeration leaf (literalArcPrune lengths)
      (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp)
      (patchFaceFunctions p hp) input=some rest)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm,hpatterns,_⟩ := rawPatch_extend_at_turn avoid.degree avoid.girth
    avoid.no16 avoid.noTheta3 avoid.noTheta5 cover p hp f
  have hmem := enumerateContacts_complete contact (literalArcPrune lengths)
    (fun S m hfit => literalArcPrune_sound avoid.girth oracle ho lengths hl f E hc S m hfit)
    (patchFaceFunctions p hp) (patchFaceFunctions_injective p hp) hpatterns
    (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp) hm
    (patchFaceFunctions_cover p hp)
  have hfold : foldStates leaf
      (enumerateStates (literalArcPrune lengths) (assignmentSupport (patchRootAssignment p hp))
        (patchRootAssignment p hp) (patchFaceFunctions p hp)) input=some rest := by
    simpa only [foldEnumeration_eq] using checked
  have he := evidence_of_foldStates_mem hleaf hfold hmem
  obtain ⟨R⟩ := extension_edge_realization p.target.edges hp.2.1 f E hc
  exact next_of_leafEvidence R avoid he

theorem rawPatch_transition_of_literalArcEvidence {V : Type*} [Fintype V]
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
    (hcert : RefinementEvidence p.target.edges targets (literalArcPrune lengths) S faces tree)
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
    (fun S m hfit => literalArcPrune_sound avoid.girth oracle ho lengths hl f E hc S m hfit)
    hinj hpatterns' hvalid hm'
  obtain ⟨R⟩ := extension_edge_realization p.target.edges hp.2.1 f E hc
  exact next_of_leafEvidence R avoid he

#print axioms literalArcPrune_sound
#print axioms rawPatch_transition_of_literalArcFolded
#print axioms rawPatch_transition_of_literalArcEvidence
end FullTurnCertificate
