import FullTurnHybridRefinement
namespace FullTurnCertificate
open SimpleGraph Function
theorem rawPatch_transition_of_lengthEvidence_expanded {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (degree : ∀v,G.degree v≤3)
    (girth : ∀v (walk : G.Walk v v),walk.IsCycle → 12≤walk.length)
    (bipartite : G.IsBipartite)
    (no16 : ¬cycleGraph 16 ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (noTheta3 : ¬DodecagonTheta.CleanTheta G 3)
    (noTheta5 : ¬DodecagonTheta.CleanTheta G 5)
    (cover : ∀x v y,G.Adj x v → G.Adj v y → x≠y →
      ∃E : (cycleGraph 12).Copy G,E 0=x ∧ E 1=v ∧ E 2=y)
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
  exact rawPatch_transition_of_lengthEvidence
    ⟨degree,girth,bipartite,no16,no32,noTheta3,noTheta5⟩ cover p hp neighbors oracle lengths
    hn ho hl targets S faces tree hS hroot hvalid hfaces hcert f

#print AvoidsWitnesses
#print FullTurnCoverage
#print LengthSummaryValid
#print SupportPlanValid
#print RefinementEvidence
set_option pp.explicit true in
#check @rawPatch_transition_of_lengthEvidence_expanded
#print axioms rawPatch_transition_of_lengthEvidence_expanded
end FullTurnCertificate
