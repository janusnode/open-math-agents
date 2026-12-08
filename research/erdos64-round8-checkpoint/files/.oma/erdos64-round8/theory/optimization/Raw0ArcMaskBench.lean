import CachedStage0
import SupportBitsCompatible
import ArcLengthMask
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem raw0_arc_mask_checked :
    foldSetCompatible
      (cachedFoldLeaf raw0PooledWords raw0NextTargets rawPatch0.target.edges)
      (maskedLiteralArcPrune raw0CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch0 rawPatch0_positive))
      (patchRootAssignment rawPatch0 rawPatch0_positive)
      (patchFaceFunctions rawPatch0 rawPatch0_positive) raw0PooledIds=some [] := by
  decide +kernel

theorem raw0_arc_mask_transition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch0.target.vertexCount rawPatch0.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw0NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_cachedWord avoid cover rawPatch0 rawPatch0_positive
    raw0FastOracle raw0CompactLengthOracle raw0_fast_oracle_valid raw0_compact_length_summary
    raw0NextTargets raw0PooledWords raw0PooledIds raw0_pool_checked (by
      rw [←foldSetCompatible_eq]
      with_unfolding_all
        rw [←maskedLiteralArcPrune_eq]
        exact raw0_arc_mask_checked) f
#print axioms raw0_arc_mask_checked
#print axioms raw0_arc_mask_transition
end FullTurnCertificate
