import RankInputs0
import PoolInputs0
import ParityCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw0NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw0PooledIds : List ℕ := unpackIds 37 5 0x659483085845450d982421843000000038423a5e000000
theorem raw0_packed_checked :
    foldSetCompatible (cachedFoldLeaf raw0PooledWords raw0NextTargets rawPatch0.target.edges)
      (parityArcPrune (patchParityAnchor rawPatch0 rawPatch0_positive) raw0CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch0 rawPatch0_positive))
      (patchRootAssignment rawPatch0 rawPatch0_positive)
      (patchFaceFunctions rawPatch0 rawPatch0_positive) raw0PooledIds=some [] := by
  decide +kernel
theorem raw0_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch0.target.vertexCount rawPatch0.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw0NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch0 rawPatch0_positive
    raw0FastOracle raw0CompactLengthOracle
    raw0_fast_oracle_valid raw0_compact_length_summary
    raw0NextTargets raw0PooledWords raw0PooledIds raw0_pool_checked raw0_packed_checked f
#print axioms raw0_transition
end FullTurnCertificate
