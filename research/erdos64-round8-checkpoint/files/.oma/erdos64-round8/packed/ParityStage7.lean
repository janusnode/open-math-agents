import RankInputs7
import PoolInputs7
import ParityCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw7NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw7PooledIds : List ℕ := unpackIds 4 2 0xc9
theorem raw7_packed_checked :
    foldSetCompatible (cachedFoldLeaf raw7PooledWords raw7NextTargets rawPatch7.target.edges)
      (parityArcPrune (patchParityAnchor rawPatch7 rawPatch7_positive) raw7CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch7 rawPatch7_positive))
      (patchRootAssignment rawPatch7 rawPatch7_positive)
      (patchFaceFunctions rawPatch7 rawPatch7_positive) raw7PooledIds=some [] := by
  decide +kernel
theorem raw7_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch7.target.vertexCount rawPatch7.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw7NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch7 rawPatch7_positive
    raw7FastOracle raw7CompactLengthOracle
    raw7_fast_oracle_valid raw7_compact_length_summary
    raw7NextTargets raw7PooledWords raw7PooledIds raw7_pool_checked raw7_packed_checked f
#print axioms raw7_transition
end FullTurnCertificate
