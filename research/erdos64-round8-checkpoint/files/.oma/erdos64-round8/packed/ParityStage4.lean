import RankInputs4
import PoolInputs4
import ParityCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw4NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw4PooledIds : List ℕ := unpackIds 10 4 0x1345270680
theorem raw4_packed_checked :
    foldSetCompatible (cachedFoldLeaf raw4PooledWords raw4NextTargets rawPatch4.target.edges)
      (parityArcPrune (patchParityAnchor rawPatch4 rawPatch4_positive) raw4CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch4 rawPatch4_positive))
      (patchRootAssignment rawPatch4 rawPatch4_positive)
      (patchFaceFunctions rawPatch4 rawPatch4_positive) raw4PooledIds=some [] := by
  decide +kernel
theorem raw4_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch4.target.vertexCount rawPatch4.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw4NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch4 rawPatch4_positive
    raw4FastOracle raw4CompactLengthOracle
    raw4_fast_oracle_valid raw4_compact_length_summary
    raw4NextTargets raw4PooledWords raw4PooledIds raw4_pool_checked raw4_packed_checked f
#print axioms raw4_transition
end FullTurnCertificate
