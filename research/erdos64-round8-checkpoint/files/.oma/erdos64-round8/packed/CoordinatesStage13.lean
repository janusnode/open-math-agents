import RankInputs13
import PoolInputs13
import CoordinatesCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw13NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw13PooledIds : List ℕ := unpackIds 92 6 0x45210425920914566101c68120a04e00d8935061895c82471cc30071a0482c138035e4521046d855b1456160a590328a0d008f81350619d5d57471cc5829a30cb2c34023df
theorem raw13_packed_checked :
    foldFastCoordinates (cachedFoldLeaf raw13PooledWords raw13NextTargets rawPatch13.target.edges)
      (literalArcPrune raw13CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch13 rawPatch13_positive))
      (patchRootAssignment rawPatch13 rawPatch13_positive)
      (patchFaceFunctions rawPatch13 rawPatch13_positive) raw13PooledIds=some [] := by
  decide +kernel
theorem raw13_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch13.target.vertexCount rawPatch13.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw13NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_coordsCached avoid cover rawPatch13 rawPatch13_positive
    raw13FastOracle raw13CompactLengthOracle
    raw13_fast_oracle_valid raw13_compact_length_summary
    raw13NextTargets raw13PooledWords raw13PooledIds raw13_pool_checked raw13_packed_checked f
#print axioms raw13_transition
end FullTurnCertificate
