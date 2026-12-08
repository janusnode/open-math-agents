import RankInputs3
import PoolInputs3
import ParityCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw3NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw3PooledIds : List ℕ := unpackIds 37 5 0x6a142110e2108872681689a60e0000003147211e000000
theorem raw3_packed_checked :
    foldSetCompatible (cachedFoldLeaf raw3PooledWords raw3NextTargets rawPatch3.target.edges)
      (parityArcPrune (patchParityAnchor rawPatch3 rawPatch3_positive) raw3CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch3 rawPatch3_positive))
      (patchRootAssignment rawPatch3 rawPatch3_positive)
      (patchFaceFunctions rawPatch3 rawPatch3_positive) raw3PooledIds=some [] := by
  decide +kernel
theorem raw3_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch3.target.vertexCount rawPatch3.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw3NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch3 rawPatch3_positive
    raw3FastOracle raw3CompactLengthOracle
    raw3_fast_oracle_valid raw3_compact_length_summary
    raw3NextTargets raw3PooledWords raw3PooledIds raw3_pool_checked raw3_packed_checked f
#print axioms raw3_transition
end FullTurnCertificate
