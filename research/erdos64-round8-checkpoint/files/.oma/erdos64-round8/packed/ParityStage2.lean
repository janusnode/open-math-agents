import RankInputs2
import PoolInputs2
import ParityCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw2NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw2PooledIds : List ℕ := unpackIds 37 5 0x6514211cd6108c4c781a824930000000388710a2000000
theorem raw2_packed_checked :
    foldSetCompatible (cachedFoldLeaf raw2PooledWords raw2NextTargets rawPatch2.target.edges)
      (parityArcPrune (patchParityAnchor rawPatch2 rawPatch2_positive) raw2CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch2 rawPatch2_positive))
      (patchRootAssignment rawPatch2 rawPatch2_positive)
      (patchFaceFunctions rawPatch2 rawPatch2_positive) raw2PooledIds=some [] := by
  decide +kernel
theorem raw2_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch2.target.vertexCount rawPatch2.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw2NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch2 rawPatch2_positive
    raw2FastOracle raw2CompactLengthOracle
    raw2_fast_oracle_valid raw2_compact_length_summary
    raw2NextTargets raw2PooledWords raw2PooledIds raw2_pool_checked raw2_packed_checked f
#print axioms raw2_transition
end FullTurnCertificate
