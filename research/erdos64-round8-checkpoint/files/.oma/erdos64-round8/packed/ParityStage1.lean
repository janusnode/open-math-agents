import RankInputs1
import PoolInputs1
import ParityCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw1NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw1PooledIds : List ℕ := unpackIds 37 5 0x751864085e31952c882022042e0000002c42415a000000
theorem raw1_packed_checked :
    foldSetCompatible (cachedFoldLeaf raw1PooledWords raw1NextTargets rawPatch1.target.edges)
      (parityArcPrune (patchParityAnchor rawPatch1 rawPatch1_positive) raw1CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch1 rawPatch1_positive))
      (patchRootAssignment rawPatch1 rawPatch1_positive)
      (patchFaceFunctions rawPatch1 rawPatch1_positive) raw1PooledIds=some [] := by
  decide +kernel
theorem raw1_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch1.target.vertexCount rawPatch1.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw1NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch1 rawPatch1_positive
    raw1FastOracle raw1CompactLengthOracle
    raw1_fast_oracle_valid raw1_compact_length_summary
    raw1NextTargets raw1PooledWords raw1PooledIds raw1_pool_checked raw1_packed_checked f
#print axioms raw1_transition
end FullTurnCertificate
