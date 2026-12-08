import RankInputs12
import PoolInputs12
import ParityCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw12NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw12PooledIds : List ℕ := unpackIds 78 6 0x71044411b20515ba800482813403244931865881c775e00120b04d00c7e9411104894145ad508328a0cf08e8d24c61965071e05420cb2c33c23a1
theorem raw12_packed_checked :
    foldSetCompatible (cachedFoldLeaf raw12PooledWords raw12NextTargets rawPatch12.target.edges)
      (parityArcPrune (patchParityAnchor rawPatch12 rawPatch12_positive) raw12CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch12 rawPatch12_positive))
      (patchRootAssignment rawPatch12 rawPatch12_positive)
      (patchFaceFunctions rawPatch12 rawPatch12_positive) raw12PooledIds=some [] := by
  decide +kernel
theorem raw12_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch12.target.vertexCount rawPatch12.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw12NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch12 rawPatch12_positive
    raw12FastOracle raw12CompactLengthOracle
    raw12_fast_oracle_valid raw12_compact_length_summary
    raw12NextTargets raw12PooledWords raw12PooledIds raw12_pool_checked raw12_packed_checked f
#print axioms raw12_transition
end FullTurnCertificate
