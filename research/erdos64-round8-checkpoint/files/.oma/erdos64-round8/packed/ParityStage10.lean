import RankInputs10
import PoolInputs10
import ParityCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw10NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw10PooledIds : List ℕ := unpackIds 149 6 0x23add75ca4aa8a9624d8041b89145b100c724e1da0d5bd46420a82461ad4031c94076835703c03c07003c0280900280980cc05d2c5360104b44514bdc420e3886c45b40000000000000000000000000000174b25190822d11862f610846721b116d40000000000000000000000000000
theorem raw10_packed_checked :
    foldSetCompatible (cachedFoldLeaf raw10PooledWords raw10NextTargets rawPatch10.target.edges)
      (parityArcPrune (patchParityAnchor rawPatch10 rawPatch10_positive) raw10CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch10 rawPatch10_positive))
      (patchRootAssignment rawPatch10 rawPatch10_positive)
      (patchFaceFunctions rawPatch10 rawPatch10_positive) raw10PooledIds=some [] := by
  decide +kernel
theorem raw10_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch10.target.vertexCount rawPatch10.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw10NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch10 rawPatch10_positive
    raw10FastOracle raw10CompactLengthOracle
    raw10_fast_oracle_valid raw10_compact_length_summary
    raw10NextTargets raw10PooledWords raw10PooledIds raw10_pool_checked raw10_packed_checked f
#print axioms raw10_transition
end FullTurnCertificate
