import RankInputs11
import PoolInputs11
import CoordinatesCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw11NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw11PooledIds : List ℕ := unpackIds 94 6 0x6d24c410a8482851693406570482c13c03a451518629d20a1c788d0195c120d04f00e8de49310468931a1452560a89432cb0d10907d454619824c6071c95829e60cc703442420
theorem raw11_packed_checked :
    foldFastCoordinates (cachedFoldLeaf raw11PooledWords raw11NextTargets rawPatch11.target.edges)
      (literalArcPrune raw11CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch11 rawPatch11_positive))
      (patchRootAssignment rawPatch11 rawPatch11_positive)
      (patchFaceFunctions rawPatch11 rawPatch11_positive) raw11PooledIds=some [] := by
  decide +kernel
theorem raw11_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch11.target.vertexCount rawPatch11.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw11NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_coordsCached avoid cover rawPatch11 rawPatch11_positive
    raw11FastOracle raw11CompactLengthOracle
    raw11_fast_oracle_valid raw11_compact_length_summary
    raw11NextTargets raw11PooledWords raw11PooledIds raw11_pool_checked raw11_packed_checked f
#print axioms raw11_transition
end FullTurnCertificate
