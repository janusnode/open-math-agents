import RankInputs9
import PoolInputs9
import CoordinatesCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw9NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw9PooledIds : List ℕ := unpackIds 185 6 0x29be87d13d928a69b14596d265186f2307ae0224c093052dcf44f72bb1d7871e78899c82308c1ef90893424c14b1d807c05803806402802806806c01401402c04008002c01801804008400c09809001003003001005580030145c0d7400e01600e01c02e02a01d01e00700700b02202000b00800801002100302602400400d00d0040156000c0517032cc0
theorem raw9_packed_checked :
    foldFastCoordinates (cachedFoldLeaf raw9PooledWords raw9NextTargets rawPatch9.target.edges)
      (literalArcPrune raw9CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch9 rawPatch9_positive))
      (patchRootAssignment rawPatch9 rawPatch9_positive)
      (patchFaceFunctions rawPatch9 rawPatch9_positive) raw9PooledIds=some [] := by
  decide +kernel
theorem raw9_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch9.target.vertexCount rawPatch9.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw9NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_coordsCached avoid cover rawPatch9 rawPatch9_positive
    raw9FastOracle raw9CompactLengthOracle
    raw9_fast_oracle_valid raw9_compact_length_summary
    raw9NextTargets raw9PooledWords raw9PooledIds raw9_pool_checked raw9_packed_checked f
#print axioms raw9_transition
end FullTurnCertificate
