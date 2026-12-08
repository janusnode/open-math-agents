import RankInputs11
import PoolInputs11
import ParityCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw11NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw11PooledIds : List ℕ := unpackIds 78 6 0x6d24c41212051693400482c13c03a45151867481c788d00120d04f00e8de49310424c1452560832cb0d10907d45461893071c95820cc703442420
theorem raw11_packed_checked :
    foldSetCompatible (cachedFoldLeaf raw11PooledWords raw11NextTargets rawPatch11.target.edges)
      (parityArcPrune (patchParityAnchor rawPatch11 rawPatch11_positive) raw11CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch11 rawPatch11_positive))
      (patchRootAssignment rawPatch11 rawPatch11_positive)
      (patchFaceFunctions rawPatch11 rawPatch11_positive) raw11PooledIds=some [] := by
  decide +kernel
theorem raw11_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch11.target.vertexCount rawPatch11.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw11NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch11 rawPatch11_positive
    raw11FastOracle raw11CompactLengthOracle
    raw11_fast_oracle_valid raw11_compact_length_summary
    raw11NextTargets raw11PooledWords raw11PooledIds raw11_pool_checked raw11_packed_checked f
#print axioms raw11_transition
end FullTurnCertificate
