import RankInputs6
import CachedWordCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw6NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw6PooledWords : List (List ℕ) := [[0x3f96134230d,0x3f513491aabb041461c824a2c040c,0x3fb2ba9d71b6955976191c614440c,0x3f2ca2481d961759569b71d79f82130d9a7a29aabb040c204080c,0x3f2ca2481d961759569b71d79f82130d38f411aabb2d0c204080c,0x3f2ca2481d961759569b71d79f82130d9a7a29aabb2d0c204080c,0x3f51349140f38d3219a7a29aabb040c20555976191c824a2c080c,0x3f51349140f38d32181f79daabb2d0c20555976191c824a2c080c,0x3f51349140f38d3219a7a29aabb2d0c20555976191c824a2c080c]]
def raw6PooledIds : List ℕ := unpackIds 10 4 0x1326045780
theorem raw6_pool_checked : checkCachedPool raw6PooledWords=true := by
  decide +kernel
theorem raw6_packed_checked :
    foldEnumeration (cachedFoldLeaf raw6PooledWords raw6NextTargets rawPatch6.target.edges)
      (literalArcPrune raw6CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch6 rawPatch6_positive))
      (patchRootAssignment rawPatch6 rawPatch6_positive)
      (patchFaceFunctions rawPatch6 rawPatch6_positive) raw6PooledIds=some [] := by
  decide +kernel
theorem raw6_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch6.target.vertexCount rawPatch6.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw6NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_cachedWord avoid cover rawPatch6 rawPatch6_positive
    raw6FastOracle raw6CompactLengthOracle
    raw6_fast_oracle_valid raw6_compact_length_summary
    raw6NextTargets raw6PooledWords raw6PooledIds raw6_pool_checked raw6_packed_checked f
#print axioms raw6_transition
end FullTurnCertificate
