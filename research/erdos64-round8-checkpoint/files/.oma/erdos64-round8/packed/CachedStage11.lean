import RankInputs11
import CachedWordCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw11NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw11PooledWords : List (List ℕ) := [[0x3f2e181f79d71baabb040c204040c,0x3f51369b71d79faabb040c204040c,0x3f2e181f79d71baabb2d0c204040c,0x3f51369b71d79faabb2d0c204040c,0x3f2e181f79d71ba2798d30204040c,0x3f51369b71d79fa2798d30204040c,0x3f2e181f79d71ba279a530204040c,0x3f51369b71d79fa279a530204040c,0x3f51369b72bb041461c824a2c040c,0x3fb6cade7e084b28920718510340c,0xfdf79daec10308100b860358,0x3f51349140f38d9a779f8212c040c,0x3f30d38f41149369b72bb2d0c240c,0x3fb2ba9d79f8212ca2481c614440c,0x3f2e181f79d729aabb040c204040c,0x3f51369b71d7a9aabb040c204040c],[0x3f2e181f79d729aabb2d0c204040c,0x3f51369b71d7a9aabb2d0c204040c,0x3f2e181f79d729a2798d30204040c,0x3f51369b71d7a9a2798d30204040c,0x3f2e181f79d729a279a530204040c,0x3f51369b71d7a9a279a530204040c,0x3f51349140f38d3020edb2ba9d79f8212ca2481d961759504080c,0xfdb72aaec1030810144da358,0xfda4d4001083b6cadd71b358,0xfdf7aaaec10308100b860358,0xfdf79daecb4308100b860358,0x3f513491aabb041461c824a2c040c,0x3f9669de75c6da4d24503ce34c40c,0x3f9669e875c6da4d24503ce34c40c,0x3f51369b71d79f8212ca2481c61440edb2ba9140f38d30204080c,0x3f51369b71d79f8212ca2481c61440edb2baa9a2798d30204080c],[0x3f51369b71d79f8212ca2481c61440edb2baa9a279a530204080c,0x3f51369b71da2798d3020c4b2b79f8212ca2481d961759504080c,0x3f51349140f38d3259a771d7abb040c20555976191c824a2c080c,0x3f51349140f38d3259a7a29aabb040c20555976191c824a2c080c,0xfecaeaa689e68607de75c6da6585d65544d24503ce34c2ca2481c61440c2040057,0xfdb72aaecb430810144da358,0xfda4d4001083b6caea71b358,0xfe084b001083b6caea79f358,0xfdf7aaaecb4308100b860358,0x3fb2b79f8212c00420c41461c824a2c00420c415d]]
def raw11PooledIds : List ℕ := unpackIds 94 6 0x6d24c410a8482851693406570482c13c03a451518629d20a1c788d0195c120d04f00e8de49310468931a1452560a89432cb0d10907d454619824c6071c95829e60cc703442420
theorem raw11_pool_checked : checkCachedPool raw11PooledWords=true := by
  decide +kernel
theorem raw11_packed_checked :
    foldEnumeration (cachedFoldLeaf raw11PooledWords raw11NextTargets rawPatch11.target.edges)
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
  rawPatch_transition_of_cachedWord avoid cover rawPatch11 rawPatch11_positive
    raw11FastOracle raw11CompactLengthOracle
    raw11_fast_oracle_valid raw11_compact_length_summary
    raw11NextTargets raw11PooledWords raw11PooledIds raw11_pool_checked raw11_packed_checked f
#print axioms raw11_transition
end FullTurnCertificate
