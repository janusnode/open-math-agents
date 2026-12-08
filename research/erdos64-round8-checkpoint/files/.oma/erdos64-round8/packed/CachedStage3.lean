import RankInputs3
import CachedWordCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw3NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw3PooledWords : List (List ℕ) := [[0x3fc1d2802cd,0x3f3248e286ebca2481c61440c240c,0x3f3248e2b6ebca2481c61440c240c,0x3fbeeb607de59761969b71d2ca40c,0x3f9238a1aa9a144d24503ce34c40c,0x3f30d38fb6ebca2481c61440c240c,0x3f30d38f411493a6aac61440c240c,0x3f9238abaa9a144d24503ce34c40c,0x3f9238a182baa94d24503ce34c40c,0x3f79f8218adbaf75c6da6585d640c,0x3f528a6aae08628e43020c41461c824a2dd71b69961759504080c,0x3f513a6aad969b71d2ca2481c61440c23248e28607de59504080c,0x3f528a6aad969b71d2ca2481c61440c23248e28607de59504080c,0x3f51349140fb6ebdd2ca2481c61440c23248e28607de59504080c,0x3f513a6aaecb6ebdd2ca2481c61440c23248e28607de59504080c,0x3f528a6aaecb6ebdd2ca2481c61440c23248e28607de59504080c],[0x3f30d38f411493a6a8607de59761969b71d2ca2481c61440c280c,0x3fbeeb6caeaa5349140f38d3248e28607de59761969b71d2ca80c,0xfefbadb2baa9a248e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040097,0x3f3248e286ebdd2c00420c41461c824a2c00420dd,0x3f30d38f4114935000420c4146aeaa685000420dd]]
def raw3PooledIds : List ℕ := unpackIds 37 5 0x6a142110e2108872681689a60e0000003147211e000000
theorem raw3_pool_checked : checkCachedPool raw3PooledWords=true := by
  decide +kernel
theorem raw3_packed_checked :
    foldEnumeration (cachedFoldLeaf raw3PooledWords raw3NextTargets rawPatch3.target.edges)
      (literalArcPrune raw3CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch3 rawPatch3_positive))
      (patchRootAssignment rawPatch3 rawPatch3_positive)
      (patchFaceFunctions rawPatch3 rawPatch3_positive) raw3PooledIds=some [] := by
  decide +kernel
theorem raw3_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch3.target.vertexCount rawPatch3.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw3NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_cachedWord avoid cover rawPatch3 rawPatch3_positive
    raw3FastOracle raw3CompactLengthOracle
    raw3_fast_oracle_valid raw3_compact_length_summary
    raw3NextTargets raw3PooledWords raw3PooledIds raw3_pool_checked raw3_packed_checked f
#print axioms raw3_transition
end FullTurnCertificate
