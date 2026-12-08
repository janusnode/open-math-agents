import RankInputs2
import CachedWordCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw2NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw2PooledWords : List (List ℕ) := [[0x3fc5d2802cd,0x3f3259238afc0a2481c61440c240c,0x3f9648e2aeaa544d24503ce34c40c,0x3f325923bafc0a2481c61440c240c,0x3f79f8218afc1d71b69961759540c,0x3f30d38fbafc0a2481c61440c240c,0x3f30d38f411493aabb061440c240c,0x3f9648ecaeaa544d24503ce34c40c,0x3f9648e286caea4d24503ce34c40c,0x3f79f821bafc1d71b69961759540c,0x3f529aabb061c824a2dd71b69961759579f8218a392530204080c,0x3f513aabb2dbafc0a2dd71b69961759579f8218a392530204080c,0x3f529aabb2dbafc0a2dd71b69961759579f8218a392530204080c,0x3f513aabb1969b71d2ca2481c61440c23259238a181f79504080c,0x3f529aabb1969b71d2ca2481c61440c23259238a181f79504080c,0x3f51349140fbafc1d2ca2481c61440c23259238a181f79504080c],[0x3f513aabb2dbafc1d2ca2481c61440c23259238a181f79504080c,0x3f529aabb2dbafc1d2ca2481c61440c23259238a181f79504080c,0x3f51349140f38d3020c41461c824a2ddc2fba38a181f79504080c,0x3f55e7e086ebf028b00108310518720928b0010dd]]
def raw2PooledIds : List ℕ := unpackIds 37 5 0x6514211cd6108c4c781a824930000000388710a2000000
theorem raw2_pool_checked : checkCachedPool raw2PooledWords=true := by
  decide +kernel
theorem raw2_packed_checked :
    foldEnumeration (cachedFoldLeaf raw2PooledWords raw2NextTargets rawPatch2.target.edges)
      (literalArcPrune raw2CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch2 rawPatch2_positive))
      (patchRootAssignment rawPatch2 rawPatch2_positive)
      (patchFaceFunctions rawPatch2 rawPatch2_positive) raw2PooledIds=some [] := by
  decide +kernel
theorem raw2_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch2.target.vertexCount rawPatch2.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw2NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_cachedWord avoid cover rawPatch2 rawPatch2_positive
    raw2FastOracle raw2CompactLengthOracle
    raw2_fast_oracle_valid raw2_compact_length_summary
    raw2NextTargets raw2PooledWords raw2PooledIds raw2_pool_checked raw2_packed_checked f
#print axioms raw2_transition
end FullTurnCertificate
