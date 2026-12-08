import RankInputs0
import CachedWordCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw0NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw0PooledWords : List (List ℕ) := [[0x3fc5d2802cd,0x3f30d38f411493aab8a39250c240c,0x3f9648e2bf074b28920718510340c,0x3f30d38f411493aabb239250c240c,0x3f9648e2bf028b00108310518720928b00108315d,0x3f30d38fbafc0a2481c61440c240c,0x3f30d38f411493aabb061440c240c,0x3f9648eebf074b28920718510340c,0x3f9648e286ebf028920718510340c,0x3f79f821bafc1d71b69961759540c,0x3f529aabb238a181f79559761969b71d2ca2481c61440c204080c,0x3f529aabb061c824a2dd71b69961759579f8218a39250c204080c,0x3f513aabb2dbafc0a2dd71b69961759579f8218a39250c204080c,0x3f529aabb2dbafc0a2dd71b69961759579f8218a39250c204080c,0x3f2dd71b699b2baa951349140f38d3020e59238a181f79504080c,0x3f2ddc2fbadb2baa951349140f38d3020e59238a181f79504080c],[0xff0beeb6caea9648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040017,0x3f529aab8a39250c20402ca2481c61440c20400dd,0x3f5565d866caea4d400108c34e3d04524d40010dd,0x3f30d38fbafc1d2c00420c41461c824a2c00420dd]]
def raw0PooledIds : List ℕ := unpackIds 37 5 0x659483085845450d982421843000000038423a5e000000
theorem raw0_pool_checked : checkCachedPool raw0PooledWords=true := by
  decide +kernel
theorem raw0_packed_checked :
    foldEnumeration (cachedFoldLeaf raw0PooledWords raw0NextTargets rawPatch0.target.edges)
      (literalArcPrune raw0CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch0 rawPatch0_positive))
      (patchRootAssignment rawPatch0 rawPatch0_positive)
      (patchFaceFunctions rawPatch0 rawPatch0_positive) raw0PooledIds=some [] := by
  decide +kernel
theorem raw0_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch0.target.vertexCount rawPatch0.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw0NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_cachedWord avoid cover rawPatch0 rawPatch0_positive
    raw0FastOracle raw0CompactLengthOracle
    raw0_fast_oracle_valid raw0_compact_length_summary
    raw0NextTargets raw0PooledWords raw0PooledIds raw0_pool_checked raw0_packed_checked f
#print axioms raw0_transition
end FullTurnCertificate
