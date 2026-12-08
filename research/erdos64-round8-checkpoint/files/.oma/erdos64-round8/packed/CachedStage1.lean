import RankInputs1
import CachedWordCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw1NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw1PooledWords : List (List ℕ) := [[0x3fc1d2802cd,0x3f30d38f411493a6a8628e40c240c,0x3f9238a1baf74b28920718510340c,0x3fbee8607de59761969b71d2ca40c,0x3f30d38f411493a6aae28e40c240c,0x3f528a6a8628e40c20402ca2481c61440c20400dd,0x3f30d38fb6ebca2481c61440c240c,0x3f30d38f411493a6aac61440c240c,0x3f9238adbaf74b28920718510340c,0x3f9238a182dbaf28920718510340c,0x3f2ca2481c6aeaa6851349140f38d3020e48e28607de59504080c,0x3f2dd71b699aeaa6851349140f38d3020e48e28607de59504080c,0x3f2cabeeb6caeaa6851349140f38d3020e48e28607de59504080c,0x3f2ddbeeb6caeaa6851349140f38d3020e48e28607de59504080c,0x3f30d38f411493a6aaecb6ebdd71b69961759e7e08628e40c280c,0x3fbeeb6caeaa648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040057],[0x3f5565d866baa94d400108c34e3d04524d40010dd,0x3f30d38fb6ebdd2c00420c41461c824a2c00420dd]]
def raw1PooledIds : List ℕ := unpackIds 37 5 0x751864085e31952c882022042e0000002c42415a000000
theorem raw1_pool_checked : checkCachedPool raw1PooledWords=true := by
  decide +kernel
theorem raw1_packed_checked :
    foldEnumeration (cachedFoldLeaf raw1PooledWords raw1NextTargets rawPatch1.target.edges)
      (literalArcPrune raw1CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch1 rawPatch1_positive))
      (patchRootAssignment rawPatch1 rawPatch1_positive)
      (patchFaceFunctions rawPatch1 rawPatch1_positive) raw1PooledIds=some [] := by
  decide +kernel
theorem raw1_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch1.target.vertexCount rawPatch1.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw1NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_cachedWord avoid cover rawPatch1 rawPatch1_positive
    raw1FastOracle raw1CompactLengthOracle
    raw1_fast_oracle_valid raw1_compact_length_summary
    raw1NextTargets raw1PooledWords raw1PooledIds raw1_pool_checked raw1_packed_checked f
#print axioms raw1_transition
end FullTurnCertificate
