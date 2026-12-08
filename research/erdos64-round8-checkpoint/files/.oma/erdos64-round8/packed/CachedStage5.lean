import RankInputs5
import CachedWordCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw5NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw5PooledWords : List (List ℕ) := [[0x3f30d38f8a390a2481c61440c240c,0x3f2ca9238a181f79d51349140f38d3020c41461d961759504080c,0x3f2e59238a181f79d51349140f38d3020c41461d961759504080c,0x3f9648e28607de6585d65544d24503ce34c2ca2481c61440c20400d7,0xfe48e28607de6585d65544d24503ce34c2ca2481c61440c2040117,0x3f30d38f8a39252c00420c41461c824a2c00420dd]]
def raw5PooledIds : List ℕ := unpackIds 6 3 0x435a
theorem raw5_pool_checked : checkCachedPool raw5PooledWords=true := by
  decide +kernel
theorem raw5_packed_checked :
    foldEnumeration (cachedFoldLeaf raw5PooledWords raw5NextTargets rawPatch5.target.edges)
      (literalArcPrune raw5CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch5 rawPatch5_positive))
      (patchRootAssignment rawPatch5 rawPatch5_positive)
      (patchFaceFunctions rawPatch5 rawPatch5_positive) raw5PooledIds=some [] := by
  decide +kernel
theorem raw5_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch5.target.vertexCount rawPatch5.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw5NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_cachedWord avoid cover rawPatch5 rawPatch5_positive
    raw5FastOracle raw5CompactLengthOracle
    raw5_fast_oracle_valid raw5_compact_length_summary
    raw5NextTargets raw5PooledWords raw5PooledIds raw5_pool_checked raw5_packed_checked f
#print axioms raw5_transition
end FullTurnCertificate
