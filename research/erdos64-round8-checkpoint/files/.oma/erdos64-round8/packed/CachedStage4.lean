import RankInputs4
import CachedWordCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw4NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw4PooledWords : List (List ℕ) := [[0x3fb5d2802cd,0x3f30d38f4114939a7a061440c240c,0x3f8607de5565d86689e64d245040c,0x3f5259a7a061c824a2dd71b69961759579f82140f38d30204080c,0x3f5139a7a29aabb0a2dd71b69961759579f82140f38d30204080c,0x3f5259a7a29aabb0a2dd71b69961759579f82140f38d30204080c,0x3f5259a7a1969b71d2ca2481c61440c230d38f42181f79504080c,0x3f5139a7a29aabb1d2ca2481c61440c230d38f42181f79504080c,0x3f5259a7a29aabb1d2ca2481c61440c230d38f42181f79504080c]]
def raw4PooledIds : List ℕ := unpackIds 10 4 0x1345270680
theorem raw4_pool_checked : checkCachedPool raw4PooledWords=true := by
  decide +kernel
theorem raw4_packed_checked :
    foldEnumeration (cachedFoldLeaf raw4PooledWords raw4NextTargets rawPatch4.target.edges)
      (literalArcPrune raw4CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch4 rawPatch4_positive))
      (patchRootAssignment rawPatch4 rawPatch4_positive)
      (patchFaceFunctions rawPatch4 rawPatch4_positive) raw4PooledIds=some [] := by
  decide +kernel
theorem raw4_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch4.target.vertexCount rawPatch4.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw4NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_cachedWord avoid cover rawPatch4 rawPatch4_positive
    raw4FastOracle raw4CompactLengthOracle
    raw4_fast_oracle_valid raw4_compact_length_summary
    raw4NextTargets raw4PooledWords raw4PooledIds raw4_pool_checked raw4_packed_checked f
#print axioms raw4_transition
end FullTurnCertificate
