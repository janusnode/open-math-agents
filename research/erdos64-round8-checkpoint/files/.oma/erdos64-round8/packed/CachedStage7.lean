import RankInputs7
import CachedWordCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw7NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw7PooledWords : List (List ℕ) := [[0x3f2caa279a59238a151349141d71b6955976191c61440c204080c,0x3f2e9a279a59238a151349141d71b6955976191c61440c204080c,0x3f5138a39259a7a292ca2481d961759569b71d40f38d30204080c,0xfe89e69648e275c6da6585d65544d24503ce34c2ca2481c61440c2040157]]
def raw7PooledIds : List ℕ := unpackIds 4 2 0xc9
theorem raw7_pool_checked : checkCachedPool raw7PooledWords=true := by
  decide +kernel
theorem raw7_packed_checked :
    foldEnumeration (cachedFoldLeaf raw7PooledWords raw7NextTargets rawPatch7.target.edges)
      (literalArcPrune raw7CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch7 rawPatch7_positive))
      (patchRootAssignment rawPatch7 rawPatch7_positive)
      (patchFaceFunctions rawPatch7 rawPatch7_positive) raw7PooledIds=some [] := by
  decide +kernel
theorem raw7_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch7.target.vertexCount rawPatch7.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw7NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_cachedWord avoid cover rawPatch7 rawPatch7_positive
    raw7FastOracle raw7CompactLengthOracle
    raw7_fast_oracle_valid raw7_compact_length_summary
    raw7NextTargets raw7PooledWords raw7PooledIds raw7_pool_checked raw7_packed_checked f
#print axioms raw7_transition
end FullTurnCertificate
