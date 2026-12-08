import RankInputs13
import CachedWordCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw13NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw13PooledWords : List (List ℕ) := [[0x3f2ca9238a181fb6ebc40c204040c,0x3f51379f8218a3b6ebc40c204040c,0x3f2ca9238a181fb6ebf00c204040c,0x3f51379f8218a3b6ebf00c204040c,0x3f2ca9238a181faeaa4d30204040c,0x3f51379f8218a3aeaa4d30204040c,0x3f2ca9238a181faeaa6830204040c,0x3f51379f8218a3aeaa6830204040c,0x3f51379f82ebc41461c824a2c040c,0xfe38a1baf10308100b2a4358,0x3f51349140f38da6a8a390a2c040c,0x3f328a6a8a390a2481c61440c240c,0x3f2ca9238a182aa6830d38f41d71b6955976191c61440c204080c,0x3f2ca9238a182cb6ebc40c204040c,0x3f51379f8218acb6ebc40c204040c,0x3f2ca9238a182cb6ebf00c204040c],[0x3f51379f8218acb6ebf00c204040c,0x3f2ca9238a182caeaa4d30204040c,0x3f51379f8218acaeaa4d30204040c,0x3f2ca9238a182caeaa6830204040c,0x3f51379f8218acaeaa6830204040c,0x3f30d38f41149379f82ebf00c240c,0x3fc2fbad8628e428920718510340c,0x3fa29aab8607de4d24503ce34c40c,0x3f51379f8218aebf00c41461d961759569b71d40f38d30204080c,0x3f51379f8218aebc40c230d38f41d71b6955976191c824a2c080c,0xfdf82dbaf1030810144de358,0xfde4d4001083c2fba181f358,0xfe38adbaf10308100b2a4358,0xfe38a1bafc0308100b2a4358,0x3f2ca2481d961759569b71d40f38d328a6aaecb6ebc40c204080c,0x3f2ca2481d961759569b71d40f38d328a6aaecb6ebf00c204080c],[0x3f51349141d71b6955976191c61440f0beeb6caeaa4d30204080c,0x3f51379f821b6ebc40c230d38f41d71b6955976191c824a2c080c,0x3fbeeb6caeaa648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040117,0xfdf82dbafc030810144de358,0xfde4d4001083c2fbad81f358,0xfe428b001083c2fbad8a3358,0xfe38adbafc0308100b2a4358]]
def raw13PooledIds : List ℕ := unpackIds 92 6 0x45210425920914566101c68120a04e00d8935061895c82471cc30071a0482c138035e4521046d855b1456160a590328a0d008f81350619d5d57471cc5829a30cb2c34023df
theorem raw13_pool_checked : checkCachedPool raw13PooledWords=true := by
  decide +kernel
theorem raw13_packed_checked :
    foldEnumeration (cachedFoldLeaf raw13PooledWords raw13NextTargets rawPatch13.target.edges)
      (literalArcPrune raw13CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch13 rawPatch13_positive))
      (patchRootAssignment rawPatch13 rawPatch13_positive)
      (patchFaceFunctions rawPatch13 rawPatch13_positive) raw13PooledIds=some [] := by
  decide +kernel
theorem raw13_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch13.target.vertexCount rawPatch13.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw13NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_cachedWord avoid cover rawPatch13 rawPatch13_positive
    raw13FastOracle raw13CompactLengthOracle
    raw13_fast_oracle_valid raw13_compact_length_summary
    raw13NextTargets raw13PooledWords raw13PooledIds raw13_pool_checked raw13_packed_checked f
#print axioms raw13_transition
end FullTurnCertificate
