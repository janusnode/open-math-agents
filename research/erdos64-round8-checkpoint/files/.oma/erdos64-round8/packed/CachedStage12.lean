import RankInputs12
import CachedWordCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw12NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw12PooledWords : List (List ℕ) := [[0x3f2ca81f79d71ba6aac40c204040c,0x3f51369b71d79fa6aac40c204040c,0x3f2ca81f79d71ba6aaec0c204040c,0x3f51369b71d79fa6aaec0c204040c,0x3f2ca81f79d71b9e694d30204040c,0x3f51369b71d79f9e694d30204040c,0x3f2ca81f79d71b9e696430204040c,0x3f51369b71d79f9e696430204040c,0x3f51369b72aac41461c824a2c040c,0xfd350004230d96675c6da358,0x3f51349140f38d96679f80a2c040c,0x3f32496679f80a2481c61440c240c,0x3f2ca81f79d728a6aac40c204040c,0x3f51369b71d7a8a6aac40c204040c,0x3f2ca81f79d728a6aaec0c204040c,0x3f51369b71d7a8a6aaec0c204040c],[0x3f2ca81f79d7289e694d30204040c,0x3f51369b71d7a89e694d30204040c,0x3f2ca81f79d7289e696430204040c,0x3f51369b71d7a89e696430204040c,0x3f30d38f41149369b72aaec0c240c,0x3fb2baa975e7e028920718510340c,0x3f9259a775c6da4d24503ce34c40c,0xfd350004230d9669dc6da358,0xfdf79daab10308100b2a0358,0xfdf79daabb0308100b2a0358,0xfca2c004230d9669de7e0358,0x3f5565d864720928b00108312ba9e7e028b0010dd,0x3f513491a6aac41461c824a2c040c,0x3f51349140f38d32496671d7aaac40c20555976191c824a2c080c,0x3f51349140f38d32496671da6aac40c20555976191c824a2c080c,0x3f51349140f38d3249669e8a6aac40c20555976191c824a2c080c],[0x3f51349140f38d32496671d7aaaec0c20555976191c824a2c080c,0x3f51349140f38d3249669e8a6aaec0c20555976191c824a2c080c,0x3f51369b71d9e694d3020555976191c61440ecaea79f80a2c080c,0xfecaeaa689e69607de75c6da6585d65544d24503ce34c2ca2481c61440c2040097,0x3faeaa689e69607de75c6da6585d65544d24503ce34c2ca2481c61440c20400d7,0xfdb729aab1030810144da358,0xfdb729aabb030810144da358,0xfdf7a9aab10308100b2a0358,0xfdf7a9aabb0308100b2a0358,0x3f513491a6aaec0c20402ca2481c61440c20400dd,0x3f2ca81f79d71b69350004230d96671b69350015d,0x3fb2ba9e7e028b00108310518720928b00108315d]]
def raw12PooledIds : List ℕ := unpackIds 94 6 0x7104441176c868515ba802490482813403244931866162181c775e02794120b04d00c7e94111045e251a145ad508924328a0cf08e8d24c61995946471e0542a260cb2c33c23a1
theorem raw12_pool_checked : checkCachedPool raw12PooledWords=true := by
  decide +kernel
theorem raw12_packed_checked :
    foldEnumeration (cachedFoldLeaf raw12PooledWords raw12NextTargets rawPatch12.target.edges)
      (literalArcPrune raw12CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch12 rawPatch12_positive))
      (patchRootAssignment rawPatch12 rawPatch12_positive)
      (patchFaceFunctions rawPatch12 rawPatch12_positive) raw12PooledIds=some [] := by
  decide +kernel
theorem raw12_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch12.target.vertexCount rawPatch12.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw12NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_cachedWord avoid cover rawPatch12 rawPatch12_positive
    raw12FastOracle raw12CompactLengthOracle
    raw12_fast_oracle_valid raw12_compact_length_summary
    raw12NextTargets raw12PooledWords raw12PooledIds raw12_pool_checked raw12_packed_checked f
#print axioms raw12_transition
end FullTurnCertificate
