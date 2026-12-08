import RankInputs15
import PoolInputs15
import CoordinatesCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw15NextTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw15PooledIds : List ℕ := unpackIds 565 8 0x1818188230304646466c6e701213303012131b733b3b313195903b3b454545282b2e474747282b2e31311a5c01011a603d3e3d3e2323979c5c5c2323676701013472191900000000348a505458853737373701011f794f53570101011f1f79292c2f292c2f401f40203838050577777e7e20200606010105059a1f9b813838060605051b5d3f153f156215060607072a2d2a2d6144202080445256050507077b4361430606595e07070e0e121314611441626214415e5e0f0f5d5d0e0e161716171617515507070f0f0f0f325f328b48480b0c0b0c0b0c0b0c338c49490e0e338f4939483988989600000000181818825a5a4b4b4b6c6e7012131b5a12131b1e3c3c74741e1e3c3c4a4a4a282b2e4c4c4c282b2e1a601a6002021a363d3e3d3e25252424262627271e1e75752525242426262727696968686a6a6b6b020234368383191919190000000034728635358735355054585054580404991d1d1d1c1c1c0404046d6f716d6f711c1c02020404217a4f53574f53570202020d0d0d21217a030303292c2f292c2f04040d0d1d1d0303402140223a3a080836360d0d7f7f222203030909020208086664662166815b5b3a3a09097c7d7c7d0303845b08081b733f153f15631509090a0a2a2d2a2d64646544222280445256525608080a0a42427b4365435989090959910a0a1010121314651441636314418d8e1111767610104242161716171617515551550a0a11111111325f325f4d4d0b0c0b0c0b0c0b0c33784e4e101033784e394d39929394
theorem raw15_packed_checked :
    foldFastCoordinates (cachedFoldLeaf raw15PooledWords raw15NextTargets rawPatch15.target.edges)
      (literalArcPrune raw15CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch15 rawPatch15_positive))
      (patchRootAssignment rawPatch15 rawPatch15_positive)
      (patchFaceFunctions rawPatch15 rawPatch15_positive) raw15PooledIds=some [] := by
  decide +kernel
theorem raw15_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch15.target.vertexCount rawPatch15.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw15NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_coordsCached avoid cover rawPatch15 rawPatch15_positive
    raw15FastOracle raw15CompactLengthOracle
    raw15_fast_oracle_valid raw15_compact_length_summary
    raw15NextTargets raw15PooledWords raw15PooledIds raw15_pool_checked raw15_packed_checked f
#print axioms raw15_transition
end FullTurnCertificate
