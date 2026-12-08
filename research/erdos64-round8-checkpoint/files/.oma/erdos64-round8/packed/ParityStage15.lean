import RankInputs15
import PoolInputs15
import ParityCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw15NextTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw15PooledIds : List ℕ := unpackIds 410 8 0x1818188230304646466c6e701213303012131b7331319590454545282b2e474747282b2e31311a5c01011a602323979c5c5c2323676701013472191900000000348a505458853737373701014f5357010101292c2f292c2f3838050577770606010105053838060605051b5d060607072a2d2a2d5256050507070606595e07070e0e12135e5e0f0f5d5d0e0e515507070f0f0f0f325f328b4848338c49490e0e338f4939483988989600000000181818825a5a4b4b4b6c6e7012131b5a12131b1e74741e1e4a4a4a282b2e4c4c4c282b2e1a601a6002021a3625252424262627271e1e75752525242426262727696968686a6a6b6b020234368383191919190000000034728635358735355054585054581d1d1d1c1c1c6d6f716d6f711c1c02024f53574f5357020202030303292c2f292c2f1d1d03033a3a0808363603030909020208085b5b3a3a09090303845b08081b7309090a0a2a2d2a2d5256525608080a0a5989090959910a0a101012138d8e111176761010515551550a0a11111111325f325f4d4d33784e4e101033784e394d39929394
theorem raw15_packed_checked :
    foldSetCompatible (cachedFoldLeaf raw15PooledWords raw15NextTargets rawPatch15.target.edges)
      (parityArcPrune (patchParityAnchor rawPatch15 rawPatch15_positive) raw15CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch15 rawPatch15_positive))
      (patchRootAssignment rawPatch15 rawPatch15_positive)
      (patchFaceFunctions rawPatch15 rawPatch15_positive) raw15PooledIds=some [] := by
  decide +kernel
theorem raw15_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch15.target.vertexCount rawPatch15.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw15NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch15 rawPatch15_positive
    raw15FastOracle raw15CompactLengthOracle
    raw15_fast_oracle_valid raw15_compact_length_summary
    raw15NextTargets raw15PooledWords raw15PooledIds raw15_pool_checked raw15_packed_checked f
#print axioms raw15_transition
end FullTurnCertificate
