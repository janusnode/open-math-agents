import RankInputs16
import PoolInputs16
import ParityCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw16NextTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw16PooledIds : List ℕ := unpackIds 410 8 0x51037d0003513a7d7e000000000000000404040404049795040400000000061c071e9bae4d4d2727051b052e04041b4d052c052e26037c2c2603038c2727666680828483818586492d2d0545051818330b2e3c050b33430b1c09090909410b281a1a0606064b116b473e281111131313010101019d4a2d2d0546051919330b2e3d050b33430b1e0a0a0a0a420b28434b0707074b116b473f28111132326990574794573169319c01895656888a03033a8e51033a3a7e8f01645454636501645555636534346d6d061c071e061c071e34346e6e2a5b5b2b2a5c5c2b021b02301b6c1b6c022c02307f262603032c7f26ad037c8d2a59592b2a5a5a2b535e5e67535f5f67878b52521f1d5d5d6868023b3b3b982f2f49491f1d60601d024545021818181f40350c303c3c020c4c354462620c1c0909090941410c291a1a1a06060692126f483e3e29121213131301010101992f2f4a4a1f1d61611d024646021919191f40350c303d3d020c4c3544404c0c1e0a0a0a0a42420c2991449607070793126f483f3f29121232326a7058487058316a319a
theorem raw16_packed_checked :
    foldSetCompatible (cachedFoldLeaf raw16PooledWords raw16NextTargets rawPatch16.target.edges)
      (parityArcPrune (patchParityAnchor rawPatch16 rawPatch16_positive) raw16CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch16 rawPatch16_positive))
      (patchRootAssignment rawPatch16 rawPatch16_positive)
      (patchFaceFunctions rawPatch16 rawPatch16_positive) raw16PooledIds=some [] := by
  decide +kernel
theorem raw16_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch16.target.vertexCount rawPatch16.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw16NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch16 rawPatch16_positive
    raw16FastOracle raw16CompactLengthOracle
    raw16_fast_oracle_valid raw16_compact_length_summary
    raw16NextTargets raw16PooledWords raw16PooledIds raw16_pool_checked raw16_packed_checked f
#print axioms raw16_transition
end FullTurnCertificate
