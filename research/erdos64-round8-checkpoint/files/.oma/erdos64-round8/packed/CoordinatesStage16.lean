import RankInputs16
import PoolInputs16
import CoordinatesCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw16NextTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw16PooledIds : List ℕ := unpackIds 565 8 0x51037d0003513a7d7e00000000000000040404040404737397950404757600000000061c071e9bae4d4d272736373637051b052e04041b4d052c052e26037c2c2603038c272766668082848308818586492d2d050845050818180814330b2e79143c050b082333430b1c2222220909090978144e410b2823ab1a1a0606062121a0214b116b47384e383e28111113131315151515010101019d4a2d2d050846050819190814330b2e23143d050b082333430b1e1616160a0a0a0a251425420b28234f434b0707070e0e0e0e4b116b47244e243f2811113232690d0d0d0d90574794573169319c01895656888a03033a8e51033a3a7e8f016454546365016455556365747434346d6d7576061c071e061c071e34346e6e2a5b5b2b2a5c5c2b36373637021b02301b6c1b6c022c02307f262603032c7f26ad037c8d2a59592b2a5a5a2b535e5e67535f5f67878b5252a41f1d0f5d5d686802a3103b3b3b982f2f49490f1f1d0f60601d027110454502171018181871171f407720350c307279203c3c020caa77394c3544725062620c1ca72222090909099e78a17b41410c29a9a6ac1a1a1a060606a821a22192126f489f38a5383e3e2912121313137a157a1501010101992f2f4a4a0f1f1d0f61611d020f1046460217101919190f171f401020350c301739203d3d020c5010394c35441750404c0c1e1616160a0a0a0a2525202542420c294f394f9144960707070e0e0e0e93126f4824247b243f3f29121232326a0d0d0d0d7058487058316a319a
theorem raw16_packed_checked :
    foldFastCoordinates (cachedFoldLeaf raw16PooledWords raw16NextTargets rawPatch16.target.edges)
      (literalArcPrune raw16CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch16 rawPatch16_positive))
      (patchRootAssignment rawPatch16 rawPatch16_positive)
      (patchFaceFunctions rawPatch16 rawPatch16_positive) raw16PooledIds=some [] := by
  decide +kernel
theorem raw16_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch16.target.vertexCount rawPatch16.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw16NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_coordsCached avoid cover rawPatch16 rawPatch16_positive
    raw16FastOracle raw16CompactLengthOracle
    raw16_fast_oracle_valid raw16_compact_length_summary
    raw16NextTargets raw16PooledWords raw16PooledIds raw16_pool_checked raw16_packed_checked f
#print axioms raw16_transition
end FullTurnCertificate
