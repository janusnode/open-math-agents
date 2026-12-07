import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4776 : List Char := []
theorem raw20_chunk_checked_4776 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport1
      raw20ChunkPlan1 raw20ChunkNode4776 raw20ChunkInput4776=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4776 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport1 raw20ChunkPlan1 raw20ChunkNode4776 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4776 [] raw20_chunk_checked_4776
#print axioms raw20_chunk_evidence_4776

end FullTurnCertificate
