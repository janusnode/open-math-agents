import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput283 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','s','t','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','s','t','X','D','C','C','G','2','1','0','B','A','9','8','l','k','j','i','h','g','X','D','C']
theorem raw20_chunk_checked_283 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode283 raw20ChunkInput283=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_283 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode283 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput283 [] raw20_chunk_checked_283
#print axioms raw20_chunk_evidence_283

def raw20ChunkInput287 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_287 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode287 raw20ChunkInput287=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_287 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode287 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput287 [] raw20_chunk_checked_287
#print axioms raw20_chunk_evidence_287

def raw20ChunkInput291 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_291 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode291 raw20ChunkInput291=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_291 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode291 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput291 [] raw20_chunk_checked_291
#print axioms raw20_chunk_evidence_291

def raw20ChunkInput295 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_295 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode295 raw20ChunkInput295=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_295 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode295 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput295 [] raw20_chunk_checked_295
#print axioms raw20_chunk_evidence_295

end FullTurnCertificate
