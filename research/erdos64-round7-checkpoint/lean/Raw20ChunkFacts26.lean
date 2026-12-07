import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput373 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3']
theorem raw20_chunk_checked_373 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode373 raw20ChunkInput373=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_373 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode373 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput373 [] raw20_chunk_checked_373
#print axioms raw20_chunk_evidence_373

def raw20ChunkInput376 : List Char := ['O','D','O','P','w','v','Y','X','D','C','2','1','L','M','N','O','D','O','P','w','v','Y','X','D','C','2','1','L','M','N']
theorem raw20_chunk_checked_376 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode376 raw20ChunkInput376=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_376 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode376 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput376 [] raw20_chunk_checked_376
#print axioms raw20_chunk_evidence_376

def raw20ChunkInput379 : List Char := ['O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_379 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode379 raw20ChunkInput379=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_379 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode379 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput379 [] raw20_chunk_checked_379
#print axioms raw20_chunk_evidence_379

def raw20ChunkInput382 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','R','S','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','R','S','Y','X','D','C']
theorem raw20_chunk_checked_382 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode382 raw20ChunkInput382=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_382 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode382 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput382 [] raw20_chunk_checked_382
#print axioms raw20_chunk_evidence_382

end FullTurnCertificate
