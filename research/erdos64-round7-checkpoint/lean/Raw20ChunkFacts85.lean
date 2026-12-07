import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1459 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','R','S','t','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','R','S','t','d','e','3']
theorem raw20_chunk_checked_1459 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1459 raw20ChunkInput1459=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1459 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1459 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1459 [] raw20_chunk_checked_1459
#print axioms raw20_chunk_evidence_1459

def raw20ChunkInput1462 : List Char := ['O','F','R','S','t','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','t','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_1462 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1462 raw20ChunkInput1462=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1462 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1462 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1462 [] raw20_chunk_checked_1462
#print axioms raw20_chunk_evidence_1462

def raw20ChunkInput1465 : List Char := ['O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1465 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1465 raw20ChunkInput1465=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1465 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1465 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1465 [] raw20_chunk_checked_1465
#print axioms raw20_chunk_evidence_1465

def raw20ChunkInput1468 : List Char := ['O','H','l','p','q','b','a','Z','Y','X','D','C','2','1','0','B','A','9','8','O','H','l','k','q','b','a','Z','Y','X','D','C','2','1','0','B','A','9','8']
theorem raw20_chunk_checked_1468 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1468 raw20ChunkInput1468=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1468 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1468 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1468 [] raw20_chunk_checked_1468
#print axioms raw20_chunk_evidence_1468

end FullTurnCertificate
