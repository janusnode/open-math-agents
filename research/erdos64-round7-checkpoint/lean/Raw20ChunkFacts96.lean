import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1583 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1583 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1583 raw20ChunkInput1583=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1583 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1583 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1583 [] raw20_chunk_checked_1583
#print axioms raw20_chunk_evidence_1583

def raw20ChunkInput1586 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','Q','t','s','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1586 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1586 raw20ChunkInput1586=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1586 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1586 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1586 [] raw20_chunk_checked_1586
#print axioms raw20_chunk_evidence_1586

def raw20ChunkInput1589 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','Q','t','a','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1589 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1589 raw20ChunkInput1589=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1589 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1589 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1589 [] raw20_chunk_checked_1589
#print axioms raw20_chunk_evidence_1589

def raw20ChunkInput1592 : List Char := ['C','G','2','1','0','K','J','Q','R','w','P','7','8','l','p','X','D','C','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','X','D','C']
theorem raw20_chunk_checked_1592 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1592 raw20ChunkInput1592=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1592 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1592 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1592 [] raw20_chunk_checked_1592
#print axioms raw20_chunk_evidence_1592

end FullTurnCertificate
