import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1519 : List Char := ['O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1519 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1519 raw20ChunkInput1519=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1519 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1519 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1519 [] raw20_chunk_checked_1519
#print axioms raw20_chunk_evidence_1519

def raw20ChunkInput1522 : List Char := ['O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_1522 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1522 raw20ChunkInput1522=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1522 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1522 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1522 [] raw20_chunk_checked_1522
#print axioms raw20_chunk_evidence_1522

def raw20ChunkInput1525 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','R','S','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','R','S','Y','X','D','C']
theorem raw20_chunk_checked_1525 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1525 raw20ChunkInput1525=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1525 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1525 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1525 [] raw20_chunk_checked_1525
#print axioms raw20_chunk_evidence_1525

def raw20ChunkInput1528 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','Z','Y','X','D','C']
theorem raw20_chunk_checked_1528 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1528 raw20ChunkInput1528=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1528 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1528 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1528 [] raw20_chunk_checked_1528
#print axioms raw20_chunk_evidence_1528

end FullTurnCertificate
