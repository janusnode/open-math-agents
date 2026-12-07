import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1544 : List Char := ['C','G','2','1','0','K','J','Q','t','s','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1544 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1544 raw20ChunkInput1544=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1544 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1544 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1544 [] raw20_chunk_checked_1544
#print axioms raw20_chunk_evidence_1544

def raw20ChunkInput1546 : List Char := ['C','G','2','1','0','K','J','Q','t','s','r','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1546 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1546 raw20ChunkInput1546=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1546 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1546 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1546 [] raw20_chunk_checked_1546
#print axioms raw20_chunk_evidence_1546

def raw20ChunkInput1548 : List Char := ['C','G','2','1','0','K','J','Q','t','s','c','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1548 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1548 raw20ChunkInput1548=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1548 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1548 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1548 [] raw20_chunk_checked_1548
#print axioms raw20_chunk_evidence_1548

def raw20ChunkInput1550 : List Char := ['O','D','Q','t','s','r','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1550 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1550 raw20ChunkInput1550=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1550 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1550 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1550 [] raw20_chunk_checked_1550
#print axioms raw20_chunk_evidence_1550

end FullTurnCertificate
