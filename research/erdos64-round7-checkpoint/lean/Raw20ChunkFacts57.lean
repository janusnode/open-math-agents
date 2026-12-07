import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1105 : List Char := ['O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_1105 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1105 raw20ChunkInput1105=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1105 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1105 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1105 [] raw20_chunk_checked_1105
#print axioms raw20_chunk_evidence_1105

def raw20ChunkInput1108 : List Char := ['O','D','Q','R','S','s','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','s','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1108 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1108 raw20ChunkInput1108=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1108 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1108 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1108 [] raw20_chunk_checked_1108
#print axioms raw20_chunk_evidence_1108

def raw20ChunkInput1111 : List Char := ['O','F','R','S','s','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','s','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_1111 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1111 raw20ChunkInput1111=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1111 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1111 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1111 [] raw20_chunk_checked_1111
#print axioms raw20_chunk_evidence_1111

def raw20ChunkInput1114 : List Char := ['O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_1114 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1114 raw20ChunkInput1114=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1114 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1114 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1114 [] raw20_chunk_checked_1114
#print axioms raw20_chunk_evidence_1114

end FullTurnCertificate
