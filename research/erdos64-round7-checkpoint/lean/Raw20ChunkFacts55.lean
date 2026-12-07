import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1083 : List Char := ['O','F','R','S','s','r','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_1083 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1083 raw20ChunkInput1083=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1083 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1083 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1083 [] raw20_chunk_checked_1083
#print axioms raw20_chunk_evidence_1083

def raw20ChunkInput1085 : List Char := ['O','F','R','S','s','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_1085 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1085 raw20ChunkInput1085=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1085 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1085 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1085 [] raw20_chunk_checked_1085
#print axioms raw20_chunk_evidence_1085

def raw20ChunkInput1087 : List Char := ['O','F','R','S','s','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','s','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_1087 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1087 raw20ChunkInput1087=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1087 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1087 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1087 [] raw20_chunk_checked_1087
#print axioms raw20_chunk_evidence_1087

def raw20ChunkInput1090 : List Char := ['O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1090 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1090 raw20ChunkInput1090=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1090 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1090 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1090 [] raw20_chunk_checked_1090
#print axioms raw20_chunk_evidence_1090

end FullTurnCertificate
