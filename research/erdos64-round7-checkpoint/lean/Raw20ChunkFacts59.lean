import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1129 : List Char := ['O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1129 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1129 raw20ChunkInput1129=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1129 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1129 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1129 [] raw20_chunk_checked_1129
#print axioms raw20_chunk_evidence_1129

def raw20ChunkInput1132 : List Char := ['O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_1132 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1132 raw20ChunkInput1132=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1132 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1132 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1132 [] raw20_chunk_checked_1132
#print axioms raw20_chunk_evidence_1132

def raw20ChunkInput1135 : List Char := ['O','H','w','v','R','S','a','Z','Y','X','D','C','2','1','L','M','N','O','P','O','H','w','v','R','S','a','Z','Y','X','D','C','2','1','L','M','N','O','P']
theorem raw20_chunk_checked_1135 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1135 raw20ChunkInput1135=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1135 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1135 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1135 [] raw20_chunk_checked_1135
#print axioms raw20_chunk_evidence_1135

def raw20ChunkInput1138 : List Char := ['O','H','l','p','q','b','a','Z','Y','X','D','C','2','1','0','B','A','9','8','O','H','l','k','q','b','a','Z','Y','X','D','C','2','1','0','B','A','9','8']
theorem raw20_chunk_checked_1138 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1138 raw20ChunkInput1138=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1138 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1138 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1138 [] raw20_chunk_checked_1138
#print axioms raw20_chunk_evidence_1138

end FullTurnCertificate
