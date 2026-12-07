import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1141 : List Char := ['O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1141 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1141 raw20ChunkInput1141=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1141 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1141 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1141 [] raw20_chunk_checked_1141
#print axioms raw20_chunk_evidence_1141

def raw20ChunkInput1144 : List Char := ['O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_1144 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1144 raw20ChunkInput1144=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1144 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1144 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1144 [] raw20_chunk_checked_1144
#print axioms raw20_chunk_evidence_1144

def raw20ChunkInput1147 : List Char := ['O','F','8','l','p','q','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','q','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_1147 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1147 raw20ChunkInput1147=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1147 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1147 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1147 [] raw20_chunk_checked_1147
#print axioms raw20_chunk_evidence_1147

def raw20ChunkInput1150 : List Char := ['O','F','8','l','p','q','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','q','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_1150 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1150 raw20ChunkInput1150=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1150 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1150 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1150 [] raw20_chunk_checked_1150
#print axioms raw20_chunk_evidence_1150

end FullTurnCertificate
