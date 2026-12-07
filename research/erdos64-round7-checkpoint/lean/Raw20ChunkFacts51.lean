import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1042 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1042 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1042 raw20ChunkInput1042=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1042 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1042 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1042 [] raw20_chunk_checked_1042
#print axioms raw20_chunk_evidence_1042

def raw20ChunkInput1045 : List Char := ['O','D','Q','R','S','T','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','T','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1045 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1045 raw20ChunkInput1045=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1045 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1045 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1045 [] raw20_chunk_checked_1045
#print axioms raw20_chunk_evidence_1045

def raw20ChunkInput1048 : List Char := ['O','F','8','l','p','q','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','q','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_1048 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1048 raw20ChunkInput1048=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1048 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1048 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1048 [] raw20_chunk_checked_1048
#print axioms raw20_chunk_evidence_1048

def raw20ChunkInput1051 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','R','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','R','S','T','X','D','C']
theorem raw20_chunk_checked_1051 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1051 raw20ChunkInput1051=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1051 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1051 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1051 [] raw20_chunk_checked_1051
#print axioms raw20_chunk_evidence_1051

end FullTurnCertificate
