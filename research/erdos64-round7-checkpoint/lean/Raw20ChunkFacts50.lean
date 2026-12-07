import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1030 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','R','S','T','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','R','S','T','d','e','3']
theorem raw20_chunk_checked_1030 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1030 raw20ChunkInput1030=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1030 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1030 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1030 [] raw20_chunk_checked_1030
#print axioms raw20_chunk_evidence_1030

def raw20ChunkInput1033 : List Char := ['O','F','R','S','T','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','T','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_1033 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1033 raw20ChunkInput1033=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1033 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1033 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1033 [] raw20_chunk_checked_1033
#print axioms raw20_chunk_evidence_1033

def raw20ChunkInput1036 : List Char := ['O','H','l','p','q','b','a','Z','Y','X','D','C','2','1','0','B','A','9','8','O','H','l','k','q','b','a','Z','Y','X','D','C','2','1','0','B','A','9','8']
theorem raw20_chunk_checked_1036 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1036 raw20ChunkInput1036=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1036 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1036 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1036 [] raw20_chunk_checked_1036
#print axioms raw20_chunk_evidence_1036

def raw20ChunkInput1039 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1039 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1039 raw20ChunkInput1039=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1039 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1039 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1039 [] raw20_chunk_checked_1039
#print axioms raw20_chunk_evidence_1039

end FullTurnCertificate
