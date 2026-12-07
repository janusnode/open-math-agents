import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput2070 : List Char := ['O','D','I','J','K','0','1','2','3','4','5','6','l','p','H','O','D','2','C','D','E','F','G','H','k','l','6','5','4','3','S','4','s','Q','J','I','S','4','J','I','s','Q','S','4','s','Q','J','I','S','4','J','I','s','Q','S','6','J','Q','R','t','s','I','S','6','Q','J','I','s','t','R']
theorem raw19_chunk_checked_2070 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2070 raw19ChunkInput2070=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2070 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2070 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2070 [] raw19_chunk_checked_2070
#print axioms raw19_chunk_evidence_2070

def raw19ChunkInput2094 : List Char := ['O','D','I','J','K','0','1','2','3','4','5','6','l','p','H','O','D','2','C','D','E','F','G','H','k','l','6','5','4','3','O','D','I','J','K','0','1','2','3','4','5','6','l','p','H','O','D','2','C','D','E','F','G','H','k','l','6','5','4','3']
theorem raw19_chunk_checked_2094 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2094 raw19ChunkInput2094=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2094 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2094 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2094 [] raw19_chunk_checked_2094
#print axioms raw19_chunk_evidence_2094

def raw19ChunkInput2106 : List Char := ['O','D','I','J','K','0','1','2','3','4','5','6','l','p','H','O','D','2','C','D','E','F','G','H','k','l','6','5','4','3']
theorem raw19_chunk_checked_2106 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2106 raw19ChunkInput2106=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2106 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2106 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2106 [] raw19_chunk_checked_2106
#print axioms raw19_chunk_evidence_2106

def raw19ChunkInput2115 : List Char := ['O','D','I','J','K','0','1','2','3','4','5','6','l','p','H','O','D','2','C','D','E','F','G','H','k','l','6','5','4','3']
theorem raw19_chunk_checked_2115 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2115 raw19ChunkInput2115=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2115 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2115 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2115 [] raw19_chunk_checked_2115
#print axioms raw19_chunk_evidence_2115

end FullTurnCertificate
