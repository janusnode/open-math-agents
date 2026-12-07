import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4734 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','u','t','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','t','I','J','K']
theorem raw19_chunk_checked_4734 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4734 raw19ChunkInput4734=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4734 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4734 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4734 [] raw19_chunk_checked_4734
#print axioms raw19_chunk_evidence_4734

def raw19ChunkInput4741 : List Char := ['C','G','0','1','2','C','D','E','F','G','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','k','l','6','7','8','9','A','B','S','6','F','E','D','Y','t','s','S','6','F','E','D','Y','t','s']
theorem raw19_chunk_checked_4741 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4741 raw19ChunkInput4741=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4741 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4741 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4741 [] raw19_chunk_checked_4741
#print axioms raw19_chunk_evidence_4741

def raw19ChunkInput4751 : List Char := ['C','G','0','1','2','C','D','E','F','G','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','k','l','6','7','8','9','A','B','S','4','E','D','Y','t','S','4','D','Y','t','E']
theorem raw19_chunk_checked_4751 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4751 raw19ChunkInput4751=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4751 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4751 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4751 [] raw19_chunk_checked_4751
#print axioms raw19_chunk_evidence_4751

def raw19ChunkInput4761 : List Char := ['O','D','I','J','K','0','1','2','3','4','5','6','l','p','H','O','D','2','C','D','E','F','G','H','k','l','6','5','4','3']
theorem raw19_chunk_checked_4761 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4761 raw19ChunkInput4761=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4761 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4761 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4761 [] raw19_chunk_checked_4761
#print axioms raw19_chunk_evidence_4761

end FullTurnCertificate
