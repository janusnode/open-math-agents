import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4989 : List Char := ['O','D','r','F','E','D','C','2','3','4','5','6','l','p','q','O','D','r','F','E','D','C','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_4989 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4989 raw19ChunkInput4989=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4989 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4989 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4989 [] raw19_chunk_checked_4989
#print axioms raw19_chunk_evidence_4989

def raw19ChunkInput4996 : List Char := ['O','D','v','u','E','D','C','2','3','4','5','6','7','8','w','O','D','v','u','E','D','C','2','3','4','5','6','7','8','w']
theorem raw19_chunk_checked_4996 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4996 raw19ChunkInput4996=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4996 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4996 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4996 [] raw19_chunk_checked_4996
#print axioms raw19_chunk_evidence_4996

def raw19ChunkInput5003 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','u','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','H','I','J','K']
theorem raw19_chunk_checked_5003 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5003 raw19ChunkInput5003=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5003 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5003 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5003 [] raw19_chunk_checked_5003
#print axioms raw19_chunk_evidence_5003

def raw19ChunkInput5010 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','r','G','H','I','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','G','H','I','J','K']
theorem raw19_chunk_checked_5010 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode5010 raw19ChunkInput5010=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_5010 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode5010 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput5010 [] raw19_chunk_checked_5010
#print axioms raw19_chunk_evidence_5010

end FullTurnCertificate
