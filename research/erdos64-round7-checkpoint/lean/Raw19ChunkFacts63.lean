import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4903 : List Char := ['O','D','I','J','K','0','1','2','3','4','5','6','l','p','q','O','D','I','J','K','0','1','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_4903 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4903 raw19ChunkInput4903=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4903 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4903 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4903 [] raw19_chunk_checked_4903
#print axioms raw19_chunk_evidence_4903

def raw19ChunkInput4910 : List Char := ['O','D','I','J','K','0','1','2','3','4','5','6','l','p','q','O','D','I','J','K','0','1','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_4910 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4910 raw19ChunkInput4910=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4910 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4910 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4910 [] raw19_chunk_checked_4910
#print axioms raw19_chunk_evidence_4910

def raw19ChunkInput4917 : List Char := ['D','J','I','K','Q','q','D','J','I','K','Q','q','S','A','t','u','v','w','8','9','A','B','0','K','S','A','t','u','v','w','8','9','A','B','0','K']
theorem raw19_chunk_checked_4917 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4917 raw19ChunkInput4917=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4917 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4917 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4917 [] raw19_chunk_checked_4917
#print axioms raw19_chunk_evidence_4917

def raw19ChunkInput4929 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','u','t','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','t','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','t','I','J','K']
theorem raw19_chunk_checked_4929 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4929 raw19ChunkInput4929=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4929 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4929 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4929 [] raw19_chunk_checked_4929
#print axioms raw19_chunk_evidence_4929

end FullTurnCertificate
