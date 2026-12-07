import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4841 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','l','k','q','F','G','H','I','J','K','S','4','E','D','Y','t','S','4','E','D','Y','t']
theorem raw19_chunk_checked_4841 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4841 raw19ChunkInput4841=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4841 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4841 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4841 [] raw19_chunk_checked_4841
#print axioms raw19_chunk_evidence_4841

def raw19ChunkInput4851 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','l','k','q','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','l','p','q','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','l','k','q','F','G','H','I','J','K']
theorem raw19_chunk_checked_4851 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4851 raw19ChunkInput4851=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4851 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4851 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4851 [] raw19_chunk_checked_4851
#print axioms raw19_chunk_evidence_4851

def raw19ChunkInput4861 : List Char := ['O','D','G','F','E','D','C','2','3','4','5','6','l','p','q','O','D','G','F','E','D','C','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_4861 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4861 raw19ChunkInput4861=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4861 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4861 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4861 [] raw19_chunk_checked_4861
#print axioms raw19_chunk_evidence_4861

def raw19ChunkInput4868 : List Char := ['O','D','G','F','E','D','C','2','3','4','5','6','l','p','q','O','D','G','F','E','D','C','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_4868 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4868 raw19ChunkInput4868=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4868 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4868 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4868 [] raw19_chunk_checked_4868
#print axioms raw19_chunk_evidence_4868

end FullTurnCertificate
