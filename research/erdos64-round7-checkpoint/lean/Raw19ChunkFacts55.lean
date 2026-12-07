import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4608 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','R','Q','J','K']
theorem raw19_chunk_checked_4608 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4608 raw19ChunkInput4608=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4608 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4608 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4608 [] raw19_chunk_checked_4608
#print axioms raw19_chunk_evidence_4608

def raw19ChunkInput4616 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','r','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','r','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','r','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','S','R','Q','J','K']
theorem raw19_chunk_checked_4616 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4616 raw19ChunkInput4616=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4616 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4616 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4616 [] raw19_chunk_checked_4616
#print axioms raw19_chunk_evidence_4616

def raw19ChunkInput4627 : List Char := ['O','D','A','B','0','K','J','Q','R','S','u','v','w','8','9','O','F','R','Q','J','K','0','1','2','3','4','5','6','l','k','q','r','O','D','F','G','H','I','J','Q','R','S','a','Z','Y','D','E','O','F','R','Q','J','K','0','1','2','3','4','5','6','l','k','q','r']
theorem raw19_chunk_checked_4627 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4627 raw19ChunkInput4627=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4627 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4627 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4627 [] raw19_chunk_checked_4627
#print axioms raw19_chunk_evidence_4627

def raw19ChunkInput4635 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','R','Q','J','K']
theorem raw19_chunk_checked_4635 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4635 raw19ChunkInput4635=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4635 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4635 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4635 [] raw19_chunk_checked_4635
#print axioms raw19_chunk_evidence_4635

end FullTurnCertificate
