import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4768 : List Char := ['O','D','I','J','K','0','1','2','3','4','5','6','l','p','H','O','D','2','C','D','E','F','G','H','k','l','6','5','4','3']
theorem raw19_chunk_checked_4768 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4768 raw19ChunkInput4768=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4768 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4768 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4768 [] raw19_chunk_checked_4768
#print axioms raw19_chunk_evidence_4768

def raw19ChunkInput4775 : List Char := ['O','D','I','J','K','0','1','2','3','4','5','6','l','p','H','O','D','2','C','D','E','F','G','H','k','l','6','5','4','3']
theorem raw19_chunk_checked_4775 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4775 raw19ChunkInput4775=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4775 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4775 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4775 [] raw19_chunk_checked_4775
#print axioms raw19_chunk_evidence_4775

def raw19ChunkInput4782 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','u','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','R','Q','J','K']
theorem raw19_chunk_checked_4782 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4782 raw19ChunkInput4782=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4782 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4782 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4782 [] raw19_chunk_checked_4782
#print axioms raw19_chunk_evidence_4782

def raw19ChunkInput4806 : List Char := ['S','A','t','u','v','w','8','9','A','B','0','K','S','A','t','u','v','w','8','9','A','B','0','K']
theorem raw19_chunk_checked_4806 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4806 raw19ChunkInput4806=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4806 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4806 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4806 [] raw19_chunk_checked_4806
#print axioms raw19_chunk_evidence_4806

end FullTurnCertificate
