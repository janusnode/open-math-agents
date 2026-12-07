import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4581 : List Char := ['O','D','2','C','D','E','F','G','H','v','w','6','5','4','3','O','D','6','5','4','3','2','C','D','E','F','G','H','v','w']
theorem raw20_chunk_checked_4581 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4581 raw20ChunkInput4581=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4581 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4581 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4581 [] raw20_chunk_checked_4581
#print axioms raw20_chunk_evidence_4581

def raw20ChunkInput4588 : List Char := ['C','G','A','9','8','7','6','w','v','I','J','Q','R','S','T','U','V','W','C','G','A','9','8','7','6','w','v','I','J','Q','R','S','T','U','V','W','C','G','2','1','0','K','J','I','H','s','r','b','a','Z','Y','X','D','C','C','G','2','1','0','K','J','I','H','s','c','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_4588 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4588 raw20ChunkInput4588=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4588 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4588 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4588 [] raw20_chunk_checked_4588
#print axioms raw20_chunk_evidence_4588

def raw20ChunkInput4602 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','G','F','E','D','C']
theorem raw20_chunk_checked_4602 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4602 raw20ChunkInput4602=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4602 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4602 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4602 [] raw20_chunk_checked_4602
#print axioms raw20_chunk_evidence_4602

def raw20ChunkInput4616 : List Char := ['O','D','2','C','D','E','F','G','H','v','w','6','5','4','3','O','D','6','5','4','3','2','C','D','E','F','G','H','v','w','O','D','r','b','a','Z','Y','X','D','E','F','G','H','I','s','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','6','5','4','3','2','C','D','E','F','G','H','v','w','O','D','6','5','4','3','2','C','D','E','F','G','H','v','w']
theorem raw20_chunk_checked_4616 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4616 raw20ChunkInput4616=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4616 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4616 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4616 [] raw20_chunk_checked_4616
#print axioms raw20_chunk_evidence_4616

end FullTurnCertificate
