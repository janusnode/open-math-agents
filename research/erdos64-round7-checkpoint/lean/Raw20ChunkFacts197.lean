import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4632 : List Char := ['C','G','2','1','0','K','J','Q','r','q','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','Q','r','q','k','l','8','7','6','5','4','3','C','G','2','1','0','K','J','Q','r','Z','a','l','8','7','6','5','4','3','C','G','2','1','0','K','J','Q','r','b','a','l','8','7','6','5','4','3','O','D','Q','r','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','C','G','2','1','0','K','J','Q','R','q','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','Q','R','q','k','l','8','7','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','b','c','d','e','3','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_4632 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4632 raw20ChunkInput4632=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4632 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4632 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4632 [] raw20_chunk_checked_4632
#print axioms raw20_chunk_evidence_4632

def raw20ChunkInput4668 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','O','D','Q','r','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C']
theorem raw20_chunk_checked_4668 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4668 raw20ChunkInput4668=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4668 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4668 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4668 [] raw20_chunk_checked_4668
#print axioms raw20_chunk_evidence_4668

def raw20ChunkInput4704 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','S','8','G','F','E','D','X','r','s','t','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C']
theorem raw20_chunk_checked_4704 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4704 raw20ChunkInput4704=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4704 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4704 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4704 [] raw20_chunk_checked_4704
#print axioms raw20_chunk_evidence_4704

def raw20ChunkInput4721 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','O','D','s','r','a','Z','Y','X','D','E','F','G','H','I','t','O','D','s','b','a','Z','Y','X','D','E','F','G','H','I','t','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','O','D','s','b','a','Z','Y','X','D','E','F','G','H','I','t','O','D','s','b','a','Z','Y','X','D','E','F','G','H','I','t','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','S','4','t','Q','J','I','S','4','t','Q','J','I','S','4','J','Q','t','I','S','4','J','Q','t','I','S','4','J','Q','t','I','S','4','J','Q','t','I']
theorem raw20_chunk_checked_4721 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4721 raw20ChunkInput4721=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4721 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4721 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4721 [] raw20_chunk_checked_4721
#print axioms raw20_chunk_evidence_4721

end FullTurnCertificate
