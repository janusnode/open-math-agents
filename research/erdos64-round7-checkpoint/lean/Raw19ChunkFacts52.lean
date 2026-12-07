import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4431 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K']
theorem raw19_chunk_checked_4431 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4431 raw19ChunkInput4431=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4431 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4431 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4431 [] raw19_chunk_checked_4431
#print axioms raw19_chunk_evidence_4431

def raw19ChunkInput4457 : List Char := ['O','D','9','8','w','v','u','t','R','Q','J','K','0','B','A','O','F','R','Q','J','K','0','1','2','3','4','5','6','l','k','q','S','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','Q','R','b','a','Z','w','8','9','A','B','0','K','J','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','C','D','Y','Z','a','t','R','Q','J','K','0','1','2','O','D','R','Q','J','K','0','1','2','C','D','Y','Z','a','t']
theorem raw19_chunk_checked_4457 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4457 raw19ChunkInput4457=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4457 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4457 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4457 [] raw19_chunk_checked_4457
#print axioms raw19_chunk_evidence_4457

def raw19ChunkInput4474 : List Char := ['O','F','R','Q','J','K','0','1','2','3','4','5','6','l','p','q','S','O','F','R','Q','J','K','0','1','2','3','4','5','6','l','k','q','S','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','T','U','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','T','U','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','T','U','O','D','U','T','b','a','Z','w','8','9','A','B','X','W','V','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','V','W','X','B','0','1','2','C','D','Y','Z','T','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','T','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','T','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','T','U','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','F','R','Q','J','K','0','1','2','3','4','5','6','l','p','q','S','O','F','R','Q','J','K','0','1','2','3','4','5','6','l','k','q','S','O','D','V','W','X','B','0','1','2','C','D','Y','t','T','U','O','D','V','W','X','B','0','1','2','C','D','Y','t','T','U']
theorem raw19_chunk_checked_4474 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4474 raw19ChunkInput4474=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4474 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4474 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4474 [] raw19_chunk_checked_4474
#print axioms raw19_chunk_evidence_4474

def raw19ChunkInput4503 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','u','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','t','Q','J','K']
theorem raw19_chunk_checked_4503 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4503 raw19ChunkInput4503=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4503 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4503 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4503 [] raw19_chunk_checked_4503
#print axioms raw19_chunk_evidence_4503

end FullTurnCertificate
