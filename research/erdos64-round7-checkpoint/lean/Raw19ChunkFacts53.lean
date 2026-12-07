import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4517 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','p','q','R','Q','J','K','C','G','0','1','L','M','N','O','P','7','6','l','k','q','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B']
theorem raw19_chunk_checked_4517 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4517 raw19ChunkInput4517=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4517 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4517 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4517 [] raw19_chunk_checked_4517
#print axioms raw19_chunk_evidence_4517

def raw19ChunkInput4543 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','p','q','R','Q','J','K','C','G','0','1','L','M','N','O','P','7','6','l','k','q','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B']
theorem raw19_chunk_checked_4543 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4543 raw19ChunkInput4543=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4543 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4543 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4543 [] raw19_chunk_checked_4543
#print axioms raw19_chunk_evidence_4543

def raw19ChunkInput4554 : List Char := ['O','D','9','8','w','v','u','t','R','Q','J','K','0','B','A','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','q','O','D','Q','R','b','a','Z','w','8','9','A','B','0','K','J','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','q','O','D','C','D','Y','Z','a','t','R','Q','J','K','0','1','2','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_4554 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4554 raw19ChunkInput4554=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4554 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4554 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4554 [] raw19_chunk_checked_4554
#print axioms raw19_chunk_evidence_4554

def raw19ChunkInput4571 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','p','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','q','O','D','Q','R','S','a','Z','w','8','9','A','B','0','K','J']
theorem raw19_chunk_checked_4571 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4571 raw19ChunkInput4571=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4571 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4571 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4571 [] raw19_chunk_checked_4571
#print axioms raw19_chunk_evidence_4571

end FullTurnCertificate
