import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4360 : List Char := ['O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','q','U','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','T','U','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','U','T','b','a','Z','w','8','9','A','B','X','W','V','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','V','W','X','B','0','1','2','C','D','Y','Z','T','U','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','V','W','X','B','0','1','2','C','D','Y','Z','T','U','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','q','U','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','V','W','X','B','0','1','2','C','D','Y','t','T','U']
theorem raw19_chunk_checked_4360 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4360 raw19ChunkInput4360=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4360 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4360 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4360 [] raw19_chunk_checked_4360
#print axioms raw19_chunk_evidence_4360

def raw19ChunkInput4389 : List Char := ['O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','q','U','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','Q','R','S','a','Z','w','8','9','A','B','0','K','J']
theorem raw19_chunk_checked_4389 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4389 raw19ChunkInput4389=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4389 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4389 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4389 [] raw19_chunk_checked_4389
#print axioms raw19_chunk_evidence_4389

def raw19ChunkInput4397 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K']
theorem raw19_chunk_checked_4397 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4397 raw19ChunkInput4397=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4397 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4397 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4397 [] raw19_chunk_checked_4397
#print axioms raw19_chunk_evidence_4397

def raw19ChunkInput4423 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','R','Q','J','K']
theorem raw19_chunk_checked_4423 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4423 raw19ChunkInput4423=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4423 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4423 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4423 [] raw19_chunk_checked_4423
#print axioms raw19_chunk_evidence_4423

end FullTurnCertificate
