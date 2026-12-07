import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4170 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','J','K','0','B','A','9','8','7','6','l','k','R','Q','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','J','K','0','B','A','9','8','7','6','l','k','R','Q','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R']
theorem raw19_chunk_checked_4170 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4170 raw19ChunkInput4170=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4170 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4170 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4170 [] raw19_chunk_checked_4170
#print axioms raw19_chunk_evidence_4170

def raw19ChunkInput4214 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','U','T','b','a','v','w','8','9','A','B','X','W','V','O','D','U','T','b','a','Z','w','8','9','A','B','X','W','V','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','C','D','Y','Z','v','w','8','9','A','B','0','1','2','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','U','T','Z','Y','v','w','8','9','A','B','X','W','V','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','U','T','Z','a','v','w','8','9','A','B','X','W','V','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','C','D','Y','Z','v','w','8','9','A','B','0','1','2','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','U','T','t','a','Z','w','8','9','A','B','X','W','V','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','U','T','t','Y','Z','w','8','9','A','B','X','W','V']
theorem raw19_chunk_checked_4214 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4214 raw19ChunkInput4214=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4214 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4214 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4214 [] raw19_chunk_checked_4214
#print axioms raw19_chunk_evidence_4214

def raw19ChunkInput4243 : List Char := ['C','G','2','3','4','5','6','l','p','Q','J','I','H','G','F','E','D','C','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','Q','J','K','C','G','0','1','2','C','D','Y','Z','a','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','Q','J','K','C','G','0','1','2','C','D','Y','Z','a','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','u','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','u','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','C','G','0','1','2','3','4','e','d','c','b','a','Z','s','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','s','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','s','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','s','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B']
theorem raw19_chunk_checked_4243 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4243 raw19ChunkInput4243=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4243 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4243 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4243 [] raw19_chunk_checked_4243
#print axioms raw19_chunk_evidence_4243

def raw19ChunkInput4278 : List Char := ['C','G','2','3','4','5','6','l','p','Q','J','I','H','G','F','E','D','C','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','C','D','Y','Z','v','w','8','9','A','B','0','1','2','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B']
theorem raw19_chunk_checked_4278 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4278 raw19ChunkInput4278=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4278 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4278 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4278 [] raw19_chunk_checked_4278
#print axioms raw19_chunk_evidence_4278

end FullTurnCertificate
