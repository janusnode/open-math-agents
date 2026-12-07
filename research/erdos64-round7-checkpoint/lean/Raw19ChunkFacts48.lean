import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4063 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','u','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','t','Q','J','K']
theorem raw19_chunk_checked_4063 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4063 raw19ChunkInput4063=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4063 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4063 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4063 [] raw19_chunk_checked_4063
#print axioms raw19_chunk_evidence_4063

def raw19ChunkInput4077 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','O','D','v','u','Y','D','C','2','3','4','5','6','7','8','w','O','D','G','H','I','J','Q','R','S','T','Z','Y','D','E','F','O','D','T','Z','Y','D','C','2','3','4','5','6','l','p','S','O','D','G','H','I','J','Q','R','S','T','Z','Y','D','E','F','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','d','c','b','a','s','T','S','k','l','6','5','4','e','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','O','D','T','s','Y','D','C','2','3','4','5','6','l','p','S','O','D','G','H','I','J','Q','R','S','T','s','Y','D','E','F','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_4077 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4077 raw19ChunkInput4077=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4077 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4077 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4077 [] raw19_chunk_checked_4077
#print axioms raw19_chunk_evidence_4077

def raw19ChunkInput4127 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','d','c','b','a','U','T','S','k','l','6','5','4','e','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_4127 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4127 raw19ChunkInput4127=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4127 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4127 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4127 [] raw19_chunk_checked_4127
#print axioms raw19_chunk_evidence_4127

def raw19ChunkInput4153 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','s','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','s','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','s','O','D','Q','s','b','a','Z','w','8','9','A','B','0','K','J','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R']
theorem raw19_chunk_checked_4153 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4153 raw19ChunkInput4153=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4153 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4153 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4153 [] raw19_chunk_checked_4153
#print axioms raw19_chunk_evidence_4153

end FullTurnCertificate
