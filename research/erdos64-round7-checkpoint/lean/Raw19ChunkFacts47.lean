import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput3923 : List Char := ['O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','D','V','W','X','B','A','9','8','7','6','l','k','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','D','v','u','Y','D','C','2','3','4','5','6','7','8','w','O','D','v','u','Y','D','C','2','3','4','5','6','7','8','w','O','D','S','Z','Y','D','C','2','3','4','5','6','l','p','T','O','D','S','Z','Y','D','C','2','3','4','5','6','l','k','T','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','D','V','W','X','B','A','9','8','7','6','l','k','T','U','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','D','S','s','Y','D','C','2','3','4','5','6','l','p','T','O','D','S','s','Y','D','C','2','3','4','5','6','l','k','T','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U']
theorem raw19_chunk_checked_3923 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode3923 raw19ChunkInput3923=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3923 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode3923 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3923 [] raw19_chunk_checked_3923
#print axioms raw19_chunk_evidence_3923

def raw19ChunkInput3967 : List Char := ['O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','Q','R','b','a','v','w','8','9','A','B','0','K','J','O','D','Q','R','b','a','Z','w','8','9','A','B','0','K','J','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','C','D','Y','Z','v','w','8','9','A','B','0','1','2','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','D','Q','R','t','a','Z','w','8','9','A','B','0','K','J']
theorem raw19_chunk_checked_3967 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode3967 raw19ChunkInput3967=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3967 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode3967 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3967 [] raw19_chunk_checked_3967
#print axioms raw19_chunk_evidence_3967

def raw19ChunkInput3984 : List Char := ['O','D','8','w','v','u','t','s','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U','O','D','U','a','Z','Y','v','w','8','9','A','B','X','W','V','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U','O','D','v','u','Y','D','C','2','3','4','5','6','7','8','w','O','D','v','u','Y','D','C','2','3','4','5','6','7','8','w','O','D','U','Z','Y','D','C','2','3','4','5','6','l','p','T','O','D','U','Z','Y','D','C','2','3','4','5','6','l','k','T','O','D','8','w','v','a','b','s','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','s','U','O','D','8','w','Z','a','b','s','U','V','W','X','B','A','9','O','D','U','s','b','a','Z','w','8','9','A','B','X','W','V','O','D','8','w','v','Z','a','s','U','V','W','X','B','A','9','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','8','w','v','Y','Z','s','U','V','W','X','B','A','9','O','D','V','W','X','B','0','1','2','C','D','Y','Z','s','U','O','D','2','C','D','Y','Z','s','U','V','W','X','B','0','1','O','D','V','W','X','B','0','1','2','C','D','Y','Z','s','U','O','D','8','w','v','Z','Y','s','U','V','W','X','B','A','9','O','D','U','s','Y','D','C','2','3','4','5','6','l','k','T','O','D','8','w','Z','a','t','s','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','D','8','w','Z','Y','t','s','U','V','W','X','B','A','9','O','D','V','W','X','B','0','1','2','C','D','Y','t','s','U']
theorem raw19_chunk_checked_3984 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode3984 raw19ChunkInput3984=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3984 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode3984 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3984 [] raw19_chunk_checked_3984
#print axioms raw19_chunk_evidence_3984

def raw19ChunkInput4028 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','d','c','b','a','s','R','S','k','l','6','5','4','e','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_4028 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4028 raw19ChunkInput4028=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4028 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4028 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4028 [] raw19_chunk_checked_4028
#print axioms raw19_chunk_evidence_4028

end FullTurnCertificate
