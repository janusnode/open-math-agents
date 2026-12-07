import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3813 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','s','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','s','c','d','e','3','O','D','Q','R','s','r','Y','X','D','C','2','1','0','K','J','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','O','D','Q','R','s','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','s','Z','Y','X','D','C','2','1','0','K','J','O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','R','s','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','Q','R','s','Z','Y','X','D','C','2','1','0','K','J','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','W','V','U','T','S','R','s','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','s','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','b','c','d','e','3','C','G','2','1','0','B','A','W','V','U','T','S','R','b','c','d','e','3','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C']
theorem raw20_chunk_checked_3813 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode3813 raw20ChunkInput3813=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3813 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3813 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3813 [] raw20_chunk_checked_3813
#print axioms raw20_chunk_evidence_3813

def raw20ChunkInput3892 : List Char := ['O','D','R','Q','J','K','0','1','2','3','4','5','6','w','v','O','D','R','Q','J','K','0','1','2','3','4','5','6','w','v','O','D','Q','s','r','Z','Y','X','D','C','2','1','0','K','J','O','F','s','r','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','Q','s','r','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','s','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','s','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','s','a','Z','Y','X','D','C','2','1','0','K','J','O','F','v','R','Q','s','Z','Y','X','D','C','2','3','4','5','6','w','O','F','v','R','Q','s','Z','Y','X','D','C','2','3','4','5','6','w','O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9','O','D','Q','s','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','s','a','Z','Y','X','D','C','2','1','0','K','J','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A','O','F','v','R','Q','a','Z','Y','X','D','C','2','3','4','5','6','w','O','F','v','R','Q','a','Z','Y','X','D','C','2','3','4','5','6','w','O','F','8','l','p','q','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','q','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_3892 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode3892 raw20ChunkInput3892=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3892 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3892 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3892 [] raw20_chunk_checked_3892
#print axioms raw20_chunk_evidence_3892

def raw20ChunkInput3937 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_3937 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3937 raw20ChunkInput3937=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3937 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3937 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3937 [] raw20_chunk_checked_3937
#print axioms raw20_chunk_evidence_3937

def raw20ChunkInput3940 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_3940 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3940 raw20ChunkInput3940=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3940 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3940 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3940 [] raw20_chunk_checked_3940
#print axioms raw20_chunk_evidence_3940

end FullTurnCertificate
