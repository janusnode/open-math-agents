import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3725 : List Char := ['O','F','8','l','p','q','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','q','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_3725 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3725 raw20ChunkInput3725=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3725 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3725 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3725 [] raw20_chunk_checked_3725
#print axioms raw20_chunk_evidence_3725

def raw20ChunkInput3728 : List Char := ['O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_3728 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3728 raw20ChunkInput3728=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3728 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3728 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3728 [] raw20_chunk_checked_3728
#print axioms raw20_chunk_evidence_3728

def raw20ChunkInput3731 : List Char := ['O','D','9','8','l','p','q','X','D','C','2','1','0','B','A','O','D','9','8','l','k','q','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3731 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3731 raw20ChunkInput3731=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3731 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3731 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3731 [] raw20_chunk_checked_3731
#print axioms raw20_chunk_evidence_3731

def raw20ChunkInput3734 : List Char := ['C','G','2','3','4','5','6','w','v','Q','J','I','H','G','F','E','D','C','C','G','2','3','4','5','6','w','v','Q','J','I','H','G','F','E','D','C','C','G','2','1','0','K','J','Q','R','s','r','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','W','V','U','T','S','R','s','Y','X','D','C','C','G','2','1','0','K','J','Q','R','s','r','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','s','c','d','e','3','O','D','Q','R','s','r','Y','X','D','C','2','1','0','K','J','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','O','D','Q','R','s','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','s','Z','Y','X','D','C','2','1','0','K','J','O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','R','s','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','Q','R','s','Z','Y','X','D','C','2','1','0','K','J','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','W','V','U','T','S','R','s','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','s','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','b','c','d','e','3','C','G','2','1','0','B','A','W','V','U','T','S','R','b','c','d','e','3','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C']
theorem raw20_chunk_checked_3734 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode3734 raw20ChunkInput3734=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3734 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3734 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3734 [] raw20_chunk_checked_3734
#print axioms raw20_chunk_evidence_3734

end FullTurnCertificate
