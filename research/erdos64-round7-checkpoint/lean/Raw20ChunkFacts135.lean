import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3272 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','u','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','u','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','r','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','u','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','r','b','c','d','e','3','C','G','2','1','0','B','A','W','V','U','T','u','v','w','6','5','4','3','O','D','Q','R','S','r','Y','X','D','C','2','1','0','K','J','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','W','V','U','T','u','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','u','v','w','6','5','4','3']
theorem raw20_chunk_checked_3272 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode3272 raw20ChunkInput3272=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3272 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3272 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3272 [] raw20_chunk_checked_3272
#print axioms raw20_chunk_evidence_3272

def raw20ChunkInput3321 : List Char := ['O','D','u','Q','J','K','0','1','2','3','4','5','6','w','v','O','D','u','Q','J','K','0','1','2','3','4','5','6','w','v','O','D','Q','R','r','Z','Y','X','D','C','2','1','0','K','J','O','F','R','r','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','Q','R','r','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','F','v','u','Q','R','Z','Y','X','D','C','2','3','4','5','6','w','O','F','v','u','Q','R','Z','Y','X','D','C','2','3','4','5','6','w','O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3321 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode3321 raw20ChunkInput3321=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3321 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3321 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3321 [] raw20_chunk_checked_3321
#print axioms raw20_chunk_evidence_3321

def raw20ChunkInput3355 : List Char := ['O','F','S','R','Q','J','K','0','1','2','3','4','5','6','w','v','u','O','F','S','R','Q','J','K','0','1','2','3','4','5','6','w','v','u','O','D','Q','R','r','Z','Y','X','D','C','2','1','0','K','J','O','F','R','r','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','Q','R','r','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','F','v','u','S','R','Z','Y','X','D','C','2','3','4','5','6','w','O','F','v','u','S','R','Z','Y','X','D','C','2','3','4','5','6','w','O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3355 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode3355 raw20ChunkInput3355=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3355 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3355 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3355 [] raw20_chunk_checked_3355
#print axioms raw20_chunk_evidence_3355

def raw20ChunkInput3389 : List Char := ['C','G','2','1','0','K','J','Q','r','q','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','Q','r','q','k','l','8','7','6','5','4','3','C','G','2','1','0','K','J','Q','r','Z','a','l','8','7','6','5','4','3','C','G','2','1','0','K','J','Q','r','b','a','l','8','7','6','5','4','3','O','D','Q','r','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_3389 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode3389 raw20ChunkInput3389=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3389 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3389 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3389 [] raw20_chunk_checked_3389
#print axioms raw20_chunk_evidence_3389

end FullTurnCertificate
