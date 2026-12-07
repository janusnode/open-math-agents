import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput527 : List Char := ['O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','D','v','u','Y','D','C','2','3','4','5','6','7','P','w','O','D','v','u','Y','D','C','2','3','4','5','6','7','P','w','O','D','S','Z','Y','D','C','2','3','4','5','6','l','p','T','O','D','S','Z','Y','D','C','2','3','4','5','6','l','k','T','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','D','S','s','Y','D','C','2','3','4','5','6','l','p','T','O','D','S','s','Y','D','C','2','3','4','5','6','l','k','T','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U']
theorem raw19_chunk_checked_527 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode527 raw19ChunkInput527=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_527 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode527 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput527 [] raw19_chunk_checked_527
#print axioms raw19_chunk_evidence_527

def raw19ChunkInput571 : List Char := ['O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U']
theorem raw19_chunk_checked_571 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode571 raw19ChunkInput571=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_571 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode571 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput571 [] raw19_chunk_checked_571
#print axioms raw19_chunk_evidence_571

def raw19ChunkInput588 : List Char := ['O','D','8','7','6','l','p','T','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U','O','D','v','u','Y','D','C','2','3','4','5','6','7','P','w','O','D','v','u','Y','D','C','2','3','4','5','6','7','P','w','O','D','U','Z','Y','D','C','2','3','4','5','6','l','p','T','O','D','U','Z','Y','D','C','2','3','4','5','6','l','k','T','O','D','8','7','6','l','p','T','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','s','U','O','D','8','7','6','l','p','T','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','s','U','O','D','e','d','c','b','a','s','U','T','p','l','6','5','4','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','2','C','D','Y','Z','s','U','V','W','X','B','0','1','O','D','V','W','X','B','0','1','2','C','D','Y','Z','s','U','O','D','2','C','D','Y','Z','s','U','V','W','X','B','0','1','O','D','V','W','X','B','0','1','2','C','D','Y','Z','s','U','O','D','3','2','C','D','Y','s','U','T','p','l','6','5','4','O','D','U','s','Y','D','C','2','3','4','5','6','l','k','T','O','D','8','7','6','l','p','T','U','V','W','X','B','A','9','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','D','2','C','D','Y','t','s','U','V','W','X','B','0','1','O','D','V','W','X','B','0','1','2','C','D','Y','t','s','U']
theorem raw19_chunk_checked_588 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode588 raw19ChunkInput588=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_588 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode588 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput588 [] raw19_chunk_checked_588
#print axioms raw19_chunk_evidence_588

def raw19ChunkInput632 : List Char := ['O','F','V','W','X','B','0','1','2','3','4','5','6','l','p','T','U','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','D','W','X','B','0','1','2','3','4','e','d','c','b','V','O','D','W','X','B','0','1','2','3','4','e','d','c','b','V','O','D','W','X','B','0','1','2','3','4','e','d','c','b','V','O','D','W','X','B','0','1','2','3','4','e','d','c','b','V','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','t','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','t']
theorem raw19_chunk_checked_632 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode632 raw19ChunkInput632=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_632 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode632 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput632 [] raw19_chunk_checked_632
#print axioms raw19_chunk_evidence_632

end FullTurnCertificate
