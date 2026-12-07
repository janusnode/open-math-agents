import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput3564 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','T','S','R','Q','J','K','C','G','0','1','2','C','D','Y','Z','a','V','U','T','S','R','Q','J','K','C','G','0','1','2','C','D','Y','Z','a','V','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','u','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','C','G','0','1','2','3','4','e','d','c','b','a','Z','s','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','s','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B']
theorem raw19_chunk_checked_3564 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode3564 raw19ChunkInput3564=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3564 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode3564 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3564 [] raw19_chunk_checked_3564
#print axioms raw19_chunk_evidence_3564

def raw19ChunkInput3588 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R']
theorem raw19_chunk_checked_3588 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode3588 raw19ChunkInput3588=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3588 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode3588 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3588 [] raw19_chunk_checked_3588
#print axioms raw19_chunk_evidence_3588

def raw19ChunkInput3618 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','s','O','D','Q','s','b','a','Z','w','8','9','A','B','0','K','J','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R']
theorem raw19_chunk_checked_3618 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode3618 raw19ChunkInput3618=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3618 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode3618 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3618 [] raw19_chunk_checked_3618
#print axioms raw19_chunk_evidence_3618

def raw19ChunkInput3630 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R']
theorem raw19_chunk_checked_3630 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode3630 raw19ChunkInput3630=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3630 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode3630 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3630 [] raw19_chunk_checked_3630
#print axioms raw19_chunk_evidence_3630

end FullTurnCertificate
