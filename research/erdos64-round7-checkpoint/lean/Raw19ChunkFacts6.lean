import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput774 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','s','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','s','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','s','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','s','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R']
theorem raw19_chunk_checked_774 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode774 raw19ChunkInput774=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_774 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode774 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput774 [] raw19_chunk_checked_774
#print axioms raw19_chunk_evidence_774

def raw19ChunkInput791 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R']
theorem raw19_chunk_checked_791 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode791 raw19ChunkInput791=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_791 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode791 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput791 [] raw19_chunk_checked_791
#print axioms raw19_chunk_evidence_791

def raw19ChunkInput835 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R']
theorem raw19_chunk_checked_835 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode835 raw19ChunkInput835=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_835 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode835 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput835 [] raw19_chunk_checked_835
#print axioms raw19_chunk_evidence_835

def raw19ChunkInput864 : List Char := ['C','G','0','1','L','M','N','O','P','w','v','u','t','s','R','Q','J','K','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','Q','J','K','C','G','0','1','2','C','D','Y','Z','a','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','Q','J','K','C','G','0','1','2','C','D','Y','Z','a','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','Q','J','K','C','G','0','1','2','C','D','Y','Z','a','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','Q','J','K','C','G','0','1','2','C','D','Y','Z','a','v','w','P','7','8','9','A','B','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','Q','J','K','C','G','0','1','2','C','D','Y','Z','w','P','7','6','l','p','Q','J','K','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','Q','J','K','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','C','G','0','1','2','3','4','e','d','c','b','a','Z','s','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','s','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','s','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','s','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','t','s','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','t','s','R','Q','J','K','C','G','0','1','2','C','D','Y','Z','w','P','7','6','l','p','Q','J','K','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','Q','J','K']
theorem raw19_chunk_checked_864 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode864 raw19ChunkInput864=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_864 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode864 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput864 [] raw19_chunk_checked_864
#print axioms raw19_chunk_evidence_864

end FullTurnCertificate
