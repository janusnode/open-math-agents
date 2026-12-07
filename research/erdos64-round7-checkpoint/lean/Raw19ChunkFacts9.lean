import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput1056 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','R','Q','J','K']
theorem raw19_chunk_checked_1056 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1056 raw19ChunkInput1056=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1056 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1056 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1056 [] raw19_chunk_checked_1056
#print axioms raw19_chunk_evidence_1056

def raw19ChunkInput1064 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K']
theorem raw19_chunk_checked_1064 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1064 raw19ChunkInput1064=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1064 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1064 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1064 [] raw19_chunk_checked_1064
#print axioms raw19_chunk_evidence_1064

def raw19ChunkInput1090 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','u','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','V','W','X','B']
theorem raw19_chunk_checked_1090 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1090 raw19ChunkInput1090=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1090 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1090 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1090 [] raw19_chunk_checked_1090
#print axioms raw19_chunk_evidence_1090

def raw19ChunkInput1098 : List Char := ['O','F','N','O','P','w','v','u','t','R','Q','J','K','0','1','L','M','O','F','R','Q','J','K','0','1','2','3','4','5','6','l','k','q','S','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','C','D','Y','Z','a','t','R','Q','J','K','0','1','2','O','D','R','Q','J','K','0','1','2','C','D','Y','Z','a','t']
theorem raw19_chunk_checked_1098 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1098 raw19ChunkInput1098=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1098 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1098 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1098 [] raw19_chunk_checked_1098
#print axioms raw19_chunk_evidence_1098

end FullTurnCertificate
