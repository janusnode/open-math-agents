import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1041 : List Char := ['D','4','3','5','o','-','C','G','0','B','A','9','8','7','6','5','4','o','z','y','H','I','J','K','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','v','I','J','K']
theorem raw14_chunk_checked_1041 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport2
      raw14ChunkPlan2 raw14ChunkNode1041 raw14ChunkInput1041=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1041 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14ChunkNode1041 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1041 [] raw14_chunk_checked_1041
#print axioms raw14_chunk_evidence_1041

def raw14ChunkInput1053 : List Char := ['C','W','0','1','L','M','U','V','W','X','Y','Z','a','s','t','u','v','w','x','y','z','5','4','3','2','C','D','E','F','G','H','I','J','K','C','W','0','1','L','M','U','V','W','X','Y','Z','t','u','v','w','x','y','z','5','6','7','8','9','A','h','g','f','e','d','c','b','J','K','C','G','0','1','L','M','U','V','x','y','z','5','6','7','8','9','A','B']
theorem raw14_chunk_checked_1053 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1053 raw14ChunkInput1053=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1053 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1053 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1053 [] raw14_chunk_checked_1053
#print axioms raw14_chunk_evidence_1053

def raw14ChunkInput1060 : List Char := ['C','G','0','1','2','3','4','5','z','y','x','w','v','d','c','b','J','K','C','G','0','1','2','3','4','5','z','y','x','w','v','d','c','b','J','K']
theorem raw14_chunk_checked_1060 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1060 raw14ChunkInput1060=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1060 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1060 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1060 [] raw14_chunk_checked_1060
#print axioms raw14_chunk_evidence_1060

def raw14ChunkInput1065 : List Char := ['C','G','0','B','A','9','8','7','6','5','z','y','x','w','c','b','J','K','C','G','0','1','L','M','U','V','W','X','Y','Z','e','d','c','b','J','K']
theorem raw14_chunk_checked_1065 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1065 raw14ChunkInput1065=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1065 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1065 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1065 [] raw14_chunk_checked_1065
#print axioms raw14_chunk_evidence_1065

end FullTurnCertificate
