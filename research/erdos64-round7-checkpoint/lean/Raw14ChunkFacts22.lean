import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1070 : List Char := ['C','G','0','1','2','3','4','5','z','y','x','w','v','f','g','h','A','B','C','G','0','1','2','3','4','5','z','y','x','w','v','f','g','h','A','B']
theorem raw14_chunk_checked_1070 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1070 raw14ChunkInput1070=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1070 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1070 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1070 [] raw14_chunk_checked_1070
#print axioms raw14_chunk_evidence_1070

def raw14ChunkInput1075 : List Char := ['C','G','2','3','a','s','e','d','c','b','J','I','H','G','F','E','D','C','C','G','0','1','L','M','U','V','W','X','Y','Z','e','d','c','b','J','K']
theorem raw14_chunk_checked_1075 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1075 raw14ChunkInput1075=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1075 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1075 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1075 [] raw14_chunk_checked_1075
#print axioms raw14_chunk_evidence_1075

def raw14ChunkInput1080 : List Char := ['C','G','0','1','2','3','4','5','z','y','x','w','e','d','c','b','J','K','C','G','0','1','2','3','4','5','z','y','x','w','e','d','c','b','J','K']
theorem raw14_chunk_checked_1080 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1080 raw14ChunkInput1080=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1080 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1080 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1080 [] raw14_chunk_checked_1080
#print axioms raw14_chunk_evidence_1080

def raw14ChunkInput1085 : List Char := ['C','G','0','1','2','3','4','5','z','y','x','d','e','f','g','h','A','B','C','G','0','1','2','3','4','5','z','y','x','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_1085 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1085 raw14ChunkInput1085=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1085 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1085 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1085 [] raw14_chunk_checked_1085
#print axioms raw14_chunk_evidence_1085

end FullTurnCertificate
