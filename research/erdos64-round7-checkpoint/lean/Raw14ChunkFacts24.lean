import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1110 : List Char := ['C','G','0','B','A','9','8','7','6','5','z','y','x','w','c','b','J','K','C','G','0','1','L','M','U','V','W','X','Y','Z','t','d','c','b','J','K']
theorem raw14_chunk_checked_1110 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1110 raw14ChunkInput1110=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1110 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1110 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1110 [] raw14_chunk_checked_1110
#print axioms raw14_chunk_evidence_1110

def raw14ChunkInput1115 : List Char := ['C','G','2','3','4','5','z','y','x','b','J','I','H','G','F','E','D','C','C','G','0','1','L','M','U','V','W','X','Y','Z','t','d','c','b','J','K']
theorem raw14_chunk_checked_1115 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1115 raw14ChunkInput1115=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1115 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1115 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1115 [] raw14_chunk_checked_1115
#print axioms raw14_chunk_evidence_1115

def raw14ChunkInput1120 : List Char := ['C','G','0','1','2','3','4','5','z','y','x','w','e','d','c','b','J','K','C','G','0','1','2','3','4','5','z','y','x','w','e','d','c','b','J','K']
theorem raw14_chunk_checked_1120 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1120 raw14ChunkInput1120=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1120 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1120 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1120 [] raw14_chunk_checked_1120
#print axioms raw14_chunk_evidence_1120

def raw14ChunkInput1125 : List Char := ['C','G','0','1','2','3','4','5','z','y','x','f','e','d','c','b','J','K','C','G','0','1','2','3','4','5','z','y','x','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_1125 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1125 raw14ChunkInput1125=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1125 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1125 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1125 [] raw14_chunk_checked_1125
#print axioms raw14_chunk_evidence_1125

end FullTurnCertificate
