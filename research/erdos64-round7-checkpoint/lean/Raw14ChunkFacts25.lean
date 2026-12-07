import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1130 : List Char := ['C','G','0','1','2','3','4','5','z','y','x','f','e','d','c','b','J','K','C','G','0','1','2','3','4','5','z','y','x','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_1130 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1130 raw14ChunkInput1130=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1130 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1130 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1130 [] raw14_chunk_checked_1130
#print axioms raw14_chunk_evidence_1130

def raw14ChunkInput1135 : List Char := ['C','G','0','1','2','3','a','s','t','u','g','f','e','d','c','b','J','K','C','G','0','1','2','3','a','Z','t','u','g','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_1135 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1135 raw14ChunkInput1135=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1135 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1135 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1135 [] raw14_chunk_checked_1135
#print axioms raw14_chunk_evidence_1135

def raw14ChunkInput1140 : List Char := ['O','D','g','f','e','x','y','z','5','6','7','8','9','A','h','O','D','h','A','B','0','1','2','3','a','Z','t','u','f','g']
theorem raw14_chunk_checked_1140 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1140 raw14ChunkInput1140=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1140 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1140 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1140 [] raw14_chunk_checked_1140
#print axioms raw14_chunk_evidence_1140

def raw14ChunkInput1145 : List Char := ['O','D','h','A','B','0','1','2','3','a','s','t','u','f','g','O','D','h','A','B','0','1','2','3','a','Z','t','u','f','g']
theorem raw14_chunk_checked_1145 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1145 raw14ChunkInput1145=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1145 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1145 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1145 [] raw14_chunk_checked_1145
#print axioms raw14_chunk_evidence_1145

end FullTurnCertificate
