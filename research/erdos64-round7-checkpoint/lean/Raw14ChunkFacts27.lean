import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1170 : List Char := ['O','D','g','f','e','x','y','z','5','6','7','8','9','A','h','O','D','b','J','K','0','1','2','3','a','Z','t','u','d','c']
theorem raw14_chunk_checked_1170 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1170 raw14ChunkInput1170=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1170 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1170 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1170 [] raw14_chunk_checked_1170
#print axioms raw14_chunk_evidence_1170

def raw14ChunkInput1175 : List Char := ['C','G','0','1','2','3','a','s','t','u','c','d','e','f','g','h','A','B','C','G','0','1','2','3','a','Z','t','u','c','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_1175 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1175 raw14ChunkInput1175=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1175 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1175 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1175 [] raw14_chunk_checked_1175
#print axioms raw14_chunk_evidence_1175

def raw14ChunkInput1180 : List Char := ['C','G','0','1','2','3','4','5','z','y','x','d','e','f','g','h','A','B','C','G','0','1','2','3','4','5','z','y','x','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_1180 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1180 raw14ChunkInput1180=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1180 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1180 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1180 [] raw14_chunk_checked_1180
#print axioms raw14_chunk_evidence_1180

def raw14ChunkInput1185 : List Char := ['C','G','0','1','2','3','a','s','t','u','c','d','e','f','g','h','A','B','C','G','0','1','2','3','a','Z','t','u','c','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_1185 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1185 raw14ChunkInput1185=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1185 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1185 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1185 [] raw14_chunk_checked_1185
#print axioms raw14_chunk_evidence_1185

end FullTurnCertificate
