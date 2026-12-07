import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1190 : List Char := ['C','G','0','1','2','3','a','s','t','u','v','f','e','d','c','b','J','K','C','G','0','1','2','3','a','Z','t','u','v','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_1190 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1190 raw14ChunkInput1190=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1190 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1190 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1190 [] raw14_chunk_checked_1190
#print axioms raw14_chunk_evidence_1190

def raw14ChunkInput1195 : List Char := ['C','G','0','1','2','3','a','s','t','u','v','f','e','d','c','b','J','K','C','G','0','1','2','3','a','Z','t','u','v','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_1195 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1195 raw14ChunkInput1195=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1195 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1195 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1195 [] raw14_chunk_checked_1195
#print axioms raw14_chunk_evidence_1195

def raw14ChunkInput1200 : List Char := ['O','D','g','f','e','d','y','z','5','6','7','8','9','A','h','O','D','b','J','K','0','1','2','3','4','5','z','y','d','c']
theorem raw14_chunk_checked_1200 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1200 raw14ChunkInput1200=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1200 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1200 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1200 [] raw14_chunk_checked_1200
#print axioms raw14_chunk_evidence_1200

def raw14ChunkInput1205 : List Char := ['C','G','0','1','2','3','4','5','z','y','c','d','e','f','g','h','A','B','C','G','0','1','2','3','4','5','z','y','c','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_1205 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1205 raw14ChunkInput1205=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1205 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1205 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1205 [] raw14_chunk_checked_1205
#print axioms raw14_chunk_evidence_1205

end FullTurnCertificate
