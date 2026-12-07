import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1210 : List Char := ['C','G','0','1','2','3','a','s','t','u','v','d','e','f','g','h','A','B','C','G','0','1','2','3','a','Z','t','u','v','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_1210 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1210 raw14ChunkInput1210=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1210 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1210 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1210 [] raw14_chunk_checked_1210
#print axioms raw14_chunk_evidence_1210

def raw14ChunkInput1215 : List Char := ['O','D','g','f','e','d','y','z','5','6','7','8','9','A','h','O','D','b','J','K','0','1','2','3','4','5','z','y','d','c']
theorem raw14_chunk_checked_1215 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1215 raw14ChunkInput1215=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1215 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1215 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1215 [] raw14_chunk_checked_1215
#print axioms raw14_chunk_evidence_1215

def raw14ChunkInput1220 : List Char := ['C','G','0','1','2','3','4','5','z','y','c','d','e','f','g','h','A','B','C','G','0','1','2','3','4','5','z','y','c','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_1220 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1220 raw14ChunkInput1220=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1220 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1220 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1220 [] raw14_chunk_checked_1220
#print axioms raw14_chunk_evidence_1220

def raw14ChunkInput1225 : List Char := ['C','G','2','3','4','5','z','d','c','b','J','I','H','G','F','E','D','C','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','v','b','J','K']
theorem raw14_chunk_checked_1225 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1225 raw14ChunkInput1225=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1225 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1225 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1225 [] raw14_chunk_checked_1225
#print axioms raw14_chunk_evidence_1225

end FullTurnCertificate
