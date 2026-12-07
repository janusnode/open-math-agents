import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1090 : List Char := ['C','W','0','1','2','3','4','5','6','7','8','9','A','h','g','f','t','s','a','Z','Y','X','W','V','U','M','N','O','P','Q','R','S','T','B','C','G','0','1','L','M','U','V','W','X','Y','Z','t','f','g','h','A','B']
theorem raw14_chunk_checked_1090 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1090 raw14ChunkInput1090=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1090 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1090 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1090 [] raw14_chunk_checked_1090
#print axioms raw14_chunk_evidence_1090

def raw14ChunkInput1095 : List Char := ['O','F','f','e','d','w','x','y','z','5','6','7','8','9','A','h','g','O','D','h','A','B','0','1','2','3','a','Z','t','e','f','g']
theorem raw14_chunk_checked_1095 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1095 raw14ChunkInput1095=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1095 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1095 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1095 [] raw14_chunk_checked_1095
#print axioms raw14_chunk_evidence_1095

def raw14ChunkInput1100 : List Char := ['O','D','h','A','B','0','1','2','3','a','s','t','e','f','g','O','D','h','A','B','0','1','2','3','a','Z','t','e','f','g']
theorem raw14_chunk_checked_1100 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1100 raw14ChunkInput1100=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1100 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1100 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1100 [] raw14_chunk_checked_1100
#print axioms raw14_chunk_evidence_1100

def raw14ChunkInput1105 : List Char := ['O','D','g','f','w','x','y','z','5','6','7','8','9','A','h','O','D','h','A','B','0','1','2','3','a','Z','t','e','f','g']
theorem raw14_chunk_checked_1105 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode1105 raw14ChunkInput1105=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1105 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode1105 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1105 [] raw14_chunk_checked_1105
#print axioms raw14_chunk_evidence_1105

end FullTurnCertificate
