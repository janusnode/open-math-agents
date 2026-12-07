import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput1574 : List Char := ['C','W','0','1','L','M','U','V','W','X','Y','Z','a','s','t','u','v','9','8','7','6','5','4','3','2','C','D','E','F','G','H','I','J','K','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','v','9','A','B']
theorem raw14_chunk_checked_1574 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport1
      raw14ChunkPlan1 raw14ChunkNode1574 raw14ChunkInput1574=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1574 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport1 raw14ChunkPlan1 raw14ChunkNode1574 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1574 [] raw14_chunk_checked_1574
#print axioms raw14_chunk_evidence_1574

end FullTurnCertificate
