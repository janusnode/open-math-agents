import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput309 : List Char := ['D','4','3','5','o','-','O','D','b','J','K','0','1','2','3','4','o','z','y','d','c','D','4','3','5','o','-','O','D','b','J','K','0','1','2','3','4','o','z','y','d','c']
theorem raw14_chunk_checked_309 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode309 raw14ChunkInput309=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_309 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode309 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput309 [] raw14_chunk_checked_309
#print axioms raw14_chunk_evidence_309

def raw14ChunkInput316 : List Char := ['D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','y','f','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','y','f','g']
theorem raw14_chunk_checked_316 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode316 raw14ChunkInput316=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_316 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode316 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput316 [] raw14_chunk_checked_316
#print axioms raw14_chunk_evidence_316

def raw14ChunkInput323 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','c','d','e','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','c','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_323 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode323 raw14ChunkInput323=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_323 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode323 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput323 [] raw14_chunk_checked_323
#print axioms raw14_chunk_evidence_323

def raw14ChunkInput330 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','v','d','e','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','v','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_330 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode330 raw14ChunkInput330=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_330 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode330 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput330 [] raw14_chunk_checked_330
#print axioms raw14_chunk_evidence_330

end FullTurnCertificate
