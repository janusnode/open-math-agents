import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput337 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','v','d','e','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','v','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_337 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode337 raw14ChunkInput337=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_337 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode337 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput337 [] raw14_chunk_checked_337
#print axioms raw14_chunk_evidence_337

def raw14ChunkInput344 : List Char := ['D','4','3','5','o','-','O','D','b','J','K','0','1','2','3','4','o','z','y','d','c','D','4','3','5','o','-','O','D','b','J','K','0','1','2','3','4','o','z','y','d','c']
theorem raw14_chunk_checked_344 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode344 raw14ChunkInput344=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_344 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode344 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput344 [] raw14_chunk_checked_344
#print axioms raw14_chunk_evidence_344

def raw14ChunkInput351 : List Char := ['D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','e','f','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','e','f','g']
theorem raw14_chunk_checked_351 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode351 raw14ChunkInput351=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_351 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode351 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput351 [] raw14_chunk_checked_351
#print axioms raw14_chunk_evidence_351

def raw14ChunkInput358 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','c','d','e','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','c','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_358 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode358 raw14ChunkInput358=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_358 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode358 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput358 [] raw14_chunk_checked_358
#print axioms raw14_chunk_evidence_358

end FullTurnCertificate
