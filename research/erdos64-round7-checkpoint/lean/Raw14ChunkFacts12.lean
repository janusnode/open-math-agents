import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput365 : List Char := ['D','4','3','5','o','-','C','G','0','B','A','9','8','7','6','5','4','o','z','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','v','b','J','K']
theorem raw14_chunk_checked_365 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode365 raw14ChunkInput365=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_365 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode365 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput365 [] raw14_chunk_checked_365
#print axioms raw14_chunk_evidence_365

def raw14ChunkInput372 : List Char := ['D','4','3','5','o','-','C','G','3','4','5','6','7','8','9','A','h','g','w','v','u','t','s','a','D','4','3','5','o','-','C','G','3','4','5','6','7','8','9','A','h','g','w','v','u','t','Z','a']
theorem raw14_chunk_checked_372 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode372 raw14ChunkInput372=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_372 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode372 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput372 [] raw14_chunk_checked_372
#print axioms raw14_chunk_evidence_372

def raw14ChunkInput379 : List Char := ['D','4','3','5','o','-','C','G','0','B','A','9','8','7','6','5','4','o','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','B','A','9','8','7','6','5','4','o','e','d','c','b','J','K']
theorem raw14_chunk_checked_379 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode379 raw14ChunkInput379=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_379 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode379 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput379 [] raw14_chunk_checked_379
#print axioms raw14_chunk_evidence_379

def raw14ChunkInput386 : List Char := ['D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','e','f','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','e','f','g']
theorem raw14_chunk_checked_386 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode386 raw14ChunkInput386=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_386 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode386 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput386 [] raw14_chunk_checked_386
#print axioms raw14_chunk_evidence_386

end FullTurnCertificate
