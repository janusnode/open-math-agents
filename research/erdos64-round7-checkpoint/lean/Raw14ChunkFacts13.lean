import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput393 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','v','w','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','v','w','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','Y','X','W','V','e','d','c','b','J','K']
theorem raw14_chunk_checked_393 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode393 raw14ChunkInput393=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_393 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode393 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput393 [] raw14_chunk_checked_393
#print axioms raw14_chunk_evidence_393

def raw14ChunkInput403 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','v','w','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','v','w','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','Y','X','W','V','e','d','c','b','J','K']
theorem raw14_chunk_checked_403 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode403 raw14ChunkInput403=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_403 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode403 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput403 [] raw14_chunk_checked_403
#print axioms raw14_chunk_evidence_403

def raw14ChunkInput413 : List Char := ['D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','e','f','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','e','f','g']
theorem raw14_chunk_checked_413 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode413 raw14ChunkInput413=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_413 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode413 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput413 [] raw14_chunk_checked_413
#print axioms raw14_chunk_evidence_413

def raw14ChunkInput420 : List Char := ['D','4','3','5','o','-','C','G','0','B','A','9','8','7','6','5','4','o','z','d','c','b','J','K','D','4','3','5','o','-','C','G','0','B','A','9','8','7','6','5','4','o','z','d','c','b','J','K']
theorem raw14_chunk_checked_420 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode420 raw14ChunkInput420=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_420 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode420 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput420 [] raw14_chunk_checked_420
#print axioms raw14_chunk_evidence_420

end FullTurnCertificate
