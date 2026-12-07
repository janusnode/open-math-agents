import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput281 : List Char := ['D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','e','f','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','e','f','g']
theorem raw14_chunk_checked_281 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode281 raw14ChunkInput281=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_281 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode281 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput281 [] raw14_chunk_checked_281
#print axioms raw14_chunk_evidence_281

def raw14ChunkInput288 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','v','f','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','v','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_288 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode288 raw14ChunkInput288=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_288 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode288 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput288 [] raw14_chunk_checked_288
#print axioms raw14_chunk_evidence_288

def raw14ChunkInput295 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','v','f','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','v','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_295 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode295 raw14ChunkInput295=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_295 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode295 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput295 [] raw14_chunk_checked_295
#print axioms raw14_chunk_evidence_295

def raw14ChunkInput302 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','g','f','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','g','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_302 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode302 raw14ChunkInput302=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_302 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode302 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput302 [] raw14_chunk_checked_302
#print axioms raw14_chunk_evidence_302

end FullTurnCertificate
