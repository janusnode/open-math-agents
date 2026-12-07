import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput4 : List Char := ['D','4','3','5','o','-','C','W','0','1','L','M','U','V','W','X','Y','Z','a','s','t','u','v','w','x','y','z','o','4','3','2','C','D','E','F','G','H','I','J','K','C','W','0','1','L','M','U','V','W','X','Y','Z','a','s','t','u','v','k','l','m','n','o','4','3','2','C','D','E','F','G','H','I','J','K','D','4','3','5','o','-','C','W','0','1','L','M','U','V','W','X','Y','Z','t','u','v','w','x','y','z','o','n','m','l','k','j','i','D','E','F','G','H','I','J','K','C','W','0','1','L','M','U','V','W','X','Y','Z','t','u','v','k','j','i','D','E','F','G','H','I','J','b','c','d','e','f','g','h','A','B','D','4','3','5','o','-','C','W','0','1','L','M','U','V','x','y','z','o','n','m','l','k','j','i','D','E','F','G','H','I','J','b','c','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_4 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode4 raw14ChunkInput4=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_4 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode4 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput4 [] raw14_chunk_checked_4
#print axioms raw14_chunk_evidence_4

def raw14ChunkInput16 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','w','v','d','c','b','J','K','C','G','0','1','2','3','4','o','n','m','l','k','v','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','w','v','d','c','b','J','K','C','G','0','1','2','3','4','o','n','m','l','k','v','d','c','b','J','K']
theorem raw14_chunk_checked_16 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode16 raw14ChunkInput16=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_16 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode16 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput16 [] raw14_chunk_checked_16
#print axioms raw14_chunk_evidence_16

def raw14ChunkInput25 : List Char := ['D','4','3','5','o','-','C','G','2','3','a','s','e','d','c','b','J','I','H','G','F','E','D','C','C','G','0','1','2','C','D','i','j','k','c','d','e','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','e','d','c','b','J','K','C','G','0','1','2','C','D','i','j','k','c','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_25 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode25 raw14ChunkInput25=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_25 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode25 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput25 [] raw14_chunk_checked_25
#print axioms raw14_chunk_evidence_25

def raw14ChunkInput34 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','w','v','f','g','h','A','B','C','G','0','1','2','3','4','o','n','m','l','k','v','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','w','v','f','g','h','A','B','C','G','0','1','2','3','4','o','n','m','l','k','v','f','g','h','A','B']
theorem raw14_chunk_checked_34 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode34 raw14ChunkInput34=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_34 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode34 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput34 [] raw14_chunk_checked_34
#print axioms raw14_chunk_evidence_34

end FullTurnCertificate
