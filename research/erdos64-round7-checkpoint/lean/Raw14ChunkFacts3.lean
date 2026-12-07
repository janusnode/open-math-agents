import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput109 : List Char := ['D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','y','x','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','y','x','g']
theorem raw14_chunk_checked_109 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode109 raw14ChunkInput109=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_109 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode109 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput109 [] raw14_chunk_checked_109
#print axioms raw14_chunk_evidence_109

def raw14ChunkInput116 : List Char := ['D','4','3','5','o','-','C','G','2','3','a','s','t','d','c','b','J','I','H','G','F','E','D','C','C','G','0','1','2','C','D','i','j','k','c','d','e','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','t','d','c','b','J','K','C','G','0','1','2','C','D','i','j','k','c','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_116 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode116 raw14ChunkInput116=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_116 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode116 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput116 [] raw14_chunk_checked_116
#print axioms raw14_chunk_evidence_116

def raw14ChunkInput125 : List Char := ['D','4','3','5','o','-','C','G','0','B','A','9','8','7','6','5','4','o','z','y','x','b','J','K','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','t','d','c','b','J','K']
theorem raw14_chunk_checked_125 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode125 raw14ChunkInput125=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_125 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode125 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput125 [] raw14_chunk_checked_125
#print axioms raw14_chunk_evidence_125

def raw14ChunkInput132 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','w','e','d','c','b','J','K','C','G','0','1','2','3','4','o','n','m','l','k','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','w','e','d','c','b','J','K','C','G','0','1','2','3','4','o','n','m','l','k','e','d','c','b','J','K']
theorem raw14_chunk_checked_132 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode132 raw14ChunkInput132=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_132 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode132 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput132 [] raw14_chunk_checked_132
#print axioms raw14_chunk_evidence_132

end FullTurnCertificate
