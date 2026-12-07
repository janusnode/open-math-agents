import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput43 : List Char := ['D','4','3','5','o','-','C','G','2','3','a','s','e','d','c','b','J','I','H','G','F','E','D','C','C','G','0','1','2','C','D','i','j','k','g','f','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','e','d','c','b','J','K','C','G','0','1','2','C','D','i','j','k','g','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_43 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode43 raw14ChunkInput43=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_43 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode43 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput43 [] raw14_chunk_checked_43
#print axioms raw14_chunk_evidence_43

def raw14ChunkInput52 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','w','e','d','c','b','J','K','C','G','0','1','2','3','4','o','n','m','l','k','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','w','e','d','c','b','J','K','C','G','0','1','2','3','4','o','n','m','l','k','e','d','c','b','J','K']
theorem raw14_chunk_checked_52 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode52 raw14ChunkInput52=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_52 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode52 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput52 [] raw14_chunk_checked_52
#print axioms raw14_chunk_evidence_52

def raw14ChunkInput61 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','d','e','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_61 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode61 raw14ChunkInput61=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_61 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode61 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput61 [] raw14_chunk_checked_61
#print axioms raw14_chunk_evidence_61

def raw14ChunkInput68 : List Char := ['D','4','3','5','o','-','C','W','0','1','2','3','4','5','6','7','8','9','A','h','g','f','t','s','a','Z','Y','X','W','V','U','M','N','O','P','Q','R','S','T','B','C','G','0','1','2','C','D','i','j','k','g','f','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','t','f','g','h','A','B','C','G','0','1','2','C','D','i','j','k','g','f','e','d','c','b','J','K']
theorem raw14_chunk_checked_68 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport4
      raw14ChunkPlan4 raw14ChunkNode68 raw14ChunkInput68=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_68 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14ChunkNode68 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput68 [] raw14_chunk_checked_68
#print axioms raw14_chunk_evidence_68

end FullTurnCertificate
