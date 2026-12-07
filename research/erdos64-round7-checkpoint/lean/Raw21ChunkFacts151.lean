import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3972 : List Char := ['C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','S','8','j','i','R','S','w','v','u','k','S','6','v','w','S','R','i','j','S','6','i','R','S','w','v','j','S','4','w','S','R','i','S','4','R','S','w','i','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','S','6','v','w','S','R','i','j','S','4','R','S','w','i','S','4','w','S','R','i','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','S','4','R','S','w','i','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','S','4','R','S','w','i','C','G','0','1','2','3','4','5','-','z','T','S','w','v','Z','a','A','B','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','T','S','w','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','T','S','w','v','Z','a','A','B','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','B','0','1','L','Q','R','S','w','v','Y','Z','a','A','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','T','S','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','T','S','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','T','S','w','Y','Z','a','A','B','S','8','i','j','k','Z','Y','w','S','R','C','G','0','1','2','3','4','5','-','z','T','S','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','T','S','w','Y','Z','a','A','B','S','8','k','j','i','R','S','w','Y','X','C','G','0','1','2','3','4','5','-','z','T','S','w','Y','Z','a','A','B']
theorem raw21_chunk_checked_3972 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport4
      raw21ChunkPlan4 raw21ChunkNode3972 raw21ChunkInput3972=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3972 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode3972 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3972 [] raw21_chunk_checked_3972
#print axioms raw21_chunk_evidence_3972

def raw21ChunkInput4056 : List Char := []
theorem raw21_chunk_checked_4056 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport3
      raw21ChunkPlan3 raw21ChunkNode4056 raw21ChunkInput4056=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4056 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport3 raw21ChunkPlan3 raw21ChunkNode4056 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4056 [] raw21_chunk_checked_4056
#print axioms raw21_chunk_evidence_4056

def raw21ChunkInput4063 : List Char := []
theorem raw21_chunk_checked_4063 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport3
      raw21ChunkPlan3 raw21ChunkNode4063 raw21ChunkInput4063=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4063 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport3 raw21ChunkPlan3 raw21ChunkNode4063 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4063 [] raw21_chunk_checked_4063
#print axioms raw21_chunk_evidence_4063

def raw21ChunkInput4070 : List Char := []
theorem raw21_chunk_checked_4070 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport3
      raw21ChunkPlan3 raw21ChunkNode4070 raw21ChunkInput4070=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4070 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport3 raw21ChunkPlan3 raw21ChunkNode4070 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4070 [] raw21_chunk_checked_4070
#print axioms raw21_chunk_evidence_4070

end FullTurnCertificate
