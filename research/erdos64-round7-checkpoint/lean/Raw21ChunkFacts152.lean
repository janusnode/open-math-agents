import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4083 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','s','t','H','I','J','K','C','G','0','B','A','9','8','7','6','5','4','h','s','t','H','I','J','K','C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','t','H','I','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','H','I','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','H','I','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','H','I','J','K','S','4','w','I','J','U','S','4','w','I','J','U','S','4','w','I','J','U','S','4','w','I','J','U','S','6','x','w','I','J','U','V','S','6','x','w','I','J','U','V']
theorem raw21_chunk_checked_4083 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4083 raw21ChunkInput4083=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4083 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4083 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4083 [] raw21_chunk_checked_4083
#print axioms raw21_chunk_evidence_4083

def raw21ChunkInput4120 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','z','y','U','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','k','l','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','H','I','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','H','I','J','K','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_4120 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4120 raw21ChunkInput4120=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4120 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4120 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4120 [] raw21_chunk_checked_4120
#print axioms raw21_chunk_evidence_4120

def raw21ChunkInput4139 : List Char := ['C','G','0','1','2','3','4','5','-','z','y','x','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','x','T','G','H','I','J','K']
theorem raw21_chunk_checked_4139 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4139 raw21ChunkInput4139=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4139 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4139 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4139 [] raw21_chunk_checked_4139
#print axioms raw21_chunk_evidence_4139

def raw21ChunkInput4152 : List Char := ['C','G','0','1','2','3','4','5','-','z','y','x','F','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','x','F','G','H','I','J','K']
theorem raw21_chunk_checked_4152 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4152 raw21ChunkInput4152=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4152 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4152 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4152 [] raw21_chunk_checked_4152
#print axioms raw21_chunk_evidence_4152

end FullTurnCertificate
