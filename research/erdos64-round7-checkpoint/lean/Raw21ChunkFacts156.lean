import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4339 : List Char := ['C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_4339 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4339 raw21ChunkInput4339=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4339 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4339 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4339 [] raw21_chunk_checked_4339
#print axioms raw21_chunk_evidence_4339

def raw21ChunkInput4356 : List Char := ['O','D','I','J','K','0','1','2','3','4','5','-','z','y','H','O','D','I','J','K','0','1','2','3','4','5','-','z','y','H','O','D','I','J','K','0','1','2','3','4','5','-','z','y','H','O','D','F','G','H','y','z','-','5','4','3','2','C','D','E','O','D','2','C','D','E','F','G','H','y','z','-','5','4','3']
theorem raw21_chunk_checked_4356 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4356 raw21ChunkInput4356=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4356 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4356 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4356 [] raw21_chunk_checked_4356
#print axioms raw21_chunk_evidence_4356

def raw21ChunkInput4369 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','z','y','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','y','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','y','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','y','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','y','I','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','m','l','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','k','l','U','J','K','C','G','0','1','2','3','4','h','s','t','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','k','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','m','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_4369 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4369 raw21ChunkInput4369=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4369 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4369 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4369 [] raw21_chunk_checked_4369
#print axioms raw21_chunk_evidence_4369

def raw21ChunkInput4394 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','m','l','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','k','l','U','J','K','C','G','0','1','2','3','4','h','s','t','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','k','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','m','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_4394 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4394 raw21ChunkInput4394=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4394 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4394 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4394 [] raw21_chunk_checked_4394
#print axioms raw21_chunk_evidence_4394

end FullTurnCertificate
