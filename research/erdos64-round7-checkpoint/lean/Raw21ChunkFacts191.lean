import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput6506 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','v','T','G','H','I','J','K','C','G','0','1','2','3','4','h','g','t','u','v','T','G','H','I','J','K','C','G','0','1','2','3','4','h','X','Y','u','v','T','G','H','I','J','K','C','G','0','1','2','3','4','5','6','z','H','G','T','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','H','G','T','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','H','G','T','v','Z','a','A','B']
theorem raw21_chunk_checked_6506 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6506 raw21ChunkInput6506=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6506 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6506 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6506 [] raw21_chunk_checked_6506
#print axioms raw21_chunk_evidence_6506

def raw21ChunkInput6542 : List Char := ['C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','S','8','u','v','w','I','J','U','V','W','S','8','W','V','U','J','I','w','m','n','S','8','W','V','U','J','I','w','m','l','S','6','v','w','I','J','U','V','S','6','v','w','I','J','U','V','S','6','v','w','I','J','U','V','S','4','w','I','J','U','S','4','w','I','J','U','S','4','w','I','J','U','S','4','w','I','J','U','S','4','w','I','J','U','S','4','w','I','J','U']
theorem raw21_chunk_checked_6542 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6542 raw21ChunkInput6542=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6542 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6542 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6542 [] raw21_chunk_checked_6542
#print axioms raw21_chunk_evidence_6542

def raw21ChunkInput6604 : List Char := []
theorem raw21_chunk_checked_6604 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport1
      raw21ChunkPlan1 raw21ChunkNode6604 raw21ChunkInput6604=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6604 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport1 raw21ChunkPlan1 raw21ChunkNode6604 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6604 [] raw21_chunk_checked_6604
#print axioms raw21_chunk_evidence_6604

end FullTurnCertificate
