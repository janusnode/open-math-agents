import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput6426 : List Char := ['C','G','0','1','2','C','D','E','F','G','T','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','T','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','T','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','T','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','T','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','T','z','6','7','8','9','A','B']
theorem raw21_chunk_checked_6426 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6426 raw21ChunkInput6426=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6426 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6426 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6426 [] raw21_chunk_checked_6426
#print axioms raw21_chunk_evidence_6426

def raw21ChunkInput6443 : List Char := ['O','D','I','J','K','0','1','2','3','4','5','6','z','y','H','O','D','I','J','K','0','1','2','3','4','5','6','z','y','H','O','D','I','J','K','0','1','2','3','4','5','6','z','y','H','O','D','I','J','K','0','1','2','3','4','5','6','z','y','H','O','D','2','C','D','E','F','G','H','y','z','6','5','4','3']
theorem raw21_chunk_checked_6443 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6443 raw21ChunkInput6443=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6443 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6443 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6443 [] raw21_chunk_checked_6443
#print axioms raw21_chunk_evidence_6443

def raw21ChunkInput6456 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','s','t','u','U','J','K','C','G','0','B','A','9','8','7','6','5','4','h','l','k','u','U','J','K','C','G','0','B','A','9','8','7','6','5','4','h','l','m','u','U','J','K','C','G','0','B','A','9','8','7','6','5','4','h','s','m','l','U','J','K','C','G','0','B','A','9','8','7','6','5','4','h','s','k','l','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','m','l','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','k','l','U','J','K','C','G','0','1','2','3','4','h','s','t','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','k','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','m','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_6456 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6456 raw21ChunkInput6456=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6456 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6456 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6456 [] raw21_chunk_checked_6456
#print axioms raw21_chunk_evidence_6456

def raw21ChunkInput6481 : List Char := ['C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','z','6','7','8','9','A','B','C','G','0','1','2','3','4','h','s','t','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','k','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','l','m','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_6481 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode6481 raw21ChunkInput6481=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6481 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode6481 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6481 [] raw21_chunk_checked_6481
#print axioms raw21_chunk_evidence_6481

end FullTurnCertificate
