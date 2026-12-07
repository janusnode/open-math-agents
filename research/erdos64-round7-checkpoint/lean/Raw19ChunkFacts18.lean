import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput1407 : List Char := ['C','G','0','1','L','M','N','O','P','w','R','S','T','U','V','W','X','B','C','G','0','1','L','M','N','O','P','w','R','S','T','U','V','W','X','B','C','G','0','1','2','C','D','Y','T','S','R','w','P','7','8','9','A','B','C','G','0','1','2','C','D','Y','T','S','R','w','P','7','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','T','S','R','Q','J','K']
theorem raw19_chunk_checked_1407 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1407 raw19ChunkInput1407=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1407 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1407 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1407 [] raw19_chunk_checked_1407
#print axioms raw19_chunk_evidence_1407

def raw19ChunkInput1418 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B']
theorem raw19_chunk_checked_1418 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1418 raw19ChunkInput1418=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1418 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1418 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1418 [] raw19_chunk_checked_1418
#print axioms raw19_chunk_evidence_1418

def raw19ChunkInput1429 : List Char := ['O','F','R','Q','J','K','0','1','2','3','4','5','6','7','P','w','v','O','F','R','Q','J','K','0','1','2','3','4','5','6','7','P','w','v','O','D','M','N','O','P','w','v','R','Q','J','K','0','1','L','O','F','R','Q','J','K','0','1','2','3','4','5','6','7','P','w','v']
theorem raw19_chunk_checked_1429 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1429 raw19ChunkInput1429=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1429 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1429 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1429 [] raw19_chunk_checked_1429
#print axioms raw19_chunk_evidence_1429

def raw19ChunkInput1437 : List Char := ['O','H','U','V','W','X','B','0','1','2','3','4','5','6','7','P','w','v','T','O','H','U','V','W','X','B','0','1','2','3','4','5','6','7','P','w','v','T','O','D','R','Q','J','K','0','1','2','C','D','Y','Z','a','S','O','D','R','Q','J','K','0','1','2','C','D','Y','Z','a','S']
theorem raw19_chunk_checked_1437 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1437 raw19ChunkInput1437=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1437 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1437 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1437 [] raw19_chunk_checked_1437
#print axioms raw19_chunk_evidence_1437

end FullTurnCertificate
