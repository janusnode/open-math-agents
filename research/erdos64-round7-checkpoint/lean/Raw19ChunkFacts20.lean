import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput1474 : List Char := ['O','D','1','0','K','J','Q','R','S','w','P','O','N','M','L','O','F','s','Q','J','K','0','1','2','3','4','5','6','l','k','q','r']
theorem raw19_chunk_checked_1474 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1474 raw19ChunkInput1474=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1474 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1474 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1474 [] raw19_chunk_checked_1474
#print axioms raw19_chunk_evidence_1474

def raw19ChunkInput1479 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','O','D','r','Z','Y','D','C','2','3','4','5','6','l','p','q','O','D','r','Z','Y','D','C','2','3','4','5','6','l','k','q','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K']
theorem raw19_chunk_checked_1479 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1479 raw19ChunkInput1479=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1479 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1479 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1479 [] raw19_chunk_checked_1479
#print axioms raw19_chunk_evidence_1479

def raw19ChunkInput1506 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','O','D','r','Z','Y','D','C','2','3','4','5','6','l','p','q','O','D','r','Z','Y','D','C','2','3','4','5','6','l','k','q','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_1506 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1506 raw19ChunkInput1506=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1506 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1506 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1506 [] raw19_chunk_checked_1506
#print axioms raw19_chunk_evidence_1506

def raw19ChunkInput1533 : List Char := ['O','F','R','Q','J','K','0','1','2','3','4','5','6','7','P','w','S','O','D','1','0','K','J','Q','R','S','w','P','O','N','M','L','O','F','V','W','X','B','0','1','2','3','4','e','d','f','g','T','U','O','D','V','W','X','B','0','1','2','C','D','Y','t','T','U','O','D','V','W','X','B','0','1','2','C','D','Y','t','T','U','O','F','R','Q','J','K','0','1','2','3','4','5','6','7','P','w','S','O','F','R','Q','J','K','0','1','2','3','4','5','6','7','P','w','S','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','T','U','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','T','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','T','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','T','U','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','T','U','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','T','U','O','D','r','Z','Y','D','C','2','3','4','5','6','l','p','q','O','D','r','Z','Y','D','C','2','3','4','5','6','l','k','q','O','D','r','Z','Y','D','C','2','3','4','5','6','l','p','q','O','D','r','Z','Y','D','C','2','3','4','5','6','l','k','q','O','D','V','W','X','B','0','1','2','C','D','Y','Z','T','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','T','U']
theorem raw19_chunk_checked_1533 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1533 raw19ChunkInput1533=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1533 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1533 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1533 [] raw19_chunk_checked_1533
#print axioms raw19_chunk_evidence_1533

end FullTurnCertificate
