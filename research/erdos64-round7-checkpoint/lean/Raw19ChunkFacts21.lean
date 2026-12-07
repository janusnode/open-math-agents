import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput1563 : List Char := ['C','G','0','1','L','M','N','O','P','w','R','S','T','U','V','W','X','B','C','G','0','1','L','M','N','O','P','w','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','f','g','S','T','U','V','W','X','B','C','G','0','1','2','C','D','Y','Z','q','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','q','k','l','6','7','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','t','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','t','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','O','D','r','Z','Y','D','C','2','3','4','5','6','l','p','q','O','D','4','5','6','7','P','w','R','S','a','b','c','d','e','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K']
theorem raw19_chunk_checked_1563 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1563 raw19ChunkInput1563=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1563 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1563 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1563 [] raw19_chunk_checked_1563
#print axioms raw19_chunk_evidence_1563

def raw19ChunkInput1590 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','O','D','r','Z','Y','D','C','2','3','4','5','6','l','p','q','O','D','r','Z','Y','D','C','2','3','4','5','6','l','k','q','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K']
theorem raw19_chunk_checked_1590 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1590 raw19ChunkInput1590=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1590 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1590 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1590 [] raw19_chunk_checked_1590
#print axioms raw19_chunk_evidence_1590

def raw19ChunkInput1617 : List Char := ['O','F','R','Q','J','K','0','1','2','3','4','5','6','7','P','w','S','O','D','1','0','K','J','Q','R','S','w','P','O','N','M','L','O','D','Q','J','K','0','1','2','3','4','e','d','f','g','R','O','D','C','D','Y','Z','a','t','R','Q','J','K','0','1','2','O','D','R','Q','J','K','0','1','2','C','D','Y','Z','a','t','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','R','O','D','r','Z','Y','D','C','2','3','4','5','6','l','p','q','O','D','r','Z','Y','D','C','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_1617 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1617 raw19ChunkInput1617=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1617 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1617 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1617 [] raw19_chunk_checked_1617
#print axioms raw19_chunk_evidence_1617

def raw19ChunkInput1635 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','r','s','t','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','s','t','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','j','i','h','g','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','Z','a','t','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','Z','a','t','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','Z','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','Z','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','q','r','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','a','b','Q','J','K']
theorem raw19_chunk_checked_1635 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1635 raw19ChunkInput1635=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1635 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1635 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1635 [] raw19_chunk_checked_1635
#print axioms raw19_chunk_evidence_1635

end FullTurnCertificate
