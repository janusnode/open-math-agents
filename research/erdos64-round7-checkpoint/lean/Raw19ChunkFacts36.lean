import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput2584 : List Char := ['D','J','I','K','Q','u','D','J','I','K','Q','u','C','G','7','8','9','A','B','X','W','V','U','T','S','R','Q','v','w','P','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','q','r','K']
theorem raw19_chunk_checked_2584 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2584 raw19ChunkInput2584=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2584 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2584 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2584 [] raw19_chunk_checked_2584
#print axioms raw19_chunk_evidence_2584

def raw19ChunkInput2596 : List Char := ['C','G','1','2','C','D','E','F','G','H','I','v','w','P','O','N','M','L','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','q','r','K']
theorem raw19_chunk_checked_2596 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2596 raw19ChunkInput2596=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2596 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2596 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2596 [] raw19_chunk_checked_2596
#print axioms raw19_chunk_evidence_2596

def raw19ChunkInput2603 : List Char := ['C','G','0','1','2','C','D','Y','r','q','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','r','q','k','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','q','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','q','k','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','r','S','T','l','6','7','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','C','D','Y','r','U','T','l','6','7','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','U','V','W','X','B','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_2603 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2603 raw19ChunkInput2603=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2603 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2603 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2603 [] raw19_chunk_checked_2603
#print axioms raw19_chunk_evidence_2603

def raw19ChunkInput2651 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K']
theorem raw19_chunk_checked_2651 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2651 raw19ChunkInput2651=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2651 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2651 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2651 [] raw19_chunk_checked_2651
#print axioms raw19_chunk_evidence_2651

end FullTurnCertificate
