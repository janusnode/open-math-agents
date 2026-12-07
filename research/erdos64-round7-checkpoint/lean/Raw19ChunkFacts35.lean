import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput2532 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','H','I','J','K','S','4','J','Q','r','I']
theorem raw19_chunk_checked_2532 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2532 raw19ChunkInput2532=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2532 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2532 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2532 [] raw19_chunk_checked_2532
#print axioms raw19_chunk_evidence_2532

def raw19ChunkInput2546 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','G','H','I','J','K','S','4','J','Q','r','I']
theorem raw19_chunk_checked_2546 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2546 raw19ChunkInput2546=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2546 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2546 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2546 [] raw19_chunk_checked_2546
#print axioms raw19_chunk_evidence_2546

def raw19ChunkInput2560 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','p','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R']
theorem raw19_chunk_checked_2560 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2560 raw19ChunkInput2560=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2560 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2560 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2560 [] raw19_chunk_checked_2560
#print axioms raw19_chunk_evidence_2560

def raw19ChunkInput2572 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','p','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','R']
theorem raw19_chunk_checked_2572 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2572 raw19ChunkInput2572=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2572 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2572 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2572 [] raw19_chunk_checked_2572
#print axioms raw19_chunk_evidence_2572

end FullTurnCertificate
