import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput2421 : List Char := ['C','G','0','1','2','C','D','E','r','q','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','E','r','q','k','l','6','7','8','9','A','B','C','G','0','1','2','C','D','E','r','q','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','E','r','q','k','l','6','7','8','9','A','B','C','G','0','1','2','C','D','E','r','U','T','l','6','7','8','9','A','B','C','G','0','1','2','C','D','E','r','U','T','l','6','7','8','9','A','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_2421 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2421 raw19ChunkInput2421=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2421 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2421 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2421 [] raw19_chunk_checked_2421
#print axioms raw19_chunk_evidence_2421

def raw19ChunkInput2442 : List Char := ['O','D','r','F','E','D','C','2','3','4','5','6','l','p','q','O','D','r','F','E','D','C','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_2442 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2442 raw19ChunkInput2442=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2442 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2442 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2442 [] raw19_chunk_checked_2442
#print axioms raw19_chunk_evidence_2442

def raw19ChunkInput2451 : List Char := ['O','D','r','F','E','D','C','2','3','4','5','6','l','p','q','O','D','r','F','E','D','C','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_2451 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2451 raw19ChunkInput2451=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2451 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2451 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2451 [] raw19_chunk_checked_2451
#print axioms raw19_chunk_evidence_2451

def raw19ChunkInput2458 : List Char := ['O','D','v','u','E','D','C','2','3','4','5','6','7','P','w','O','D','v','u','E','D','C','2','3','4','5','6','7','P','w']
theorem raw19_chunk_checked_2458 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2458 raw19ChunkInput2458=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2458 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2458 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2458 [] raw19_chunk_checked_2458
#print axioms raw19_chunk_evidence_2458

end FullTurnCertificate
