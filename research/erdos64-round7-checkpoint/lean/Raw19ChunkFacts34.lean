import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput2497 : List Char := ['O','F','H','I','J','K','0','1','2','3','4','5','6','l','p','q','r','O','F','H','I','J','K','0','1','2','3','4','5','6','l','k','q','r']
theorem raw19_chunk_checked_2497 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2497 raw19ChunkInput2497=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2497 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2497 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2497 [] raw19_chunk_checked_2497
#print axioms raw19_chunk_evidence_2497

def raw19ChunkInput2504 : List Char := ['O','F','H','I','J','K','0','1','2','3','4','5','6','l','p','q','r','O','F','H','I','J','K','0','1','2','3','4','5','6','l','k','q','r']
theorem raw19_chunk_checked_2504 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2504 raw19ChunkInput2504=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2504 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2504 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2504 [] raw19_chunk_checked_2504
#print axioms raw19_chunk_evidence_2504

def raw19ChunkInput2513 : List Char := ['O','D','v','F','E','D','C','2','3','4','5','6','7','P','w','O','D','v','F','E','D','C','2','3','4','5','6','7','P','w']
theorem raw19_chunk_checked_2513 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2513 raw19ChunkInput2513=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2513 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2513 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2513 [] raw19_chunk_checked_2513
#print axioms raw19_chunk_evidence_2513

def raw19ChunkInput2520 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','p','q','r','I','J','K','C','G','0','1','L','M','N','O','P','7','6','l','k','q','r','I','J','K','C','G','0','1','L','M','N','O','P','7','6','l','p','q','r','I','J','K','C','G','0','1','L','M','N','O','P','7','6','l','k','q','r','I','J','K']
theorem raw19_chunk_checked_2520 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2520 raw19ChunkInput2520=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2520 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2520 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2520 [] raw19_chunk_checked_2520
#print axioms raw19_chunk_evidence_2520

end FullTurnCertificate
