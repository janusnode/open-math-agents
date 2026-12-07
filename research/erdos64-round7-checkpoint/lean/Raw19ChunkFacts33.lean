import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput2465 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','H','I','J','K']
theorem raw19_chunk_checked_2465 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2465 raw19ChunkInput2465=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2465 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2465 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2465 [] raw19_chunk_checked_2465
#print axioms raw19_chunk_evidence_2465

def raw19ChunkInput2474 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','r','G','H','I','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','G','H','I','J','K']
theorem raw19_chunk_checked_2474 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2474 raw19ChunkInput2474=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2474 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2474 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2474 [] raw19_chunk_checked_2474
#print axioms raw19_chunk_evidence_2474

def raw19ChunkInput2481 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','r','G','H','I','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','G','H','I','J','K']
theorem raw19_chunk_checked_2481 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2481 raw19ChunkInput2481=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2481 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2481 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2481 [] raw19_chunk_checked_2481
#print axioms raw19_chunk_evidence_2481

def raw19ChunkInput2490 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','r','G','H','I','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','G','H','I','J','K']
theorem raw19_chunk_checked_2490 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2490 raw19ChunkInput2490=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2490 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2490 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2490 [] raw19_chunk_checked_2490
#print axioms raw19_chunk_evidence_2490

end FullTurnCertificate
