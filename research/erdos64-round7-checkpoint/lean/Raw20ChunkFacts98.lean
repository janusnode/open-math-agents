import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1607 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1607 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1607 raw20ChunkInput1607=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1607 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1607 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1607 [] raw20_chunk_checked_1607
#print axioms raw20_chunk_evidence_1607

def raw20ChunkInput1610 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1610 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1610 raw20ChunkInput1610=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1610 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1610 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1610 [] raw20_chunk_checked_1610
#print axioms raw20_chunk_evidence_1610

def raw20ChunkInput1613 : List Char := ['O','D','Q','t','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','t','a','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1613 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1613 raw20ChunkInput1613=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1613 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1613 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1613 [] raw20_chunk_checked_1613
#print axioms raw20_chunk_evidence_1613

def raw20ChunkInput1616 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','Y','X','D','C','C','G','2','1','L','M','N','O','P','7','8','l','k','q','Y','X','D','C']
theorem raw20_chunk_checked_1616 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1616 raw20ChunkInput1616=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1616 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1616 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1616 [] raw20_chunk_checked_1616
#print axioms raw20_chunk_evidence_1616

end FullTurnCertificate
