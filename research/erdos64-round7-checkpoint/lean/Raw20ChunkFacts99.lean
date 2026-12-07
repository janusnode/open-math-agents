import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1619 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','Y','X','D','C','C','G','2','1','L','M','N','O','P','7','8','l','k','q','Y','X','D','C']
theorem raw20_chunk_checked_1619 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1619 raw20ChunkInput1619=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1619 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1619 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1619 [] raw20_chunk_checked_1619
#print axioms raw20_chunk_evidence_1619

def raw20ChunkInput1622 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','q','r','b','c','d','e','3']
theorem raw20_chunk_checked_1622 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1622 raw20ChunkInput1622=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1622 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1622 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1622 [] raw20_chunk_checked_1622
#print axioms raw20_chunk_evidence_1622

def raw20ChunkInput1625 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','Z','Y','X','D','C']
theorem raw20_chunk_checked_1625 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1625 raw20ChunkInput1625=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1625 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1625 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1625 [] raw20_chunk_checked_1625
#print axioms raw20_chunk_evidence_1625

def raw20ChunkInput1628 : List Char := []
theorem raw20_chunk_checked_1628 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport3
      raw20ChunkPlan3 raw20ChunkNode1628 raw20ChunkInput1628=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1628 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport3 raw20ChunkPlan3 raw20ChunkNode1628 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1628 [] raw20_chunk_checked_1628
#print axioms raw20_chunk_evidence_1628

end FullTurnCertificate
