import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1595 : List Char := ['C','G','2','1','0','K','J','Q','R','w','P','7','8','l','p','X','D','C','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','X','D','C']
theorem raw20_chunk_checked_1595 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1595 raw20ChunkInput1595=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1595 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1595 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1595 [] raw20_chunk_checked_1595
#print axioms raw20_chunk_evidence_1595

def raw20ChunkInput1598 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','c','d','e','3','C','G','2','1','L','M','N','O','P','7','8','l','k','q','c','d','e','3']
theorem raw20_chunk_checked_1598 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1598 raw20ChunkInput1598=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1598 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1598 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1598 [] raw20_chunk_checked_1598
#print axioms raw20_chunk_evidence_1598

def raw20ChunkInput1601 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','c','d','e','3','C','G','2','1','L','M','N','O','P','7','8','l','k','q','c','d','e','3']
theorem raw20_chunk_checked_1601 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1601 raw20ChunkInput1601=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1601 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1601 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1601 [] raw20_chunk_checked_1601
#print axioms raw20_chunk_evidence_1601

def raw20ChunkInput1604 : List Char := ['O','D','Q','t','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','t','a','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1604 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1604 raw20ChunkInput1604=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1604 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1604 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1604 [] raw20_chunk_checked_1604
#print axioms raw20_chunk_evidence_1604

end FullTurnCertificate
