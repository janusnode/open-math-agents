import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1560 : List Char := ['C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1560 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1560 raw20ChunkInput1560=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1560 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1560 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1560 [] raw20_chunk_checked_1560
#print axioms raw20_chunk_evidence_1560

def raw20ChunkInput1562 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1562 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1562 raw20ChunkInput1562=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1562 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1562 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1562 [] raw20_chunk_checked_1562
#print axioms raw20_chunk_evidence_1562

def raw20ChunkInput1565 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1565 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1565 raw20ChunkInput1565=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1565 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1565 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1565 [] raw20_chunk_checked_1565
#print axioms raw20_chunk_evidence_1565

def raw20ChunkInput1568 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1568 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1568 raw20ChunkInput1568=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1568 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1568 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1568 [] raw20_chunk_checked_1568
#print axioms raw20_chunk_evidence_1568

end FullTurnCertificate
