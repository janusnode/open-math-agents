import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1552 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_1552 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1552 raw20ChunkInput1552=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1552 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1552 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1552 [] raw20_chunk_checked_1552
#print axioms raw20_chunk_evidence_1552

def raw20ChunkInput1554 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_1554 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1554 raw20ChunkInput1554=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1554 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1554 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1554 [] raw20_chunk_checked_1554
#print axioms raw20_chunk_evidence_1554

def raw20ChunkInput1556 : List Char := ['C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1556 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1556 raw20ChunkInput1556=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1556 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1556 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1556 [] raw20_chunk_checked_1556
#print axioms raw20_chunk_evidence_1556

def raw20ChunkInput1558 : List Char := ['C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1558 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1558 raw20ChunkInput1558=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1558 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1558 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1558 [] raw20_chunk_checked_1558
#print axioms raw20_chunk_evidence_1558

end FullTurnCertificate
