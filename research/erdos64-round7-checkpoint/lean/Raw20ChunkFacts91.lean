import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1531 : List Char := ['O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1531 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1531 raw20ChunkInput1531=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1531 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1531 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1531 [] raw20_chunk_checked_1531
#print axioms raw20_chunk_evidence_1531

def raw20ChunkInput1534 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','R','S','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','R','S','Y','X','D','C']
theorem raw20_chunk_checked_1534 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1534 raw20ChunkInput1534=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1534 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1534 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1534 [] raw20_chunk_checked_1534
#print axioms raw20_chunk_evidence_1534

def raw20ChunkInput1539 : List Char := ['C','G','1','0','B','A','W','V','U','T','S','R','w','P','O','N','M','L','C','G','1','0','B','A','W','V','U','T','S','R','w','P','O','N','M','L']
theorem raw20_chunk_checked_1539 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1539 raw20ChunkInput1539=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1539 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1539 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1539 [] raw20_chunk_checked_1539
#print axioms raw20_chunk_evidence_1539

def raw20ChunkInput1542 : List Char := ['C','G','2','1','0','K','J','Q','t','s','r','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1542 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1542 raw20ChunkInput1542=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1542 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1542 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1542 [] raw20_chunk_checked_1542
#print axioms raw20_chunk_evidence_1542

end FullTurnCertificate
