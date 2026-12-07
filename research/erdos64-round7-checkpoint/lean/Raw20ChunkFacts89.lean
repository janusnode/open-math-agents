import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1507 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','R','S','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','R','S','c','d','e','3']
theorem raw20_chunk_checked_1507 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1507 raw20ChunkInput1507=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1507 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1507 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1507 [] raw20_chunk_checked_1507
#print axioms raw20_chunk_evidence_1507

def raw20ChunkInput1510 : List Char := ['O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_1510 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1510 raw20ChunkInput1510=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1510 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1510 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1510 [] raw20_chunk_checked_1510
#print axioms raw20_chunk_evidence_1510

def raw20ChunkInput1513 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','q','r','b','c','d','e','3']
theorem raw20_chunk_checked_1513 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1513 raw20ChunkInput1513=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1513 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1513 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1513 [] raw20_chunk_checked_1513
#print axioms raw20_chunk_evidence_1513

def raw20ChunkInput1516 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','R','S','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','R','S','c','d','e','3']
theorem raw20_chunk_checked_1516 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1516 raw20ChunkInput1516=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1516 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1516 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1516 [] raw20_chunk_checked_1516
#print axioms raw20_chunk_evidence_1516

end FullTurnCertificate
