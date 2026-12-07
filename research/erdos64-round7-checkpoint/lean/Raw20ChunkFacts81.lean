import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1411 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','R','S','t','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','R','S','t','d','e','3']
theorem raw20_chunk_checked_1411 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1411 raw20ChunkInput1411=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1411 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1411 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1411 [] raw20_chunk_checked_1411
#print axioms raw20_chunk_evidence_1411

def raw20ChunkInput1414 : List Char := ['O','F','R','S','t','s','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','t','s','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_1414 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1414 raw20ChunkInput1414=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1414 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1414 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1414 [] raw20_chunk_checked_1414
#print axioms raw20_chunk_evidence_1414

def raw20ChunkInput1417 : List Char := ['O','D','Q','R','S','t','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','t','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1417 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1417 raw20ChunkInput1417=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1417 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1417 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1417 [] raw20_chunk_checked_1417
#print axioms raw20_chunk_evidence_1417

def raw20ChunkInput1420 : List Char := ['O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_1420 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1420 raw20ChunkInput1420=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1420 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1420 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1420 [] raw20_chunk_checked_1420
#print axioms raw20_chunk_evidence_1420

end FullTurnCertificate
