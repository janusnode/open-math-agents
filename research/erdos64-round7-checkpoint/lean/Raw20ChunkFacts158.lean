import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3666 : List Char := ['O','F','R','S','s','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_3666 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3666 raw20ChunkInput3666=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3666 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3666 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3666 [] raw20_chunk_checked_3666
#print axioms raw20_chunk_evidence_3666

def raw20ChunkInput3668 : List Char := ['O','F','R','S','s','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','s','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_3668 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3668 raw20ChunkInput3668=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3668 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3668 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3668 [] raw20_chunk_checked_3668
#print axioms raw20_chunk_evidence_3668

def raw20ChunkInput3671 : List Char := ['O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_3671 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3671 raw20ChunkInput3671=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3671 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3671 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3671 [] raw20_chunk_checked_3671
#print axioms raw20_chunk_evidence_3671

def raw20ChunkInput3674 : List Char := ['O','H','S','s','c','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','R','O','H','S','s','c','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','R']
theorem raw20_chunk_checked_3674 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3674 raw20ChunkInput3674=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3674 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3674 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3674 [] raw20_chunk_checked_3674
#print axioms raw20_chunk_evidence_3674

end FullTurnCertificate
