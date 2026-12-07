import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3713 : List Char := ['O','F','v','R','S','a','Z','Y','X','D','C','2','3','4','5','6','w','O','F','v','R','S','a','Z','Y','X','D','C','2','3','4','5','6','w']
theorem raw20_chunk_checked_3713 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3713 raw20ChunkInput3713=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3713 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3713 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3713 [] raw20_chunk_checked_3713
#print axioms raw20_chunk_evidence_3713

def raw20ChunkInput3716 : List Char := ['O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_3716 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3716 raw20ChunkInput3716=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3716 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3716 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3716 [] raw20_chunk_checked_3716
#print axioms raw20_chunk_evidence_3716

def raw20ChunkInput3719 : List Char := ['O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_3719 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3719 raw20ChunkInput3719=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3719 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3719 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3719 [] raw20_chunk_checked_3719
#print axioms raw20_chunk_evidence_3719

def raw20ChunkInput3722 : List Char := ['O','D','w','v','R','S','Y','X','D','C','2','3','4','5','6','O','D','w','v','R','S','Y','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3722 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3722 raw20ChunkInput3722=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3722 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3722 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3722 [] raw20_chunk_checked_3722
#print axioms raw20_chunk_evidence_3722

end FullTurnCertificate
