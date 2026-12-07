import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3701 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3701 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3701 raw20ChunkInput3701=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3701 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3701 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3701 [] raw20_chunk_checked_3701
#print axioms raw20_chunk_evidence_3701

def raw20ChunkInput3704 : List Char := ['O','D','Q','R','S','s','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','s','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_3704 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3704 raw20ChunkInput3704=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3704 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3704 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3704 [] raw20_chunk_checked_3704
#print axioms raw20_chunk_evidence_3704

def raw20ChunkInput3707 : List Char := ['O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_3707 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3707 raw20ChunkInput3707=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3707 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3707 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3707 [] raw20_chunk_checked_3707
#print axioms raw20_chunk_evidence_3707

def raw20ChunkInput3710 : List Char := ['O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_3710 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3710 raw20ChunkInput3710=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3710 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3710 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3710 [] raw20_chunk_checked_3710
#print axioms raw20_chunk_evidence_3710

end FullTurnCertificate
