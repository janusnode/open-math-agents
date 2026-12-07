import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3689 : List Char := ['O','F','R','S','s','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','s','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_3689 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3689 raw20ChunkInput3689=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3689 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3689 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3689 [] raw20_chunk_checked_3689
#print axioms raw20_chunk_evidence_3689

def raw20ChunkInput3692 : List Char := ['O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_3692 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3692 raw20ChunkInput3692=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3692 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3692 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3692 [] raw20_chunk_checked_3692
#print axioms raw20_chunk_evidence_3692

def raw20ChunkInput3695 : List Char := ['O','D','w','v','R','S','s','X','D','C','2','3','4','5','6','O','D','w','v','R','S','s','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3695 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3695 raw20ChunkInput3695=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3695 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3695 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3695 [] raw20_chunk_checked_3695
#print axioms raw20_chunk_evidence_3695

def raw20ChunkInput3698 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3698 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3698 raw20ChunkInput3698=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3698 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3698 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3698 [] raw20_chunk_checked_3698
#print axioms raw20_chunk_evidence_3698

end FullTurnCertificate
