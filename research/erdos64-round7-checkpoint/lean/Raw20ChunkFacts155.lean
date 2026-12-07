import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3638 : List Char := ['O','D','9','8','l','p','q','X','D','C','2','1','0','B','A','O','D','9','8','l','k','q','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3638 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3638 raw20ChunkInput3638=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3638 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3638 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3638 [] raw20_chunk_checked_3638
#print axioms raw20_chunk_evidence_3638

def raw20ChunkInput3643 : List Char := ['O','D','R','Q','J','K','0','1','2','3','4','5','6','w','v','O','D','R','Q','J','K','0','1','2','3','4','5','6','w','v']
theorem raw20_chunk_checked_3643 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3643 raw20ChunkInput3643=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3643 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3643 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3643 [] raw20_chunk_checked_3643
#print axioms raw20_chunk_evidence_3643

def raw20ChunkInput3646 : List Char := ['O','F','R','S','s','r','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_3646 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3646 raw20ChunkInput3646=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3646 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3646 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3646 [] raw20_chunk_checked_3646
#print axioms raw20_chunk_evidence_3646

def raw20ChunkInput3648 : List Char := ['O','D','Q','R','S','s','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_3648 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3648 raw20ChunkInput3648=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3648 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3648 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3648 [] raw20_chunk_checked_3648
#print axioms raw20_chunk_evidence_3648

end FullTurnCertificate
