import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3658 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3658 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3658 raw20ChunkInput3658=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3658 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3658 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3658 [] raw20_chunk_checked_3658
#print axioms raw20_chunk_evidence_3658

def raw20ChunkInput3660 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3660 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3660 raw20ChunkInput3660=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3660 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3660 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3660 [] raw20_chunk_checked_3660
#print axioms raw20_chunk_evidence_3660

def raw20ChunkInput3662 : List Char := ['O','D','Q','R','S','s','r','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_3662 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3662 raw20ChunkInput3662=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3662 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3662 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3662 [] raw20_chunk_checked_3662
#print axioms raw20_chunk_evidence_3662

def raw20ChunkInput3664 : List Char := ['O','F','R','S','s','r','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_3664 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3664 raw20ChunkInput3664=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3664 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3664 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3664 [] raw20_chunk_checked_3664
#print axioms raw20_chunk_evidence_3664

end FullTurnCertificate
