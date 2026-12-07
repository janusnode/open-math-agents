import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3677 : List Char := ['O','F','v','R','S','s','Z','Y','X','D','C','2','3','4','5','6','w','O','F','v','R','S','s','Z','Y','X','D','C','2','3','4','5','6','w']
theorem raw20_chunk_checked_3677 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3677 raw20ChunkInput3677=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3677 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3677 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3677 [] raw20_chunk_checked_3677
#print axioms raw20_chunk_evidence_3677

def raw20ChunkInput3680 : List Char := ['O','D','w','v','R','S','Y','X','D','C','2','3','4','5','6','O','D','w','v','R','S','Y','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3680 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3680 raw20ChunkInput3680=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3680 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3680 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3680 [] raw20_chunk_checked_3680
#print axioms raw20_chunk_evidence_3680

def raw20ChunkInput3683 : List Char := ['O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_3683 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3683 raw20ChunkInput3683=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3683 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3683 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3683 [] raw20_chunk_checked_3683
#print axioms raw20_chunk_evidence_3683

def raw20ChunkInput3686 : List Char := ['O','D','Q','R','S','s','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','s','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_3686 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3686 raw20ChunkInput3686=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3686 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3686 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3686 [] raw20_chunk_checked_3686
#print axioms raw20_chunk_evidence_3686

end FullTurnCertificate
