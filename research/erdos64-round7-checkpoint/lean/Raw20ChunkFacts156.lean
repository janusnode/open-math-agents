import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3650 : List Char := ['O','H','S','s','r','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','R']
theorem raw20_chunk_checked_3650 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3650 raw20ChunkInput3650=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3650 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3650 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3650 [] raw20_chunk_checked_3650
#print axioms raw20_chunk_evidence_3650

def raw20ChunkInput3652 : List Char := ['O','H','S','s','c','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','R']
theorem raw20_chunk_checked_3652 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3652 raw20ChunkInput3652=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3652 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3652 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3652 [] raw20_chunk_checked_3652
#print axioms raw20_chunk_evidence_3652

def raw20ChunkInput3654 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3654 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3654 raw20ChunkInput3654=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3654 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3654 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3654 [] raw20_chunk_checked_3654
#print axioms raw20_chunk_evidence_3654

def raw20ChunkInput3656 : List Char := ['O','D','w','v','R','S','s','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3656 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3656 raw20ChunkInput3656=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3656 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3656 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3656 [] raw20_chunk_checked_3656
#print axioms raw20_chunk_evidence_3656

end FullTurnCertificate
