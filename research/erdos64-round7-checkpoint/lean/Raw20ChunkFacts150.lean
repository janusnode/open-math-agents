import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3578 : List Char := ['O','D','w','R','S','T','Y','X','D','C','2','3','4','5','6','O','D','w','R','S','T','Y','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3578 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3578 raw20ChunkInput3578=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3578 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3578 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3578 [] raw20_chunk_checked_3578
#print axioms raw20_chunk_evidence_3578

def raw20ChunkInput3581 : List Char := ['O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_3581 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3581 raw20ChunkInput3581=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3581 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3581 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3581 [] raw20_chunk_checked_3581
#print axioms raw20_chunk_evidence_3581

def raw20ChunkInput3584 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_3584 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3584 raw20ChunkInput3584=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3584 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3584 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3584 [] raw20_chunk_checked_3584
#print axioms raw20_chunk_evidence_3584

def raw20ChunkInput3587 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','R','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','R','S','T','X','D','C']
theorem raw20_chunk_checked_3587 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3587 raw20ChunkInput3587=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3587 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3587 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3587 [] raw20_chunk_checked_3587
#print axioms raw20_chunk_evidence_3587

end FullTurnCertificate
