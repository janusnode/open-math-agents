import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3566 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_3566 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3566 raw20ChunkInput3566=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3566 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3566 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3566 [] raw20_chunk_checked_3566
#print axioms raw20_chunk_evidence_3566

def raw20ChunkInput3569 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_3569 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3569 raw20ChunkInput3569=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3569 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3569 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3569 [] raw20_chunk_checked_3569
#print axioms raw20_chunk_evidence_3569

def raw20ChunkInput3572 : List Char := ['S','A','w','6','5','4','3','e','d','T','S','R','S','A','w','6','5','4','3','e','d','T','S','R']
theorem raw20_chunk_checked_3572 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3572 raw20ChunkInput3572=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3572 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3572 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3572 [] raw20_chunk_checked_3572
#print axioms raw20_chunk_evidence_3572

def raw20ChunkInput3575 : List Char := ['O','F','R','S','T','s','Z','Y','X','D','C','2','3','4','5','6','w','O','F','R','S','T','s','Z','Y','X','D','C','2','3','4','5','6','w']
theorem raw20_chunk_checked_3575 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3575 raw20ChunkInput3575=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3575 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3575 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3575 [] raw20_chunk_checked_3575
#print axioms raw20_chunk_evidence_3575

end FullTurnCertificate
