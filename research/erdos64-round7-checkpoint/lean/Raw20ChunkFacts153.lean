import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3614 : List Char := ['S','A','w','6','5','4','3','e','d','T','S','R','S','A','w','6','5','4','3','e','d','T','S','R']
theorem raw20_chunk_checked_3614 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3614 raw20ChunkInput3614=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3614 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3614 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3614 [] raw20_chunk_checked_3614
#print axioms raw20_chunk_evidence_3614

def raw20ChunkInput3617 : List Char := ['O','F','R','S','T','a','Z','Y','X','D','C','2','3','4','5','6','w','O','F','R','S','T','a','Z','Y','X','D','C','2','3','4','5','6','w']
theorem raw20_chunk_checked_3617 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3617 raw20ChunkInput3617=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3617 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3617 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3617 [] raw20_chunk_checked_3617
#print axioms raw20_chunk_evidence_3617

def raw20ChunkInput3620 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_3620 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3620 raw20ChunkInput3620=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3620 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3620 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3620 [] raw20_chunk_checked_3620
#print axioms raw20_chunk_evidence_3620

def raw20ChunkInput3623 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_3623 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3623 raw20ChunkInput3623=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3623 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3623 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3623 [] raw20_chunk_checked_3623
#print axioms raw20_chunk_evidence_3623

end FullTurnCertificate
