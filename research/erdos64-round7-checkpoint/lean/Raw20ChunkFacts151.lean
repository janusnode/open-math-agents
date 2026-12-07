import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3590 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_3590 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3590 raw20ChunkInput3590=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3590 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3590 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3590 [] raw20_chunk_checked_3590
#print axioms raw20_chunk_evidence_3590

def raw20ChunkInput3593 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_3593 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3593 raw20ChunkInput3593=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3593 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3593 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3593 [] raw20_chunk_checked_3593
#print axioms raw20_chunk_evidence_3593

def raw20ChunkInput3596 : List Char := ['O','D','w','R','S','T','s','X','D','C','2','3','4','5','6','O','D','w','R','S','T','s','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3596 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3596 raw20ChunkInput3596=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3596 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3596 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3596 [] raw20_chunk_checked_3596
#print axioms raw20_chunk_evidence_3596

def raw20ChunkInput3599 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3599 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3599 raw20ChunkInput3599=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3599 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3599 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3599 [] raw20_chunk_checked_3599
#print axioms raw20_chunk_evidence_3599

end FullTurnCertificate
