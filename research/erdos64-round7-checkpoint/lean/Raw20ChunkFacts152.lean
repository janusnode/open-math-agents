import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3602 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3602 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3602 raw20ChunkInput3602=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3602 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3602 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3602 [] raw20_chunk_checked_3602
#print axioms raw20_chunk_evidence_3602

def raw20ChunkInput3605 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_3605 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3605 raw20ChunkInput3605=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3605 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3605 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3605 [] raw20_chunk_checked_3605
#print axioms raw20_chunk_evidence_3605

def raw20ChunkInput3608 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','W','V','U','T','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_3608 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3608 raw20ChunkInput3608=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3608 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3608 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3608 [] raw20_chunk_checked_3608
#print axioms raw20_chunk_evidence_3608

def raw20ChunkInput3611 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_3611 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3611 raw20ChunkInput3611=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3611 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3611 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3611 [] raw20_chunk_checked_3611
#print axioms raw20_chunk_evidence_3611

end FullTurnCertificate
