import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3527 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','S','T','X','D','C']
theorem raw20_chunk_checked_3527 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3527 raw20ChunkInput3527=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3527 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3527 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3527 [] raw20_chunk_checked_3527
#print axioms raw20_chunk_evidence_3527

def raw20ChunkInput3530 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','W','V','U','T','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_3530 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3530 raw20ChunkInput3530=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3530 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3530 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3530 [] raw20_chunk_checked_3530
#print axioms raw20_chunk_evidence_3530

def raw20ChunkInput3533 : List Char := ['O','D','9','8','l','p','q','X','D','C','2','1','0','B','A','O','D','9','8','l','k','q','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3533 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3533 raw20ChunkInput3533=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3533 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3533 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3533 [] raw20_chunk_checked_3533
#print axioms raw20_chunk_evidence_3533

def raw20ChunkInput3538 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_3538 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3538 raw20ChunkInput3538=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3538 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3538 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3538 [] raw20_chunk_checked_3538
#print axioms raw20_chunk_evidence_3538

end FullTurnCertificate
