import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3503 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','W','V','U','T','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_3503 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3503 raw20ChunkInput3503=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3503 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3503 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3503 [] raw20_chunk_checked_3503
#print axioms raw20_chunk_evidence_3503

def raw20ChunkInput3506 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_3506 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3506 raw20ChunkInput3506=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3506 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3506 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3506 [] raw20_chunk_checked_3506
#print axioms raw20_chunk_evidence_3506

def raw20ChunkInput3509 : List Char := ['S','A','w','6','5','4','3','e','d','T','S','v','S','A','w','6','5','4','3','e','d','T','S','v']
theorem raw20_chunk_checked_3509 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3509 raw20ChunkInput3509=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3509 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3509 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3509 [] raw20_chunk_checked_3509
#print axioms raw20_chunk_evidence_3509

def raw20ChunkInput3512 : List Char := ['O','F','v','S','T','a','Z','Y','X','D','C','2','3','4','5','6','w','O','F','v','S','T','a','Z','Y','X','D','C','2','3','4','5','6','w']
theorem raw20_chunk_checked_3512 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3512 raw20ChunkInput3512=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3512 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3512 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3512 [] raw20_chunk_checked_3512
#print axioms raw20_chunk_evidence_3512

end FullTurnCertificate
