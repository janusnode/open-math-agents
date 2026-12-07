import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3410 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3','O','D','Q','r','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_3410 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode3410 raw20ChunkInput3410=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3410 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3410 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3410 [] raw20_chunk_checked_3410
#print axioms raw20_chunk_evidence_3410

def raw20ChunkInput3433 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3']
theorem raw20_chunk_checked_3433 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3433 raw20ChunkInput3433=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3433 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3433 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3433 [] raw20_chunk_checked_3433
#print axioms raw20_chunk_evidence_3433

def raw20ChunkInput3436 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3']
theorem raw20_chunk_checked_3436 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3436 raw20ChunkInput3436=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3436 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3436 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3436 [] raw20_chunk_checked_3436
#print axioms raw20_chunk_evidence_3436

def raw20ChunkInput3438 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3']
theorem raw20_chunk_checked_3438 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3438 raw20ChunkInput3438=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3438 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3438 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3438 [] raw20_chunk_checked_3438
#print axioms raw20_chunk_evidence_3438

end FullTurnCertificate
