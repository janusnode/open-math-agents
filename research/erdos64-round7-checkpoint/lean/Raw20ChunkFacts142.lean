import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3491 : List Char := ['O','D','w','v','S','T','s','X','D','C','2','3','4','5','6','O','D','w','v','S','T','s','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3491 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3491 raw20ChunkInput3491=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3491 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3491 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3491 [] raw20_chunk_checked_3491
#print axioms raw20_chunk_evidence_3491

def raw20ChunkInput3494 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3494 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3494 raw20ChunkInput3494=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3494 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3494 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3494 [] raw20_chunk_checked_3494
#print axioms raw20_chunk_evidence_3494

def raw20ChunkInput3497 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3497 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3497 raw20ChunkInput3497=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3497 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3497 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3497 [] raw20_chunk_checked_3497
#print axioms raw20_chunk_evidence_3497

def raw20ChunkInput3500 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3']
theorem raw20_chunk_checked_3500 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3500 raw20ChunkInput3500=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3500 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3500 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3500 [] raw20_chunk_checked_3500
#print axioms raw20_chunk_evidence_3500

end FullTurnCertificate
