import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3440 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3']
theorem raw20_chunk_checked_3440 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3440 raw20ChunkInput3440=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3440 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3440 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3440 [] raw20_chunk_checked_3440
#print axioms raw20_chunk_evidence_3440

def raw20ChunkInput3442 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3']
theorem raw20_chunk_checked_3442 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3442 raw20ChunkInput3442=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3442 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3442 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3442 [] raw20_chunk_checked_3442
#print axioms raw20_chunk_evidence_3442

def raw20ChunkInput3444 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_3444 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3444 raw20ChunkInput3444=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3444 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3444 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3444 [] raw20_chunk_checked_3444
#print axioms raw20_chunk_evidence_3444

def raw20ChunkInput3446 : List Char := ['O','D','w','v','S','T','s','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3446 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3446 raw20ChunkInput3446=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3446 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3446 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3446 [] raw20_chunk_checked_3446
#print axioms raw20_chunk_evidence_3446

end FullTurnCertificate
