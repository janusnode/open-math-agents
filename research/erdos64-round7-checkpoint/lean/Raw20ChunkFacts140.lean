import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3467 : List Char := ['S','A','w','6','5','4','3','e','d','T','S','v','S','A','w','6','5','4','3','e','d','T','S','v']
theorem raw20_chunk_checked_3467 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3467 raw20ChunkInput3467=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3467 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3467 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3467 [] raw20_chunk_checked_3467
#print axioms raw20_chunk_evidence_3467

def raw20ChunkInput3470 : List Char := ['O','F','v','S','T','s','Z','Y','X','D','C','2','3','4','5','6','w','O','F','v','S','T','s','Z','Y','X','D','C','2','3','4','5','6','w']
theorem raw20_chunk_checked_3470 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3470 raw20ChunkInput3470=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3470 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3470 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3470 [] raw20_chunk_checked_3470
#print axioms raw20_chunk_evidence_3470

def raw20ChunkInput3473 : List Char := ['O','D','w','v','S','T','Y','X','D','C','2','3','4','5','6','O','D','w','v','S','T','Y','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_3473 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3473 raw20ChunkInput3473=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3473 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3473 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3473 [] raw20_chunk_checked_3473
#print axioms raw20_chunk_evidence_3473

def raw20ChunkInput3476 : List Char := ['O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_3476 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode3476 raw20ChunkInput3476=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3476 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode3476 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3476 [] raw20_chunk_checked_3476
#print axioms raw20_chunk_evidence_3476

end FullTurnCertificate
