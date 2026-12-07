import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput351 : List Char := ['O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_351 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode351 raw20ChunkInput351=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_351 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode351 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput351 [] raw20_chunk_checked_351
#print axioms raw20_chunk_evidence_351

def raw20ChunkInput353 : List Char := ['C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_353 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode353 raw20ChunkInput353=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_353 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode353 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput353 [] raw20_chunk_checked_353
#print axioms raw20_chunk_evidence_353

def raw20ChunkInput355 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3']
theorem raw20_chunk_checked_355 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode355 raw20ChunkInput355=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_355 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode355 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput355 [] raw20_chunk_checked_355
#print axioms raw20_chunk_evidence_355

def raw20ChunkInput358 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_358 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode358 raw20ChunkInput358=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_358 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode358 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput358 [] raw20_chunk_checked_358
#print axioms raw20_chunk_evidence_358

end FullTurnCertificate
