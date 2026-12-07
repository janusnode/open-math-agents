import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput397 : List Char := ['O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N']
theorem raw20_chunk_checked_397 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode397 raw20ChunkInput397=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_397 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode397 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput397 [] raw20_chunk_checked_397
#print axioms raw20_chunk_evidence_397

def raw20ChunkInput400 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','t','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','t','Z','Y','X','D','C']
theorem raw20_chunk_checked_400 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode400 raw20ChunkInput400=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_400 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode400 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput400 [] raw20_chunk_checked_400
#print axioms raw20_chunk_evidence_400

def raw20ChunkInput403 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_403 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode403 raw20ChunkInput403=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_403 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode403 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput403 [] raw20_chunk_checked_403
#print axioms raw20_chunk_evidence_403

def raw20ChunkInput406 : List Char := ['O','D','Q','R','S','t','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','t','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_406 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode406 raw20ChunkInput406=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_406 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode406 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput406 [] raw20_chunk_checked_406
#print axioms raw20_chunk_evidence_406

end FullTurnCertificate
