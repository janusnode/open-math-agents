import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput361 : List Char := ['O','F','P','w','v','a','Z','Y','X','D','C','2','1','L','M','N','O','O','F','P','w','v','a','Z','Y','X','D','C','2','1','L','M','N','O']
theorem raw20_chunk_checked_361 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode361 raw20ChunkInput361=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_361 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode361 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput361 [] raw20_chunk_checked_361
#print axioms raw20_chunk_evidence_361

def raw20ChunkInput364 : List Char := ['O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N']
theorem raw20_chunk_checked_364 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode364 raw20ChunkInput364=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_364 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode364 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput364 [] raw20_chunk_checked_364
#print axioms raw20_chunk_evidence_364

def raw20ChunkInput367 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','Z','Y','X','D','C']
theorem raw20_chunk_checked_367 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode367 raw20ChunkInput367=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_367 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode367 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput367 [] raw20_chunk_checked_367
#print axioms raw20_chunk_evidence_367

def raw20ChunkInput370 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','a','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_370 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode370 raw20ChunkInput370=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_370 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode370 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput370 [] raw20_chunk_checked_370
#print axioms raw20_chunk_evidence_370

end FullTurnCertificate
