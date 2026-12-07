import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput282 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_282 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode282 raw21ChunkInput282=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_282 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode282 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput282 [] raw21_chunk_checked_282
#print axioms raw21_chunk_evidence_282

def raw21ChunkInput283 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_283 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode283 raw21ChunkInput283=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_283 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode283 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput283 [] raw21_chunk_checked_283
#print axioms raw21_chunk_evidence_283

def raw21ChunkInput284 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_284 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode284 raw21ChunkInput284=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_284 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode284 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput284 [] raw21_chunk_checked_284
#print axioms raw21_chunk_evidence_284

def raw21ChunkInput285 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_285 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode285 raw21ChunkInput285=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_285 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode285 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput285 [] raw21_chunk_checked_285
#print axioms raw21_chunk_evidence_285

end FullTurnCertificate
