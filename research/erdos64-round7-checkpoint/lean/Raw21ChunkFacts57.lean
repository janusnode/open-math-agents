import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput290 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','k','j','Y','Z','a','A','B']
theorem raw21_chunk_checked_290 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode290 raw21ChunkInput290=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_290 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode290 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput290 [] raw21_chunk_checked_290
#print axioms raw21_chunk_evidence_290

def raw21ChunkInput291 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','k','j','Y','Z','a','A','B']
theorem raw21_chunk_checked_291 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode291 raw21ChunkInput291=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_291 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode291 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput291 [] raw21_chunk_checked_291
#print axioms raw21_chunk_evidence_291

def raw21ChunkInput292 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','k','j','Y','Z','a','A','B']
theorem raw21_chunk_checked_292 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode292 raw21ChunkInput292=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_292 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode292 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput292 [] raw21_chunk_checked_292
#print axioms raw21_chunk_evidence_292

def raw21ChunkInput293 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','X','W','V','U','J','K']
theorem raw21_chunk_checked_293 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode293 raw21ChunkInput293=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_293 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode293 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput293 [] raw21_chunk_checked_293
#print axioms raw21_chunk_evidence_293

end FullTurnCertificate
