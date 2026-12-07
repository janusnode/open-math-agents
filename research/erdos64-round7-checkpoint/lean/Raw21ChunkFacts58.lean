import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput294 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','X','W','V','U','J','K']
theorem raw21_chunk_checked_294 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode294 raw21ChunkInput294=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_294 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode294 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput294 [] raw21_chunk_checked_294
#print axioms raw21_chunk_evidence_294

def raw21ChunkInput295 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','X','Y','u','n']
theorem raw21_chunk_checked_295 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode295 raw21ChunkInput295=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_295 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode295 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput295 [] raw21_chunk_checked_295
#print axioms raw21_chunk_evidence_295

def raw21ChunkInput296 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','X','Y','u','n']
theorem raw21_chunk_checked_296 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode296 raw21ChunkInput296=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_296 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode296 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput296 [] raw21_chunk_checked_296
#print axioms raw21_chunk_evidence_296

def raw21ChunkInput297 : List Char := ['C','G','0','1','L','M','N','o','n','m','u','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_297 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode297 raw21ChunkInput297=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_297 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode297 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput297 [] raw21_chunk_checked_297
#print axioms raw21_chunk_evidence_297

end FullTurnCertificate
