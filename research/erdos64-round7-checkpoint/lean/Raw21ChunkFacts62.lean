import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput310 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','X','W','V','U','J','K']
theorem raw21_chunk_checked_310 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode310 raw21ChunkInput310=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_310 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode310 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput310 [] raw21_chunk_checked_310
#print axioms raw21_chunk_evidence_310

def raw21ChunkInput311 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','X','W','V','U','J','K']
theorem raw21_chunk_checked_311 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode311 raw21ChunkInput311=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_311 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode311 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput311 [] raw21_chunk_checked_311
#print axioms raw21_chunk_evidence_311

def raw21ChunkInput312 : List Char := ['C','G','0','1','L','M','N','o','n','v','u','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_312 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode312 raw21ChunkInput312=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_312 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode312 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput312 [] raw21_chunk_checked_312
#print axioms raw21_chunk_evidence_312

def raw21ChunkInput313 : List Char := ['C','G','0','1','L','M','N','o','n','v','u','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_313 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode313 raw21ChunkInput313=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_313 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode313 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput313 [] raw21_chunk_checked_313
#print axioms raw21_chunk_evidence_313

end FullTurnCertificate
