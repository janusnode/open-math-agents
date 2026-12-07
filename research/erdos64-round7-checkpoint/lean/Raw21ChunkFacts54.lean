import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput278 : List Char := ['C','G','0','1','L','Q','R','i','j','k','l','m','n','Y','Z','a','A','B']
theorem raw21_chunk_checked_278 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode278 raw21ChunkInput278=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_278 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode278 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput278 [] raw21_chunk_checked_278
#print axioms raw21_chunk_evidence_278

def raw21ChunkInput279 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','X','Y','m','n']
theorem raw21_chunk_checked_279 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode279 raw21ChunkInput279=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_279 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode279 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput279 [] raw21_chunk_checked_279
#print axioms raw21_chunk_evidence_279

def raw21ChunkInput280 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','X','Y','m','n']
theorem raw21_chunk_checked_280 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode280 raw21ChunkInput280=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_280 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode280 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput280 [] raw21_chunk_checked_280
#print axioms raw21_chunk_evidence_280

def raw21ChunkInput281 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','X','Y','m','n']
theorem raw21_chunk_checked_281 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode281 raw21ChunkInput281=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_281 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode281 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput281 [] raw21_chunk_checked_281
#print axioms raw21_chunk_evidence_281

end FullTurnCertificate
