import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput322 : List Char := ['C','G','0','1','L','Q','R','i','j','v','u','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_322 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode322 raw21ChunkInput322=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_322 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode322 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput322 [] raw21_chunk_checked_322
#print axioms raw21_chunk_evidence_322

def raw21ChunkInput323 : List Char := ['C','G','0','1','L','Q','R','i','j','v','u','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_323 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode323 raw21ChunkInput323=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_323 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode323 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput323 [] raw21_chunk_checked_323
#print axioms raw21_chunk_evidence_323

def raw21ChunkInput324 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','X','Y','u','v']
theorem raw21_chunk_checked_324 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode324 raw21ChunkInput324=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_324 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode324 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput324 [] raw21_chunk_checked_324
#print axioms raw21_chunk_evidence_324

def raw21ChunkInput325 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','X','Y','u','v']
theorem raw21_chunk_checked_325 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode325 raw21ChunkInput325=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_325 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode325 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput325 [] raw21_chunk_checked_325
#print axioms raw21_chunk_evidence_325

end FullTurnCertificate
