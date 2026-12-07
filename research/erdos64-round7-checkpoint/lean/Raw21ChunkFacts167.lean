import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4563 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','t','u','j']
theorem raw21_chunk_checked_4563 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4563 raw21ChunkInput4563=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4563 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4563 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4563 [] raw21_chunk_checked_4563
#print axioms raw21_chunk_evidence_4563

def raw21ChunkInput4564 : List Char := ['C','G','0','1','L','Q','R','i','j','x','y','z','6','7','8','9','A','B']
theorem raw21_chunk_checked_4564 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4564 raw21ChunkInput4564=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4564 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4564 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4564 [] raw21_chunk_checked_4564
#print axioms raw21_chunk_evidence_4564

def raw21ChunkInput4565 : List Char := ['C','G','0','1','L','Q','R','i','j','k','y','z','6','7','8','9','A','B']
theorem raw21_chunk_checked_4565 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4565 raw21ChunkInput4565=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4565 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4565 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4565 [] raw21_chunk_checked_4565
#print axioms raw21_chunk_evidence_4565

def raw21ChunkInput4566 : List Char := ['C','G','0','1','L','Q','R','i','j','k','y','z','6','7','8','9','A','B']
theorem raw21_chunk_checked_4566 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4566 raw21ChunkInput4566=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4566 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4566 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4566 [] raw21_chunk_checked_4566
#print axioms raw21_chunk_evidence_4566

end FullTurnCertificate
