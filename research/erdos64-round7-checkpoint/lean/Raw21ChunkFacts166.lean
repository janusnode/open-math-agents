import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4559 : List Char := ['C','G','0','1','L','Q','R','i','j','x','y','z','6','7','8','9','A','B']
theorem raw21_chunk_checked_4559 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4559 raw21ChunkInput4559=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4559 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4559 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4559 [] raw21_chunk_checked_4559
#print axioms raw21_chunk_evidence_4559

def raw21ChunkInput4560 : List Char := ['C','G','1','2','3','4','h','s','t','u','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_4560 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4560 raw21ChunkInput4560=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4560 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4560 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4560 [] raw21_chunk_checked_4560
#print axioms raw21_chunk_evidence_4560

def raw21ChunkInput4561 : List Char := ['C','G','1','2','3','4','5','6','z','y','x','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_4561 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4561 raw21ChunkInput4561=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4561 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4561 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4561 [] raw21_chunk_checked_4561
#print axioms raw21_chunk_evidence_4561

def raw21ChunkInput4562 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','t','u','j']
theorem raw21_chunk_checked_4562 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4562 raw21ChunkInput4562=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4562 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4562 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4562 [] raw21_chunk_checked_4562
#print axioms raw21_chunk_evidence_4562

end FullTurnCertificate
