import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4539 : List Char := ['C','G','2','3','4','h','s','k','j','i','R','S','T','G','F','E','D','C']
theorem raw21_chunk_checked_4539 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4539 raw21ChunkInput4539=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4539 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4539 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4539 [] raw21_chunk_checked_4539
#print axioms raw21_chunk_evidence_4539

def raw21ChunkInput4540 : List Char := ['C','G','1','2','3','4','5','6','z','y','x','w','m','n','o','N','M','L']
theorem raw21_chunk_checked_4540 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4540 raw21ChunkInput4540=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4540 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4540 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4540 [] raw21_chunk_checked_4540
#print axioms raw21_chunk_evidence_4540

def raw21ChunkInput4541 : List Char := ['C','G','1','2','3','4','5','6','z','y','x','w','m','n','o','N','M','L']
theorem raw21_chunk_checked_4541 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4541 raw21ChunkInput4541=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4541 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4541 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4541 [] raw21_chunk_checked_4541
#print axioms raw21_chunk_evidence_4541

def raw21ChunkInput4542 : List Char := ['C','G','1','2','3','4','5','6','z','y','x','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_4542 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4542 raw21ChunkInput4542=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4542 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4542 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4542 [] raw21_chunk_checked_4542
#print axioms raw21_chunk_evidence_4542

end FullTurnCertificate
