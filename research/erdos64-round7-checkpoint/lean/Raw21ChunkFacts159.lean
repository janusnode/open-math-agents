import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4531 : List Char := ['C','G','1','2','3','4','5','6','z','y','x','w','k','j','i','R','Q','L']
theorem raw21_chunk_checked_4531 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4531 raw21ChunkInput4531=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4531 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4531 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4531 [] raw21_chunk_checked_4531
#print axioms raw21_chunk_evidence_4531

def raw21ChunkInput4532 : List Char := ['C','G','1','2','3','4','5','6','z','y','x','w','v','n','o','N','M','L']
theorem raw21_chunk_checked_4532 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4532 raw21ChunkInput4532=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4532 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4532 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4532 [] raw21_chunk_checked_4532
#print axioms raw21_chunk_evidence_4532

def raw21ChunkInput4533 : List Char := ['S','A','7','P','O','N','o','w','x','y','z','6']
theorem raw21_chunk_checked_4533 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4533 raw21ChunkInput4533=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4533 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4533 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4533 [] raw21_chunk_checked_4533
#print axioms raw21_chunk_evidence_4533

def raw21ChunkInput4534 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j']
theorem raw21_chunk_checked_4534 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4534 raw21ChunkInput4534=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4534 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4534 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4534 [] raw21_chunk_checked_4534
#print axioms raw21_chunk_evidence_4534

end FullTurnCertificate
