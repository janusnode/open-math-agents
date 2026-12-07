import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4535 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j']
theorem raw21_chunk_checked_4535 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4535 raw21ChunkInput4535=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4535 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4535 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4535 [] raw21_chunk_checked_4535
#print axioms raw21_chunk_evidence_4535

def raw21ChunkInput4536 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j']
theorem raw21_chunk_checked_4536 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4536 raw21ChunkInput4536=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4536 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4536 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4536 [] raw21_chunk_checked_4536
#print axioms raw21_chunk_evidence_4536

def raw21ChunkInput4537 : List Char := ['C','G','1','2','3','4','5','6','z','y','x','w','v','j','i','R','Q','L']
theorem raw21_chunk_checked_4537 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4537 raw21ChunkInput4537=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4537 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4537 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4537 [] raw21_chunk_checked_4537
#print axioms raw21_chunk_evidence_4537

def raw21ChunkInput4538 : List Char := ['C','G','0','1','L','Q','R','i','w','x','y','z','6','7','8','9','A','B']
theorem raw21_chunk_checked_4538 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4538 raw21ChunkInput4538=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4538 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4538 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4538 [] raw21_chunk_checked_4538
#print axioms raw21_chunk_evidence_4538

end FullTurnCertificate
