import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3580 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','W','X','j']
theorem raw21_chunk_checked_3580 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3580 raw21ChunkInput3580=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3580 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3580 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3580 [] raw21_chunk_checked_3580
#print axioms raw21_chunk_evidence_3580

def raw21ChunkInput3581 : List Char := ['O','F','j','i','R','Q','L','1','2','3','4','h','s','t','u','v','k']
theorem raw21_chunk_checked_3581 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3581 raw21ChunkInput3581=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3581 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3581 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3581 [] raw21_chunk_checked_3581
#print axioms raw21_chunk_evidence_3581

def raw21ChunkInput3582 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3582 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3582 raw21ChunkInput3582=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3582 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3582 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3582 [] raw21_chunk_checked_3582
#print axioms raw21_chunk_evidence_3582

def raw21ChunkInput3583 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3583 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3583 raw21ChunkInput3583=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3583 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3583 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3583 [] raw21_chunk_checked_3583
#print axioms raw21_chunk_evidence_3583

end FullTurnCertificate
