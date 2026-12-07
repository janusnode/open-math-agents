import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3572 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','t','u','j']
theorem raw21_chunk_checked_3572 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3572 raw21ChunkInput3572=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3572 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3572 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3572 [] raw21_chunk_checked_3572
#print axioms raw21_chunk_evidence_3572

def raw21ChunkInput3573 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','t','u','j']
theorem raw21_chunk_checked_3573 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3573 raw21ChunkInput3573=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3573 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3573 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3573 [] raw21_chunk_checked_3573
#print axioms raw21_chunk_evidence_3573

def raw21ChunkInput3574 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3574 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3574 raw21ChunkInput3574=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3574 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3574 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3574 [] raw21_chunk_checked_3574
#print axioms raw21_chunk_evidence_3574

def raw21ChunkInput3575 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3575 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3575 raw21ChunkInput3575=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3575 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3575 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3575 [] raw21_chunk_checked_3575
#print axioms raw21_chunk_evidence_3575

end FullTurnCertificate
