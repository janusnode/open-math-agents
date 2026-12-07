import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3593 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j']
theorem raw21_chunk_checked_3593 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3593 raw21ChunkInput3593=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3593 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3593 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3593 [] raw21_chunk_checked_3593
#print axioms raw21_chunk_evidence_3593

def raw21ChunkInput3594 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j']
theorem raw21_chunk_checked_3594 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3594 raw21ChunkInput3594=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3594 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3594 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3594 [] raw21_chunk_checked_3594
#print axioms raw21_chunk_evidence_3594

def raw21ChunkInput3595 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3595 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3595 raw21ChunkInput3595=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3595 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3595 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3595 [] raw21_chunk_checked_3595
#print axioms raw21_chunk_evidence_3595

def raw21ChunkInput3596 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3596 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3596 raw21ChunkInput3596=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3596 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3596 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3596 [] raw21_chunk_checked_3596
#print axioms raw21_chunk_evidence_3596

end FullTurnCertificate
