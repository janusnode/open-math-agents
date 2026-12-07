import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3560 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','s','t','u','n']
theorem raw21_chunk_checked_3560 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3560 raw21ChunkInput3560=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3560 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3560 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3560 [] raw21_chunk_checked_3560
#print axioms raw21_chunk_evidence_3560

def raw21ChunkInput3561 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3561 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3561 raw21ChunkInput3561=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3561 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3561 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3561 [] raw21_chunk_checked_3561
#print axioms raw21_chunk_evidence_3561

def raw21ChunkInput3562 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3562 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3562 raw21ChunkInput3562=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3562 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3562 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3562 [] raw21_chunk_checked_3562
#print axioms raw21_chunk_evidence_3562

def raw21ChunkInput3563 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3563 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3563 raw21ChunkInput3563=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3563 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3563 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3563 [] raw21_chunk_checked_3563
#print axioms raw21_chunk_evidence_3563

end FullTurnCertificate
