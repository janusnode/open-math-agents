import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3605 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3605 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3605 raw21ChunkInput3605=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3605 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3605 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3605 [] raw21_chunk_checked_3605
#print axioms raw21_chunk_evidence_3605

def raw21ChunkInput3606 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3606 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3606 raw21ChunkInput3606=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3606 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3606 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3606 [] raw21_chunk_checked_3606
#print axioms raw21_chunk_evidence_3606

def raw21ChunkInput3607 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3607 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3607 raw21ChunkInput3607=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3607 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3607 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3607 [] raw21_chunk_checked_3607
#print axioms raw21_chunk_evidence_3607

def raw21ChunkInput3608 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3608 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3608 raw21ChunkInput3608=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3608 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3608 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3608 [] raw21_chunk_checked_3608
#print axioms raw21_chunk_evidence_3608

end FullTurnCertificate
