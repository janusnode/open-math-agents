import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3564 : List Char := ['O','F','7','P','O','N','o','n','m','l','u','t','s','h','4','5','6']
theorem raw21_chunk_checked_3564 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3564 raw21ChunkInput3564=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3564 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3564 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3564 [] raw21_chunk_checked_3564
#print axioms raw21_chunk_evidence_3564

def raw21ChunkInput3565 : List Char := ['O','F','7','P','O','N','o','n','m','l','u','t','s','h','4','5','6']
theorem raw21_chunk_checked_3565 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3565 raw21ChunkInput3565=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3565 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3565 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3565 [] raw21_chunk_checked_3565
#print axioms raw21_chunk_evidence_3565

def raw21ChunkInput3566 : List Char := ['O','D','7','P','O','N','o','n','m','x','X','W','-','5','6']
theorem raw21_chunk_checked_3566 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3566 raw21ChunkInput3566=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3566 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3566 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3566 [] raw21_chunk_checked_3566
#print axioms raw21_chunk_evidence_3566

def raw21ChunkInput3567 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3567 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3567 raw21ChunkInput3567=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3567 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3567 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3567 [] raw21_chunk_checked_3567
#print axioms raw21_chunk_evidence_3567

end FullTurnCertificate
