import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3540 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3540 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3540 raw21ChunkInput3540=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3540 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3540 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3540 [] raw21_chunk_checked_3540
#print axioms raw21_chunk_evidence_3540

def raw21ChunkInput3541 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3541 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3541 raw21ChunkInput3541=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3541 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3541 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3541 [] raw21_chunk_checked_3541
#print axioms raw21_chunk_evidence_3541

def raw21ChunkInput3542 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3542 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3542 raw21ChunkInput3542=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3542 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3542 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3542 [] raw21_chunk_checked_3542
#print axioms raw21_chunk_evidence_3542

def raw21ChunkInput3543 : List Char := ['O','D','7','P','O','N','o','n','m','t','s','h','4','5','6']
theorem raw21_chunk_checked_3543 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3543 raw21ChunkInput3543=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3543 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3543 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3543 [] raw21_chunk_checked_3543
#print axioms raw21_chunk_evidence_3543

end FullTurnCertificate
