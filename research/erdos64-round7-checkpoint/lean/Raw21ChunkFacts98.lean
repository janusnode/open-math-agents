import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3548 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3548 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3548 raw21ChunkInput3548=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3548 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3548 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3548 [] raw21_chunk_checked_3548
#print axioms raw21_chunk_evidence_3548

def raw21ChunkInput3549 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3549 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3549 raw21ChunkInput3549=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3549 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3549 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3549 [] raw21_chunk_checked_3549
#print axioms raw21_chunk_evidence_3549

def raw21ChunkInput3550 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j']
theorem raw21_chunk_checked_3550 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3550 raw21ChunkInput3550=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3550 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3550 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3550 [] raw21_chunk_checked_3550
#print axioms raw21_chunk_evidence_3550

def raw21ChunkInput3551 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','W','X','x']
theorem raw21_chunk_checked_3551 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3551 raw21ChunkInput3551=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3551 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3551 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3551 [] raw21_chunk_checked_3551
#print axioms raw21_chunk_evidence_3551

end FullTurnCertificate
