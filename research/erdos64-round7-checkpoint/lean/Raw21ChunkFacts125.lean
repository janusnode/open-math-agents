import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3662 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j']
theorem raw21_chunk_checked_3662 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3662 raw21ChunkInput3662=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3662 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3662 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3662 [] raw21_chunk_checked_3662
#print axioms raw21_chunk_evidence_3662

def raw21ChunkInput3663 : List Char := ['C','G','0','1','2','3','4','h','s','k','j','v','w','x','V','U','J','K']
theorem raw21_chunk_checked_3663 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3663 raw21ChunkInput3663=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3663 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3663 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3663 [] raw21_chunk_checked_3663
#print axioms raw21_chunk_evidence_3663

def raw21ChunkInput3664 : List Char := ['C','G','0','1','2','3','4','h','s','k','j','i','w','x','V','U','J','K']
theorem raw21_chunk_checked_3664 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3664 raw21ChunkInput3664=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3664 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3664 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3664 [] raw21_chunk_checked_3664
#print axioms raw21_chunk_evidence_3664

def raw21ChunkInput3665 : List Char := ['C','G','0','1','2','3','4','h','s','k','l','v','w','x','V','U','J','K']
theorem raw21_chunk_checked_3665 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3665 raw21ChunkInput3665=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3665 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3665 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3665 [] raw21_chunk_checked_3665
#print axioms raw21_chunk_evidence_3665

end FullTurnCertificate
