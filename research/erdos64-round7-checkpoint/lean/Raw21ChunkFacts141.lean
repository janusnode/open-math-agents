import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3727 : List Char := ['C','G','0','1','2','3','4','h','g','t','l','m','w','x','V','U','J','K']
theorem raw21_chunk_checked_3727 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3727 raw21ChunkInput3727=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3727 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3727 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3727 [] raw21_chunk_checked_3727
#print axioms raw21_chunk_evidence_3727

def raw21ChunkInput3728 : List Char := ['C','G','0','1','2','3','4','h','g','t','l','m','n','x','V','U','J','K']
theorem raw21_chunk_checked_3728 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3728 raw21ChunkInput3728=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3728 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3728 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3728 [] raw21_chunk_checked_3728
#print axioms raw21_chunk_evidence_3728

def raw21ChunkInput3729 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j']
theorem raw21_chunk_checked_3729 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3729 raw21ChunkInput3729=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3729 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3729 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3729 [] raw21_chunk_checked_3729
#print axioms raw21_chunk_evidence_3729

def raw21ChunkInput3730 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j']
theorem raw21_chunk_checked_3730 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3730 raw21ChunkInput3730=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3730 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3730 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3730 [] raw21_chunk_checked_3730
#print axioms raw21_chunk_evidence_3730

end FullTurnCertificate
