import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3666 : List Char := ['C','G','0','1','2','3','4','h','s','k','l','m','w','x','V','U','J','K']
theorem raw21_chunk_checked_3666 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3666 raw21ChunkInput3666=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3666 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3666 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3666 [] raw21_chunk_checked_3666
#print axioms raw21_chunk_evidence_3666

def raw21ChunkInput3667 : List Char := ['C','G','0','1','2','3','4','h','s','t','n','m','w','x','V','U','J','K']
theorem raw21_chunk_checked_3667 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3667 raw21ChunkInput3667=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3667 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3667 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3667 [] raw21_chunk_checked_3667
#print axioms raw21_chunk_evidence_3667

def raw21ChunkInput3668 : List Char := ['C','G','0','1','2','3','4','h','s','t','n','m','l','x','V','U','J','K']
theorem raw21_chunk_checked_3668 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3668 raw21ChunkInput3668=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3668 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3668 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3668 [] raw21_chunk_checked_3668
#print axioms raw21_chunk_evidence_3668

def raw21ChunkInput3669 : List Char := ['C','G','0','1','2','3','4','h','s','t','n','o','w','x','V','U','J','K']
theorem raw21_chunk_checked_3669 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3669 raw21ChunkInput3669=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3669 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3669 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3669 [] raw21_chunk_checked_3669
#print axioms raw21_chunk_evidence_3669

end FullTurnCertificate
