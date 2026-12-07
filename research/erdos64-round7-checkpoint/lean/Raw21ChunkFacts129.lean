import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3678 : List Char := ['O','F','7','P','O','N','o','n','m','l','w','x','V','W','-','5','6']
theorem raw21_chunk_checked_3678 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3678 raw21ChunkInput3678=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3678 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3678 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3678 [] raw21_chunk_checked_3678
#print axioms raw21_chunk_evidence_3678

def raw21ChunkInput3679 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j']
theorem raw21_chunk_checked_3679 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3679 raw21ChunkInput3679=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3679 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3679 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3679 [] raw21_chunk_checked_3679
#print axioms raw21_chunk_evidence_3679

def raw21ChunkInput3680 : List Char := ['C','G','0','1','2','3','4','h','s','t','j','i','w','x','V','U','J','K']
theorem raw21_chunk_checked_3680 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3680 raw21ChunkInput3680=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3680 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3680 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3680 [] raw21_chunk_checked_3680
#print axioms raw21_chunk_evidence_3680

def raw21ChunkInput3681 : List Char := ['C','G','0','1','2','3','4','h','s','t','j','k','w','x','V','U','J','K']
theorem raw21_chunk_checked_3681 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3681 raw21ChunkInput3681=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3681 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3681 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3681 [] raw21_chunk_checked_3681
#print axioms raw21_chunk_evidence_3681

end FullTurnCertificate
