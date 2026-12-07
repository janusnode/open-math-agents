import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3658 : List Char := ['C','G','0','1','2','3','4','h','s','m','n','o','w','x','V','U','J','K']
theorem raw21_chunk_checked_3658 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3658 raw21ChunkInput3658=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3658 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3658 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3658 [] raw21_chunk_checked_3658
#print axioms raw21_chunk_evidence_3658

def raw21ChunkInput3659 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j']
theorem raw21_chunk_checked_3659 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3659 raw21ChunkInput3659=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3659 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3659 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3659 [] raw21_chunk_checked_3659
#print axioms raw21_chunk_evidence_3659

def raw21ChunkInput3660 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j']
theorem raw21_chunk_checked_3660 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3660 raw21ChunkInput3660=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3660 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3660 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3660 [] raw21_chunk_checked_3660
#print axioms raw21_chunk_evidence_3660

def raw21ChunkInput3661 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j']
theorem raw21_chunk_checked_3661 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3661 raw21ChunkInput3661=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3661 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3661 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3661 [] raw21_chunk_checked_3661
#print axioms raw21_chunk_evidence_3661

end FullTurnCertificate
