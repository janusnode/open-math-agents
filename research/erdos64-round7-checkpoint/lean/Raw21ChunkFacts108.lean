import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3589 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3589 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3589 raw21ChunkInput3589=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3589 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3589 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3589 [] raw21_chunk_checked_3589
#print axioms raw21_chunk_evidence_3589

def raw21ChunkInput3590 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3590 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3590 raw21ChunkInput3590=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3590 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3590 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3590 [] raw21_chunk_checked_3590
#print axioms raw21_chunk_evidence_3590

def raw21ChunkInput3591 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j']
theorem raw21_chunk_checked_3591 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3591 raw21ChunkInput3591=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3591 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3591 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3591 [] raw21_chunk_checked_3591
#print axioms raw21_chunk_evidence_3591

def raw21ChunkInput3592 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j']
theorem raw21_chunk_checked_3592 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3592 raw21ChunkInput3592=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3592 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3592 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3592 [] raw21_chunk_checked_3592
#print axioms raw21_chunk_evidence_3592

end FullTurnCertificate
