import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3609 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j']
theorem raw21_chunk_checked_3609 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3609 raw21ChunkInput3609=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3609 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3609 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3609 [] raw21_chunk_checked_3609
#print axioms raw21_chunk_evidence_3609

def raw21ChunkInput3610 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','W','X','x']
theorem raw21_chunk_checked_3610 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3610 raw21ChunkInput3610=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3610 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3610 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3610 [] raw21_chunk_checked_3610
#print axioms raw21_chunk_evidence_3610

def raw21ChunkInput3611 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j']
theorem raw21_chunk_checked_3611 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3611 raw21ChunkInput3611=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3611 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3611 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3611 [] raw21_chunk_checked_3611
#print axioms raw21_chunk_evidence_3611

def raw21ChunkInput3612 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j']
theorem raw21_chunk_checked_3612 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3612 raw21ChunkInput3612=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3612 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3612 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3612 [] raw21_chunk_checked_3612
#print axioms raw21_chunk_evidence_3612

end FullTurnCertificate
