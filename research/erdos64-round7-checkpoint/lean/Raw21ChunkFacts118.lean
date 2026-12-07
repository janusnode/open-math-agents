import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3629 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3629 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3629 raw21ChunkInput3629=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3629 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3629 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3629 [] raw21_chunk_checked_3629
#print axioms raw21_chunk_evidence_3629

def raw21ChunkInput3630 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','W','X','x']
theorem raw21_chunk_checked_3630 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3630 raw21ChunkInput3630=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3630 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3630 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3630 [] raw21_chunk_checked_3630
#print axioms raw21_chunk_evidence_3630

def raw21ChunkInput3631 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','t','u','j']
theorem raw21_chunk_checked_3631 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3631 raw21ChunkInput3631=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3631 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3631 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3631 [] raw21_chunk_checked_3631
#print axioms raw21_chunk_evidence_3631

def raw21ChunkInput3632 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','t','u','j']
theorem raw21_chunk_checked_3632 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3632 raw21ChunkInput3632=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3632 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3632 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3632 [] raw21_chunk_checked_3632
#print axioms raw21_chunk_evidence_3632

end FullTurnCertificate
