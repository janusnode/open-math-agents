import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3637 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3637 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3637 raw21ChunkInput3637=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3637 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3637 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3637 [] raw21_chunk_checked_3637
#print axioms raw21_chunk_evidence_3637

def raw21ChunkInput3638 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3638 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3638 raw21ChunkInput3638=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3638 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3638 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3638 [] raw21_chunk_checked_3638
#print axioms raw21_chunk_evidence_3638

def raw21ChunkInput3639 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','W','X','j']
theorem raw21_chunk_checked_3639 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3639 raw21ChunkInput3639=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3639 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3639 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3639 [] raw21_chunk_checked_3639
#print axioms raw21_chunk_evidence_3639

def raw21ChunkInput3640 : List Char := ['O','F','j','i','R','Q','L','1','2','3','4','h','g','t','u','v','k']
theorem raw21_chunk_checked_3640 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3640 raw21ChunkInput3640=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3640 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3640 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3640 [] raw21_chunk_checked_3640
#print axioms raw21_chunk_evidence_3640

end FullTurnCertificate
