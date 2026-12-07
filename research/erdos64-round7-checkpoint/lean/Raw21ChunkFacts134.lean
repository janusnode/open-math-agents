import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3698 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','i','j','k','V','U','J','K']
theorem raw21_chunk_checked_3698 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3698 raw21ChunkInput3698=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3698 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3698 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3698 [] raw21_chunk_checked_3698
#print axioms raw21_chunk_evidence_3698

def raw21ChunkInput3699 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','v','n','m','V','U','J','K']
theorem raw21_chunk_checked_3699 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3699 raw21ChunkInput3699=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3699 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3699 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3699 [] raw21_chunk_checked_3699
#print axioms raw21_chunk_evidence_3699

def raw21ChunkInput3700 : List Char := ['O','F','j','i','R','Q','L','1','2','3','4','5','-','W','V','l','k']
theorem raw21_chunk_checked_3700 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3700 raw21ChunkInput3700=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3700 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3700 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3700 [] raw21_chunk_checked_3700
#print axioms raw21_chunk_evidence_3700

def raw21ChunkInput3701 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','v','l','k','V','U','J','K']
theorem raw21_chunk_checked_3701 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3701 raw21ChunkInput3701=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3701 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3701 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3701 [] raw21_chunk_checked_3701
#print axioms raw21_chunk_evidence_3701

end FullTurnCertificate
