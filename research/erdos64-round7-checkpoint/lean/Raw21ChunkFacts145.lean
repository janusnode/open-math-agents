import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3743 : List Char := ['O','F','j','i','R','Q','L','1','2','3','4','h','g','t','u','l','k']
theorem raw21_chunk_checked_3743 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3743 raw21ChunkInput3743=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3743 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3743 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3743 [] raw21_chunk_checked_3743
#print axioms raw21_chunk_evidence_3743

def raw21ChunkInput3744 : List Char := ['C','G','0','1','2','3','4','h','g','t','u','k','j','x','V','U','J','K']
theorem raw21_chunk_checked_3744 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3744 raw21ChunkInput3744=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3744 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3744 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3744 [] raw21_chunk_checked_3744
#print axioms raw21_chunk_evidence_3744

def raw21ChunkInput3745 : List Char := ['C','G','0','1','2','3','4','h','g','t','u','k','l','x','V','U','J','K']
theorem raw21_chunk_checked_3745 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3745 raw21ChunkInput3745=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3745 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3745 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3745 [] raw21_chunk_checked_3745
#print axioms raw21_chunk_evidence_3745

def raw21ChunkInput3746 : List Char := ['C','G','0','1','2','3','4','h','g','t','u','k','l','m','V','U','J','K']
theorem raw21_chunk_checked_3746 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3746 raw21ChunkInput3746=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3746 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3746 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3746 [] raw21_chunk_checked_3746
#print axioms raw21_chunk_evidence_3746

end FullTurnCertificate
