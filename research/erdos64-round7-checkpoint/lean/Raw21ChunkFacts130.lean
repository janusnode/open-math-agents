import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3682 : List Char := ['C','G','0','1','2','3','4','h','s','t','j','k','l','x','V','U','J','K']
theorem raw21_chunk_checked_3682 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3682 raw21ChunkInput3682=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3682 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3682 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3682 [] raw21_chunk_checked_3682
#print axioms raw21_chunk_evidence_3682

def raw21ChunkInput3683 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','o','n','x','V','U','J','K']
theorem raw21_chunk_checked_3683 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3683 raw21ChunkInput3683=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3683 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3683 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3683 [] raw21_chunk_checked_3683
#print axioms raw21_chunk_evidence_3683

def raw21ChunkInput3684 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','o','n','m','V','U','J','K']
theorem raw21_chunk_checked_3684 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3684 raw21ChunkInput3684=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3684 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3684 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3684 [] raw21_chunk_checked_3684
#print axioms raw21_chunk_evidence_3684

def raw21ChunkInput3685 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','s','t','u','n']
theorem raw21_chunk_checked_3685 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3685 raw21ChunkInput3685=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3685 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3685 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3685 [] raw21_chunk_checked_3685
#print axioms raw21_chunk_evidence_3685

end FullTurnCertificate
