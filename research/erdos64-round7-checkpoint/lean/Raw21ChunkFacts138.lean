import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3715 : List Char := ['C','G','0','1','2','3','4','h','g','k','j','v','w','x','V','U','J','K']
theorem raw21_chunk_checked_3715 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3715 raw21ChunkInput3715=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3715 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3715 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3715 [] raw21_chunk_checked_3715
#print axioms raw21_chunk_evidence_3715

def raw21ChunkInput3716 : List Char := ['C','G','0','1','2','3','4','h','g','k','j','i','w','x','V','U','J','K']
theorem raw21_chunk_checked_3716 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3716 raw21ChunkInput3716=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3716 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3716 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3716 [] raw21_chunk_checked_3716
#print axioms raw21_chunk_evidence_3716

def raw21ChunkInput3717 : List Char := ['C','G','0','1','2','3','4','h','g','k','l','v','w','x','V','U','J','K']
theorem raw21_chunk_checked_3717 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3717 raw21ChunkInput3717=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3717 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3717 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3717 [] raw21_chunk_checked_3717
#print axioms raw21_chunk_evidence_3717

def raw21ChunkInput3718 : List Char := ['C','G','0','1','2','3','4','h','g','k','l','m','w','x','V','U','J','K']
theorem raw21_chunk_checked_3718 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3718 raw21ChunkInput3718=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3718 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3718 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3718 [] raw21_chunk_checked_3718
#print axioms raw21_chunk_evidence_3718

end FullTurnCertificate
