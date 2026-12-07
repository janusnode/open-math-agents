import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3707 : List Char := ['C','G','0','1','2','3','4','h','g','m','l','v','w','x','V','U','J','K']
theorem raw21_chunk_checked_3707 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3707 raw21ChunkInput3707=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3707 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3707 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3707 [] raw21_chunk_checked_3707
#print axioms raw21_chunk_evidence_3707

def raw21ChunkInput3708 : List Char := ['C','G','0','1','2','3','4','h','g','m','l','k','w','x','V','U','J','K']
theorem raw21_chunk_checked_3708 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3708 raw21ChunkInput3708=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3708 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3708 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3708 [] raw21_chunk_checked_3708
#print axioms raw21_chunk_evidence_3708

def raw21ChunkInput3709 : List Char := ['C','G','0','1','2','3','4','h','g','m','n','v','w','x','V','U','J','K']
theorem raw21_chunk_checked_3709 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3709 raw21ChunkInput3709=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3709 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3709 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3709 [] raw21_chunk_checked_3709
#print axioms raw21_chunk_evidence_3709

def raw21ChunkInput3710 : List Char := ['C','G','0','1','2','3','4','h','g','m','n','o','w','x','V','U','J','K']
theorem raw21_chunk_checked_3710 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3710 raw21ChunkInput3710=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3710 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3710 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3710 [] raw21_chunk_checked_3710
#print axioms raw21_chunk_evidence_3710

end FullTurnCertificate
