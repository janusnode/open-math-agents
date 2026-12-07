import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3654 : List Char := ['C','G','0','1','2','3','4','h','l','m','n','v','w','x','V','U','J','K']
theorem raw21_chunk_checked_3654 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3654 raw21ChunkInput3654=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3654 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3654 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3654 [] raw21_chunk_checked_3654
#print axioms raw21_chunk_evidence_3654

def raw21ChunkInput3655 : List Char := ['C','G','0','1','2','3','4','h','s','m','l','v','w','x','V','U','J','K']
theorem raw21_chunk_checked_3655 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3655 raw21ChunkInput3655=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3655 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3655 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3655 [] raw21_chunk_checked_3655
#print axioms raw21_chunk_evidence_3655

def raw21ChunkInput3656 : List Char := ['C','G','0','1','2','3','4','h','s','m','l','k','w','x','V','U','J','K']
theorem raw21_chunk_checked_3656 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3656 raw21ChunkInput3656=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3656 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3656 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3656 [] raw21_chunk_checked_3656
#print axioms raw21_chunk_evidence_3656

def raw21ChunkInput3657 : List Char := ['C','G','0','1','2','3','4','h','s','m','n','v','w','x','V','U','J','K']
theorem raw21_chunk_checked_3657 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3657 raw21ChunkInput3657=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3657 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3657 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3657 [] raw21_chunk_checked_3657
#print axioms raw21_chunk_evidence_3657

end FullTurnCertificate
