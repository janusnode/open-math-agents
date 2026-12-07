import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3674 : List Char := ['C','G','0','1','2','3','4','h','s','t','l','k','j','x','V','U','J','K']
theorem raw21_chunk_checked_3674 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3674 raw21ChunkInput3674=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3674 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3674 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3674 [] raw21_chunk_checked_3674
#print axioms raw21_chunk_evidence_3674

def raw21ChunkInput3675 : List Char := ['C','G','0','1','2','3','4','h','s','t','l','m','w','x','V','U','J','K']
theorem raw21_chunk_checked_3675 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3675 raw21ChunkInput3675=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3675 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3675 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3675 [] raw21_chunk_checked_3675
#print axioms raw21_chunk_evidence_3675

def raw21ChunkInput3676 : List Char := ['C','G','0','1','2','3','4','h','s','t','l','m','n','x','V','U','J','K']
theorem raw21_chunk_checked_3676 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3676 raw21ChunkInput3676=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3676 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3676 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3676 [] raw21_chunk_checked_3676
#print axioms raw21_chunk_evidence_3676

def raw21ChunkInput3677 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j']
theorem raw21_chunk_checked_3677 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3677 raw21ChunkInput3677=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3677 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3677 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3677 [] raw21_chunk_checked_3677
#print axioms raw21_chunk_evidence_3677

end FullTurnCertificate
