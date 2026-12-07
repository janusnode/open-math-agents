import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3719 : List Char := ['C','G','0','1','2','3','4','h','g','t','n','m','w','x','V','U','J','K']
theorem raw21_chunk_checked_3719 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3719 raw21ChunkInput3719=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3719 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3719 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3719 [] raw21_chunk_checked_3719
#print axioms raw21_chunk_evidence_3719

def raw21ChunkInput3720 : List Char := ['C','G','0','1','2','3','4','h','g','t','n','m','l','x','V','U','J','K']
theorem raw21_chunk_checked_3720 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3720 raw21ChunkInput3720=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3720 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3720 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3720 [] raw21_chunk_checked_3720
#print axioms raw21_chunk_evidence_3720

def raw21ChunkInput3721 : List Char := ['C','G','0','1','2','3','4','h','g','t','n','o','w','x','V','U','J','K']
theorem raw21_chunk_checked_3721 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3721 raw21ChunkInput3721=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3721 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3721 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3721 [] raw21_chunk_checked_3721
#print axioms raw21_chunk_evidence_3721

def raw21ChunkInput3722 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','g','t','m','n']
theorem raw21_chunk_checked_3722 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3722 raw21ChunkInput3722=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3722 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3722 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3722 [] raw21_chunk_checked_3722
#print axioms raw21_chunk_evidence_3722

end FullTurnCertificate
