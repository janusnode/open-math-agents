import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3735 : List Char := ['C','G','0','1','2','3','4','h','g','t','u','o','n','x','V','U','J','K']
theorem raw21_chunk_checked_3735 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3735 raw21ChunkInput3735=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3735 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3735 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3735 [] raw21_chunk_checked_3735
#print axioms raw21_chunk_evidence_3735

def raw21ChunkInput3736 : List Char := ['C','G','0','1','2','3','4','h','g','t','u','o','n','m','V','U','J','K']
theorem raw21_chunk_checked_3736 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3736 raw21ChunkInput3736=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3736 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3736 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3736 [] raw21_chunk_checked_3736
#print axioms raw21_chunk_evidence_3736

def raw21ChunkInput3737 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','g','t','u','n']
theorem raw21_chunk_checked_3737 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3737 raw21ChunkInput3737=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3737 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3737 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3737 [] raw21_chunk_checked_3737
#print axioms raw21_chunk_evidence_3737

def raw21ChunkInput3738 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','g','t','u','n']
theorem raw21_chunk_checked_3738 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3738 raw21ChunkInput3738=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3738 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3738 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3738 [] raw21_chunk_checked_3738
#print axioms raw21_chunk_evidence_3738

end FullTurnCertificate
