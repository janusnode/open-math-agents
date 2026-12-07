import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3751 : List Char := ['C','G','0','1','2','3','4','h','g','t','u','v','n','m','V','U','J','K']
theorem raw21_chunk_checked_3751 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3751 raw21ChunkInput3751=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3751 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3751 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3751 [] raw21_chunk_checked_3751
#print axioms raw21_chunk_evidence_3751

def raw21ChunkInput3752 : List Char := ['O','F','j','i','R','Q','L','1','2','3','4','5','-','W','V','l','k']
theorem raw21_chunk_checked_3752 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3752 raw21ChunkInput3752=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3752 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3752 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3752 [] raw21_chunk_checked_3752
#print axioms raw21_chunk_evidence_3752

def raw21ChunkInput3753 : List Char := ['C','G','0','1','2','3','4','h','g','t','u','v','l','k','V','U','J','K']
theorem raw21_chunk_checked_3753 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3753 raw21ChunkInput3753=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3753 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3753 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3753 [] raw21_chunk_checked_3753
#print axioms raw21_chunk_evidence_3753

def raw21ChunkInput3754 : List Char := ['C','G','0','1','2','3','4','h','g','t','u','v','l','m','V','U','J','K']
theorem raw21_chunk_checked_3754 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3754 raw21ChunkInput3754=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3754 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3754 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3754 [] raw21_chunk_checked_3754
#print axioms raw21_chunk_evidence_3754

end FullTurnCertificate
