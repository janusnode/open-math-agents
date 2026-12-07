import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3690 : List Char := ['O','F','7','P','O','N','o','n','m','l','u','t','s','h','4','5','6']
theorem raw21_chunk_checked_3690 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3690 raw21ChunkInput3690=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3690 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3690 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3690 [] raw21_chunk_checked_3690
#print axioms raw21_chunk_evidence_3690

def raw21ChunkInput3691 : List Char := ['O','D','7','P','O','N','o','n','m','x','V','W','-','5','6']
theorem raw21_chunk_checked_3691 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3691 raw21ChunkInput3691=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3691 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3691 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3691 [] raw21_chunk_checked_3691
#print axioms raw21_chunk_evidence_3691

def raw21ChunkInput3692 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','k','j','x','V','U','J','K']
theorem raw21_chunk_checked_3692 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3692 raw21ChunkInput3692=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3692 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3692 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3692 [] raw21_chunk_checked_3692
#print axioms raw21_chunk_evidence_3692

def raw21ChunkInput3693 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','k','l','x','V','U','J','K']
theorem raw21_chunk_checked_3693 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3693 raw21ChunkInput3693=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3693 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3693 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3693 [] raw21_chunk_checked_3693
#print axioms raw21_chunk_evidence_3693

end FullTurnCertificate
