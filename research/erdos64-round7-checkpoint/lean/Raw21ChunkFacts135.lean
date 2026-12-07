import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3702 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','v','l','m','V','U','J','K']
theorem raw21_chunk_checked_3702 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3702 raw21ChunkInput3702=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3702 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3702 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3702 [] raw21_chunk_checked_3702
#print axioms raw21_chunk_evidence_3702

def raw21ChunkInput3703 : List Char := ['O','F','j','i','R','Q','L','1','2','3','4','h','s','t','u','v','k']
theorem raw21_chunk_checked_3703 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3703 raw21ChunkInput3703=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3703 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3703 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3703 [] raw21_chunk_checked_3703
#print axioms raw21_chunk_evidence_3703

def raw21ChunkInput3704 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','v','j','k','V','U','J','K']
theorem raw21_chunk_checked_3704 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3704 raw21ChunkInput3704=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3704 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3704 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3704 [] raw21_chunk_checked_3704
#print axioms raw21_chunk_evidence_3704

def raw21ChunkInput3706 : List Char := ['C','G','0','1','2','3','4','h','g','t','u','v','w','x','V','U','J','K']
theorem raw21_chunk_checked_3706 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3706 raw21ChunkInput3706=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3706 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3706 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3706 [] raw21_chunk_checked_3706
#print axioms raw21_chunk_evidence_3706

end FullTurnCertificate
