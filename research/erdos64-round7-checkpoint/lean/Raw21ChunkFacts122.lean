import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3650 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','v','w','x','V','U','J','K']
theorem raw21_chunk_checked_3650 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3650 raw21ChunkInput3650=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3650 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3650 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3650 [] raw21_chunk_checked_3650
#print axioms raw21_chunk_evidence_3650

def raw21ChunkInput3651 : List Char := ['C','G','0','1','2','3','4','h','l','k','u','v','w','x','V','U','J','K']
theorem raw21_chunk_checked_3651 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3651 raw21ChunkInput3651=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3651 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3651 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3651 [] raw21_chunk_checked_3651
#print axioms raw21_chunk_evidence_3651

def raw21ChunkInput3652 : List Char := ['C','G','0','1','2','3','4','h','l','k','j','v','w','x','V','U','J','K']
theorem raw21_chunk_checked_3652 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3652 raw21ChunkInput3652=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3652 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3652 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3652 [] raw21_chunk_checked_3652
#print axioms raw21_chunk_evidence_3652

def raw21ChunkInput3653 : List Char := ['C','G','0','1','2','3','4','h','l','m','u','v','w','x','V','U','J','K']
theorem raw21_chunk_checked_3653 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3653 raw21ChunkInput3653=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3653 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3653 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3653 [] raw21_chunk_checked_3653
#print axioms raw21_chunk_evidence_3653

end FullTurnCertificate
