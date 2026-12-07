import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3731 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j']
theorem raw21_chunk_checked_3731 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3731 raw21ChunkInput3731=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3731 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3731 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3731 [] raw21_chunk_checked_3731
#print axioms raw21_chunk_evidence_3731

def raw21ChunkInput3732 : List Char := ['C','G','0','1','2','3','4','h','g','t','j','i','w','x','V','U','J','K']
theorem raw21_chunk_checked_3732 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3732 raw21ChunkInput3732=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3732 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3732 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3732 [] raw21_chunk_checked_3732
#print axioms raw21_chunk_evidence_3732

def raw21ChunkInput3733 : List Char := ['C','G','0','1','2','3','4','h','g','t','j','k','w','x','V','U','J','K']
theorem raw21_chunk_checked_3733 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3733 raw21ChunkInput3733=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3733 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3733 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3733 [] raw21_chunk_checked_3733
#print axioms raw21_chunk_evidence_3733

def raw21ChunkInput3734 : List Char := ['C','G','0','1','2','3','4','h','g','t','j','k','l','x','V','U','J','K']
theorem raw21_chunk_checked_3734 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3734 raw21ChunkInput3734=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3734 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3734 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3734 [] raw21_chunk_checked_3734
#print axioms raw21_chunk_evidence_3734

end FullTurnCertificate
