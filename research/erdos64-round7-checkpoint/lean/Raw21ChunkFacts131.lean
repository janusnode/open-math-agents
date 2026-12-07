import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3686 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','s','t','u','n']
theorem raw21_chunk_checked_3686 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3686 raw21ChunkInput3686=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3686 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3686 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3686 [] raw21_chunk_checked_3686
#print axioms raw21_chunk_evidence_3686

def raw21ChunkInput3687 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','m','l','x','V','U','J','K']
theorem raw21_chunk_checked_3687 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3687 raw21ChunkInput3687=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3687 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3687 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3687 [] raw21_chunk_checked_3687
#print axioms raw21_chunk_evidence_3687

def raw21ChunkInput3688 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','m','l','k','V','U','J','K']
theorem raw21_chunk_checked_3688 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3688 raw21ChunkInput3688=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3688 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3688 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3688 [] raw21_chunk_checked_3688
#print axioms raw21_chunk_evidence_3688

def raw21ChunkInput3689 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','m','n','x','V','U','J','K']
theorem raw21_chunk_checked_3689 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3689 raw21ChunkInput3689=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3689 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3689 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3689 [] raw21_chunk_checked_3689
#print axioms raw21_chunk_evidence_3689

end FullTurnCertificate
