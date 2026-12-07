import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3601 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3601 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3601 raw21ChunkInput3601=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3601 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3601 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3601 [] raw21_chunk_checked_3601
#print axioms raw21_chunk_evidence_3601

def raw21ChunkInput3602 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','g','t','m','n']
theorem raw21_chunk_checked_3602 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3602 raw21ChunkInput3602=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3602 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3602 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3602 [] raw21_chunk_checked_3602
#print axioms raw21_chunk_evidence_3602

def raw21ChunkInput3603 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','g','t','m','n']
theorem raw21_chunk_checked_3603 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3603 raw21ChunkInput3603=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3603 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3603 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3603 [] raw21_chunk_checked_3603
#print axioms raw21_chunk_evidence_3603

def raw21ChunkInput3604 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','g','t','m','n']
theorem raw21_chunk_checked_3604 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3604 raw21ChunkInput3604=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3604 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3604 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3604 [] raw21_chunk_checked_3604
#print axioms raw21_chunk_evidence_3604

end FullTurnCertificate
