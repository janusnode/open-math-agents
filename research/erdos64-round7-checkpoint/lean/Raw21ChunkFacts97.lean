import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3544 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','s','t','m','n']
theorem raw21_chunk_checked_3544 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3544 raw21ChunkInput3544=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3544 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3544 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3544 [] raw21_chunk_checked_3544
#print axioms raw21_chunk_evidence_3544

def raw21ChunkInput3545 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','s','t','m','n']
theorem raw21_chunk_checked_3545 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3545 raw21ChunkInput3545=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3545 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3545 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3545 [] raw21_chunk_checked_3545
#print axioms raw21_chunk_evidence_3545

def raw21ChunkInput3546 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3546 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3546 raw21ChunkInput3546=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3546 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3546 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3546 [] raw21_chunk_checked_3546
#print axioms raw21_chunk_evidence_3546

def raw21ChunkInput3547 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3547 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3547 raw21ChunkInput3547=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3547 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3547 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3547 [] raw21_chunk_checked_3547
#print axioms raw21_chunk_evidence_3547

end FullTurnCertificate
