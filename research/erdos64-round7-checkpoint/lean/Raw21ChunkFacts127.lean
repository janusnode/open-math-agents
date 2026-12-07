import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3670 : List Char := ['O','D','7','P','O','N','o','n','m','t','s','h','4','5','6']
theorem raw21_chunk_checked_3670 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3670 raw21ChunkInput3670=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3670 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3670 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3670 [] raw21_chunk_checked_3670
#print axioms raw21_chunk_evidence_3670

def raw21ChunkInput3671 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','s','t','m','n']
theorem raw21_chunk_checked_3671 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3671 raw21ChunkInput3671=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3671 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3671 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3671 [] raw21_chunk_checked_3671
#print axioms raw21_chunk_evidence_3671

def raw21ChunkInput3672 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','s','t','m','n']
theorem raw21_chunk_checked_3672 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3672 raw21ChunkInput3672=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3672 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3672 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3672 [] raw21_chunk_checked_3672
#print axioms raw21_chunk_evidence_3672

def raw21ChunkInput3673 : List Char := ['C','G','0','1','2','3','4','h','s','t','l','k','w','x','V','U','J','K']
theorem raw21_chunk_checked_3673 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3673 raw21ChunkInput3673=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3673 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3673 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3673 [] raw21_chunk_checked_3673
#print axioms raw21_chunk_evidence_3673

end FullTurnCertificate
