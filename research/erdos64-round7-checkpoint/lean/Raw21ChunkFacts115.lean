import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3617 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3617 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3617 raw21ChunkInput3617=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3617 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3617 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3617 [] raw21_chunk_checked_3617
#print axioms raw21_chunk_evidence_3617

def raw21ChunkInput3618 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','g','t','u','n']
theorem raw21_chunk_checked_3618 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3618 raw21ChunkInput3618=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3618 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3618 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3618 [] raw21_chunk_checked_3618
#print axioms raw21_chunk_evidence_3618

def raw21ChunkInput3619 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','g','t','u','n']
theorem raw21_chunk_checked_3619 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3619 raw21ChunkInput3619=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3619 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3619 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3619 [] raw21_chunk_checked_3619
#print axioms raw21_chunk_evidence_3619

def raw21ChunkInput3620 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3620 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3620 raw21ChunkInput3620=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3620 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3620 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3620 [] raw21_chunk_checked_3620
#print axioms raw21_chunk_evidence_3620

end FullTurnCertificate
