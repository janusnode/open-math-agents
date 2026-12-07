import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3621 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3621 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3621 raw21ChunkInput3621=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3621 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3621 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3621 [] raw21_chunk_checked_3621
#print axioms raw21_chunk_evidence_3621

def raw21ChunkInput3622 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3622 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3622 raw21ChunkInput3622=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3622 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3622 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3622 [] raw21_chunk_checked_3622
#print axioms raw21_chunk_evidence_3622

def raw21ChunkInput3623 : List Char := ['O','F','j','i','R','Q','L','1','2','3','4','h','g','t','u','l','k']
theorem raw21_chunk_checked_3623 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3623 raw21ChunkInput3623=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3623 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3623 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3623 [] raw21_chunk_checked_3623
#print axioms raw21_chunk_evidence_3623

def raw21ChunkInput3624 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','W','X','j']
theorem raw21_chunk_checked_3624 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3624 raw21ChunkInput3624=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3624 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3624 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3624 [] raw21_chunk_checked_3624
#print axioms raw21_chunk_evidence_3624

end FullTurnCertificate
