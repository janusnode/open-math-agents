import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput9 : List Char := ['C','W','0','1','2','3','4','h','s','t','u','v','w','x','y','z','-','5','6','7','P','O','N','M','L','Q','R','S','T','G','H','I','J','K']
theorem raw21_chunk_checked_9 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode9 raw21ChunkInput9=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_9 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode9 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput9 [] raw21_chunk_checked_9
#print axioms raw21_chunk_evidence_9

def raw21ChunkInput10 : List Char := ['C','G','2','3','4','h','l','k','j','i','R','S','T','G','F','E','D','C']
theorem raw21_chunk_checked_10 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode10 raw21ChunkInput10=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_10 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode10 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput10 [] raw21_chunk_checked_10
#print axioms raw21_chunk_evidence_10

def raw21ChunkInput11 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','v','j','i','R','Q','L']
theorem raw21_chunk_checked_11 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode11 raw21ChunkInput11=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_11 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode11 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput11 [] raw21_chunk_checked_11
#print axioms raw21_chunk_evidence_11

def raw21ChunkInput12 : List Char := ['C','G','2','3','4','h','l','k','j','i','R','S','T','G','F','E','D','C']
theorem raw21_chunk_checked_12 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode12 raw21ChunkInput12=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_12 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode12 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput12 [] raw21_chunk_checked_12
#print axioms raw21_chunk_evidence_12

end FullTurnCertificate
