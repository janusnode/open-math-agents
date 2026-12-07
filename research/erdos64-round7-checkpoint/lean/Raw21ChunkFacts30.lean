import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput130 : List Char := ['C','G','1','2','3','4','5','-','z','y','m','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_130 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode130 raw21ChunkInput130=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_130 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode130 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput130 [] raw21_chunk_checked_130
#print axioms raw21_chunk_evidence_130

def raw21ChunkInput131 : List Char := ['O','D','R','i','x','y','z','-','5','4','3','2','1','L','Q']
theorem raw21_chunk_checked_131 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode131 raw21ChunkInput131=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_131 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode131 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput131 [] raw21_chunk_checked_131
#print axioms raw21_chunk_evidence_131

def raw21ChunkInput132 : List Char := ['O','F','i','j','k','x','y','z','-','5','4','3','2','1','L','Q','R']
theorem raw21_chunk_checked_132 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode132 raw21ChunkInput132=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_132 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode132 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput132 [] raw21_chunk_checked_132
#print axioms raw21_chunk_evidence_132

def raw21ChunkInput133 : List Char := ['O','D','P','O','N','o','n','m','l','y','z','-','5','6','7']
theorem raw21_chunk_checked_133 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode133 raw21ChunkInput133=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_133 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode133 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput133 [] raw21_chunk_checked_133
#print axioms raw21_chunk_evidence_133

end FullTurnCertificate
