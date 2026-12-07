import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput186 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','X','W','k','j']
theorem raw21_chunk_checked_186 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode186 raw21ChunkInput186=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_186 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode186 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput186 [] raw21_chunk_checked_186
#print axioms raw21_chunk_evidence_186

def raw21ChunkInput187 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','X','W','k','j']
theorem raw21_chunk_checked_187 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode187 raw21ChunkInput187=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_187 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode187 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput187 [] raw21_chunk_checked_187
#print axioms raw21_chunk_evidence_187

def raw21ChunkInput188 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','k','j','W','V','U','J','K']
theorem raw21_chunk_checked_188 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode188 raw21ChunkInput188=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_188 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode188 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput188 [] raw21_chunk_checked_188
#print axioms raw21_chunk_evidence_188

def raw21ChunkInput189 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','k','j','W','V','U','J','K']
theorem raw21_chunk_checked_189 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode189 raw21ChunkInput189=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_189 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode189 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput189 [] raw21_chunk_checked_189
#print axioms raw21_chunk_evidence_189

end FullTurnCertificate
