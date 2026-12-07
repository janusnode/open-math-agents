import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput198 : List Char := ['O','F','j','i','R','Q','L','1','2','3','4','h','X','W','u','l','k']
theorem raw21_chunk_checked_198 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode198 raw21ChunkInput198=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_198 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode198 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput198 [] raw21_chunk_checked_198
#print axioms raw21_chunk_evidence_198

def raw21ChunkInput199 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','y','j']
theorem raw21_chunk_checked_199 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode199 raw21ChunkInput199=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_199 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode199 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput199 [] raw21_chunk_checked_199
#print axioms raw21_chunk_evidence_199

def raw21ChunkInput200 : List Char := ['O','F','j','i','R','Q','L','1','2','3','4','h','X','W','u','l','k']
theorem raw21_chunk_checked_200 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode200 raw21ChunkInput200=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_200 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode200 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput200 [] raw21_chunk_checked_200
#print axioms raw21_chunk_evidence_200

def raw21ChunkInput201 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','k','u','W','V','U','J','K']
theorem raw21_chunk_checked_201 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode201 raw21ChunkInput201=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_201 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode201 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput201 [] raw21_chunk_checked_201
#print axioms raw21_chunk_evidence_201

end FullTurnCertificate
