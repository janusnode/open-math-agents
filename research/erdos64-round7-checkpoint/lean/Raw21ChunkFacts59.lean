import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput298 : List Char := ['C','G','0','1','L','M','N','o','n','m','u','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_298 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode298 raw21ChunkInput298=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_298 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode298 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput298 [] raw21_chunk_checked_298
#print axioms raw21_chunk_evidence_298

def raw21ChunkInput299 : List Char := ['C','G','0','1','L','M','N','o','n','m','u','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_299 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode299 raw21ChunkInput299=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_299 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode299 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput299 [] raw21_chunk_checked_299
#print axioms raw21_chunk_evidence_299

def raw21ChunkInput300 : List Char := ['O','F','j','i','R','Q','L','1','2','3','4','h','X','Y','u','l','k']
theorem raw21_chunk_checked_300 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode300 raw21ChunkInput300=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_300 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode300 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput300 [] raw21_chunk_checked_300
#print axioms raw21_chunk_evidence_300

def raw21ChunkInput301 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','y','j']
theorem raw21_chunk_checked_301 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode301 raw21ChunkInput301=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_301 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode301 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput301 [] raw21_chunk_checked_301
#print axioms raw21_chunk_evidence_301

end FullTurnCertificate
