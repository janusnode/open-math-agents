import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput222 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','X','W','u','v']
theorem raw21_chunk_checked_222 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode222 raw21ChunkInput222=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_222 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode222 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput222 [] raw21_chunk_checked_222
#print axioms raw21_chunk_evidence_222

def raw21ChunkInput223 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','X','W','u','v']
theorem raw21_chunk_checked_223 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode223 raw21ChunkInput223=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_223 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode223 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput223 [] raw21_chunk_checked_223
#print axioms raw21_chunk_evidence_223

def raw21ChunkInput224 : List Char := ['C','G','0','1','L','M','N','o','n','m','w','v','u','W','V','U','J','K']
theorem raw21_chunk_checked_224 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode224 raw21ChunkInput224=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_224 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode224 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput224 [] raw21_chunk_checked_224
#print axioms raw21_chunk_evidence_224

def raw21ChunkInput225 : List Char := ['C','G','0','1','L','M','N','o','n','m','w','v','u','W','V','U','J','K']
theorem raw21_chunk_checked_225 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode225 raw21ChunkInput225=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_225 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode225 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput225 [] raw21_chunk_checked_225
#print axioms raw21_chunk_evidence_225

end FullTurnCertificate
