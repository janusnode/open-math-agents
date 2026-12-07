import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput190 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','k','j','W','V','U','J','K']
theorem raw21_chunk_checked_190 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode190 raw21ChunkInput190=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_190 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode190 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput190 [] raw21_chunk_checked_190
#print axioms raw21_chunk_evidence_190

def raw21ChunkInput191 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','X','W','V','U','J','K']
theorem raw21_chunk_checked_191 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode191 raw21ChunkInput191=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_191 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode191 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput191 [] raw21_chunk_checked_191
#print axioms raw21_chunk_evidence_191

def raw21ChunkInput192 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','X','W','V','U','J','K']
theorem raw21_chunk_checked_192 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode192 raw21ChunkInput192=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_192 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode192 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput192 [] raw21_chunk_checked_192
#print axioms raw21_chunk_evidence_192

def raw21ChunkInput193 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','X','W','u','n']
theorem raw21_chunk_checked_193 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode193 raw21ChunkInput193=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_193 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode193 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput193 [] raw21_chunk_checked_193
#print axioms raw21_chunk_evidence_193

end FullTurnCertificate
