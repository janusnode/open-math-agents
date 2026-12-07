import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput206 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','X','W','u','j']
theorem raw21_chunk_checked_206 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode206 raw21ChunkInput206=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_206 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode206 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput206 [] raw21_chunk_checked_206
#print axioms raw21_chunk_evidence_206

def raw21ChunkInput207 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','X','W','u','j']
theorem raw21_chunk_checked_207 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode207 raw21ChunkInput207=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_207 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode207 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput207 [] raw21_chunk_checked_207
#print axioms raw21_chunk_evidence_207

def raw21ChunkInput208 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','X','W','V','U','J','K']
theorem raw21_chunk_checked_208 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode208 raw21ChunkInput208=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_208 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode208 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput208 [] raw21_chunk_checked_208
#print axioms raw21_chunk_evidence_208

def raw21ChunkInput209 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','X','W','V','U','J','K']
theorem raw21_chunk_checked_209 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode209 raw21ChunkInput209=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_209 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode209 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput209 [] raw21_chunk_checked_209
#print axioms raw21_chunk_evidence_209

end FullTurnCertificate
