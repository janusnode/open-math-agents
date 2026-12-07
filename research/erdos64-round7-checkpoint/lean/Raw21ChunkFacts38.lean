import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput174 : List Char := ['C','G','0','1','L','Q','R','i','j','k','l','m','n','W','V','U','J','K']
theorem raw21_chunk_checked_174 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode174 raw21ChunkInput174=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_174 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode174 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput174 [] raw21_chunk_checked_174
#print axioms raw21_chunk_evidence_174

def raw21ChunkInput175 : List Char := ['C','G','0','1','L','Q','R','i','j','k','l','m','n','W','V','U','J','K']
theorem raw21_chunk_checked_175 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode175 raw21ChunkInput175=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_175 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode175 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput175 [] raw21_chunk_checked_175
#print axioms raw21_chunk_evidence_175

def raw21ChunkInput176 : List Char := ['C','G','0','1','L','Q','R','i','j','k','l','m','n','W','V','U','J','K']
theorem raw21_chunk_checked_176 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode176 raw21ChunkInput176=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_176 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode176 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput176 [] raw21_chunk_checked_176
#print axioms raw21_chunk_evidence_176

def raw21ChunkInput177 : List Char := ['O','D','o','N','M','L','1','2','3','4','h','X','W','m','n']
theorem raw21_chunk_checked_177 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode177 raw21ChunkInput177=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_177 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode177 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput177 [] raw21_chunk_checked_177
#print axioms raw21_chunk_evidence_177

end FullTurnCertificate
