import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput202 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','k','u','W','V','U','J','K']
theorem raw21_chunk_checked_202 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode202 raw21ChunkInput202=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_202 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode202 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput202 [] raw21_chunk_checked_202
#print axioms raw21_chunk_evidence_202

def raw21ChunkInput203 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','k','u','W','V','U','J','K']
theorem raw21_chunk_checked_203 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode203 raw21ChunkInput203=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_203 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode203 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput203 [] raw21_chunk_checked_203
#print axioms raw21_chunk_evidence_203

def raw21ChunkInput204 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','k','u','W','V','U','J','K']
theorem raw21_chunk_checked_204 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode204 raw21ChunkInput204=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_204 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode204 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput204 [] raw21_chunk_checked_204
#print axioms raw21_chunk_evidence_204

def raw21ChunkInput205 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','y','x']
theorem raw21_chunk_checked_205 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode205 raw21ChunkInput205=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_205 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode205 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput205 [] raw21_chunk_checked_205
#print axioms raw21_chunk_evidence_205

end FullTurnCertificate
