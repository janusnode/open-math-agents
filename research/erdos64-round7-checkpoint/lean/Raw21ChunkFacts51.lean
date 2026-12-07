import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput226 : List Char := ['O','D','P','O','N','o','n','m','l','k','z','-','5','6','7']
theorem raw21_chunk_checked_226 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode226 raw21ChunkInput226=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_226 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode226 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput226 [] raw21_chunk_checked_226
#print axioms raw21_chunk_evidence_226

def raw21ChunkInput227 : List Char := ['C','G','0','1','L','Q','R','i','j','k','w','v','u','W','V','U','J','K']
theorem raw21_chunk_checked_227 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode227 raw21ChunkInput227=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_227 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode227 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput227 [] raw21_chunk_checked_227
#print axioms raw21_chunk_evidence_227

def raw21ChunkInput228 : List Char := ['C','G','0','1','L','Q','R','i','j','k','w','v','u','W','V','U','J','K']
theorem raw21_chunk_checked_228 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode228 raw21ChunkInput228=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_228 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode228 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput228 [] raw21_chunk_checked_228
#print axioms raw21_chunk_evidence_228

def raw21ChunkInput229 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j']
theorem raw21_chunk_checked_229 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode229 raw21ChunkInput229=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_229 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode229 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput229 [] raw21_chunk_checked_229
#print axioms raw21_chunk_evidence_229

end FullTurnCertificate
