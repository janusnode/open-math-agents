import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput214 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','v','u','W','V','U','J','K']
theorem raw21_chunk_checked_214 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode214 raw21ChunkInput214=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_214 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode214 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput214 [] raw21_chunk_checked_214
#print axioms raw21_chunk_evidence_214

def raw21ChunkInput215 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','v','u','W','V','U','J','K']
theorem raw21_chunk_checked_215 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode215 raw21ChunkInput215=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_215 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode215 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput215 [] raw21_chunk_checked_215
#print axioms raw21_chunk_evidence_215

def raw21ChunkInput216 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','v','u','W','V','U','J','K']
theorem raw21_chunk_checked_216 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode216 raw21ChunkInput216=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_216 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode216 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput216 [] raw21_chunk_checked_216
#print axioms raw21_chunk_evidence_216

def raw21ChunkInput217 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','y','j']
theorem raw21_chunk_checked_217 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode217 raw21ChunkInput217=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_217 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode217 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput217 [] raw21_chunk_checked_217
#print axioms raw21_chunk_evidence_217

end FullTurnCertificate
