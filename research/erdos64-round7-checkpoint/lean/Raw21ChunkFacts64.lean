import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput318 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','v','u','Y','Z','a','A','B']
theorem raw21_chunk_checked_318 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode318 raw21ChunkInput318=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_318 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode318 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput318 [] raw21_chunk_checked_318
#print axioms raw21_chunk_evidence_318

def raw21ChunkInput319 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','y','j']
theorem raw21_chunk_checked_319 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode319 raw21ChunkInput319=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_319 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode319 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput319 [] raw21_chunk_checked_319
#print axioms raw21_chunk_evidence_319

def raw21ChunkInput320 : List Char := ['O','D','P','O','N','o','n','m','l','y','z','-','5','6','7']
theorem raw21_chunk_checked_320 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode320 raw21ChunkInput320=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_320 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode320 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput320 [] raw21_chunk_checked_320
#print axioms raw21_chunk_evidence_320

def raw21ChunkInput321 : List Char := ['C','G','0','1','L','Q','R','i','j','v','u','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_321 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode321 raw21ChunkInput321=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_321 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode321 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput321 [] raw21_chunk_checked_321
#print axioms raw21_chunk_evidence_321

end FullTurnCertificate
