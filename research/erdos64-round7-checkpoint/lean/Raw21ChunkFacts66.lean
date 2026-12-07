import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput326 : List Char := ['C','G','0','1','L','M','N','o','n','m','w','v','u','Y','Z','a','A','B']
theorem raw21_chunk_checked_326 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode326 raw21ChunkInput326=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_326 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode326 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput326 [] raw21_chunk_checked_326
#print axioms raw21_chunk_evidence_326

def raw21ChunkInput327 : List Char := ['C','G','0','1','L','M','N','o','n','m','w','v','u','Y','Z','a','A','B']
theorem raw21_chunk_checked_327 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode327 raw21ChunkInput327=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_327 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode327 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput327 [] raw21_chunk_checked_327
#print axioms raw21_chunk_evidence_327

def raw21ChunkInput328 : List Char := ['O','D','P','O','N','o','n','m','l','k','z','-','5','6','7']
theorem raw21_chunk_checked_328 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode328 raw21ChunkInput328=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_328 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode328 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput328 [] raw21_chunk_checked_328
#print axioms raw21_chunk_evidence_328

def raw21ChunkInput329 : List Char := ['C','G','0','1','L','Q','R','i','j','k','w','v','u','Y','Z','a','A','B']
theorem raw21_chunk_checked_329 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode329 raw21ChunkInput329=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_329 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode329 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput329 [] raw21_chunk_checked_329
#print axioms raw21_chunk_evidence_329

end FullTurnCertificate
