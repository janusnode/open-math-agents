import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput302 : List Char := ['O','F','j','i','R','Q','L','1','2','3','4','h','X','Y','u','l','k']
theorem raw21_chunk_checked_302 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode302 raw21ChunkInput302=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_302 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode302 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput302 [] raw21_chunk_checked_302
#print axioms raw21_chunk_evidence_302

def raw21ChunkInput303 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','k','u','Y','Z','a','A','B']
theorem raw21_chunk_checked_303 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode303 raw21ChunkInput303=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_303 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode303 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput303 [] raw21_chunk_checked_303
#print axioms raw21_chunk_evidence_303

def raw21ChunkInput304 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','k','u','Y','Z','a','A','B']
theorem raw21_chunk_checked_304 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode304 raw21ChunkInput304=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_304 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode304 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput304 [] raw21_chunk_checked_304
#print axioms raw21_chunk_evidence_304

def raw21ChunkInput305 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','k','u','Y','Z','a','A','B']
theorem raw21_chunk_checked_305 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode305 raw21ChunkInput305=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_305 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode305 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput305 [] raw21_chunk_checked_305
#print axioms raw21_chunk_evidence_305

end FullTurnCertificate
