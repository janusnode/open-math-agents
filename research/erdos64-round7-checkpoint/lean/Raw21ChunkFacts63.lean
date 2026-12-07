import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput314 : List Char := ['O','D','P','O','N','o','n','m','l','y','z','-','5','6','7']
theorem raw21_chunk_checked_314 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode314 raw21ChunkInput314=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_314 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode314 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput314 [] raw21_chunk_checked_314
#print axioms raw21_chunk_evidence_314

def raw21ChunkInput315 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j']
theorem raw21_chunk_checked_315 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode315 raw21ChunkInput315=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_315 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode315 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput315 [] raw21_chunk_checked_315
#print axioms raw21_chunk_evidence_315

def raw21ChunkInput316 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','v','u','Y','Z','a','A','B']
theorem raw21_chunk_checked_316 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode316 raw21ChunkInput316=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_316 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode316 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput316 [] raw21_chunk_checked_316
#print axioms raw21_chunk_evidence_316

def raw21ChunkInput317 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','v','u','Y','Z','a','A','B']
theorem raw21_chunk_checked_317 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode317 raw21ChunkInput317=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_317 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode317 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput317 [] raw21_chunk_checked_317
#print axioms raw21_chunk_evidence_317

end FullTurnCertificate
