import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput306 : List Char := ['C','G','0','1','L','M','N','o','n','m','l','k','u','Y','Z','a','A','B']
theorem raw21_chunk_checked_306 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode306 raw21ChunkInput306=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_306 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode306 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput306 [] raw21_chunk_checked_306
#print axioms raw21_chunk_evidence_306

def raw21ChunkInput307 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','y','x']
theorem raw21_chunk_checked_307 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode307 raw21ChunkInput307=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_307 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode307 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput307 [] raw21_chunk_checked_307
#print axioms raw21_chunk_evidence_307

def raw21ChunkInput308 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','X','Y','u','j']
theorem raw21_chunk_checked_308 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode308 raw21ChunkInput308=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_308 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode308 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput308 [] raw21_chunk_checked_308
#print axioms raw21_chunk_evidence_308

def raw21ChunkInput309 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','X','Y','u','j']
theorem raw21_chunk_checked_309 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode309 raw21ChunkInput309=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_309 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode309 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput309 [] raw21_chunk_checked_309
#print axioms raw21_chunk_evidence_309

end FullTurnCertificate
