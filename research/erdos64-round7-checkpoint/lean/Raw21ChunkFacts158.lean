import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4527 : List Char := ['C','G','1','2','3','4','5','6','z','y','x','w','v','j','i','R','Q','L']
theorem raw21_chunk_checked_4527 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4527 raw21ChunkInput4527=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4527 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4527 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4527 [] raw21_chunk_checked_4527
#print axioms raw21_chunk_evidence_4527

def raw21ChunkInput4528 : List Char := ['C','G','2','3','4','h','l','k','j','i','R','S','T','G','F','E','D','C']
theorem raw21_chunk_checked_4528 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4528 raw21ChunkInput4528=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4528 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4528 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4528 [] raw21_chunk_checked_4528
#print axioms raw21_chunk_evidence_4528

def raw21ChunkInput4529 : List Char := ['C','G','1','2','3','4','5','6','z','y','x','w','v','n','o','N','M','L']
theorem raw21_chunk_checked_4529 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4529 raw21ChunkInput4529=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4529 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4529 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4529 [] raw21_chunk_checked_4529
#print axioms raw21_chunk_evidence_4529

def raw21ChunkInput4530 : List Char := ['C','W','0','1','2','3','4','5','6','z','y','x','w','v','l','k','j','i','R','S','T','G','H','I','J','U','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_4530 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4530 raw21ChunkInput4530=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4530 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4530 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4530 [] raw21_chunk_checked_4530
#print axioms raw21_chunk_evidence_4530

end FullTurnCertificate
