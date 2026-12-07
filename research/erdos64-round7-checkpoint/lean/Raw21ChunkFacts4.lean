import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput25 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','m','n','o','N','M','L']
theorem raw21_chunk_checked_25 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode25 raw21ChunkInput25=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_25 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode25 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput25 [] raw21_chunk_checked_25
#print axioms raw21_chunk_evidence_25

def raw21ChunkInput26 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','m','n','o','N','M','L']
theorem raw21_chunk_checked_26 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode26 raw21ChunkInput26=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_26 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode26 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput26 [] raw21_chunk_checked_26
#print axioms raw21_chunk_evidence_26

def raw21ChunkInput27 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_27 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode27 raw21ChunkInput27=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_27 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode27 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput27 [] raw21_chunk_checked_27
#print axioms raw21_chunk_evidence_27

def raw21ChunkInput28 : List Char := ['C','G','1','2','3','4','h','s','t','n','m','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_28 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode28 raw21ChunkInput28=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_28 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode28 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput28 [] raw21_chunk_checked_28
#print axioms raw21_chunk_evidence_28

end FullTurnCertificate
