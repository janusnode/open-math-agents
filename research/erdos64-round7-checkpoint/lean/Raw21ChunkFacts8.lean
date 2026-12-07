import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput41 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','k','j','i','R','Q','L']
theorem raw21_chunk_checked_41 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode41 raw21ChunkInput41=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_41 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode41 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput41 [] raw21_chunk_checked_41
#print axioms raw21_chunk_evidence_41

def raw21ChunkInput42 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_42 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode42 raw21ChunkInput42=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_42 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode42 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput42 [] raw21_chunk_checked_42
#print axioms raw21_chunk_evidence_42

def raw21ChunkInput43 : List Char := ['C','W','0','1','2','3','4','5','-','z','y','x','n','m','l','k','j','i','R','S','T','G','H','I','J','U','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_43 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode43 raw21ChunkInput43=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_43 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode43 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput43 [] raw21_chunk_checked_43
#print axioms raw21_chunk_evidence_43

def raw21ChunkInput44 : List Char := ['C','G','1','2','3','4','5','-','z','y','m','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_44 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode44 raw21ChunkInput44=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_44 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode44 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput44 [] raw21_chunk_checked_44
#print axioms raw21_chunk_evidence_44

end FullTurnCertificate
