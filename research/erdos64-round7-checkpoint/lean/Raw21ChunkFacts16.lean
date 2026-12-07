import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput73 : List Char := ['C','G','5','6','7','P','O','N','M','L','Q','R','i','j','k','l','z','-']
theorem raw21_chunk_checked_73 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode73 raw21ChunkInput73=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_73 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode73 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput73 [] raw21_chunk_checked_73
#print axioms raw21_chunk_evidence_73

def raw21ChunkInput74 : List Char := ['O','D','i','R','Q','L','1','2','3','4','5','-','z','y','j']
theorem raw21_chunk_checked_74 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode74 raw21ChunkInput74=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_74 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode74 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput74 [] raw21_chunk_checked_74
#print axioms raw21_chunk_evidence_74

def raw21ChunkInput75 : List Char := ['O','D','R','i','j','k','z','-','5','4','3','2','1','L','Q']
theorem raw21_chunk_checked_75 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode75 raw21ChunkInput75=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_75 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode75 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput75 [] raw21_chunk_checked_75
#print axioms raw21_chunk_evidence_75

def raw21ChunkInput76 : List Char := ['C','G','1','2','3','4','h','s','t','u','v','w','m','n','o','N','M','L']
theorem raw21_chunk_checked_76 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode76 raw21ChunkInput76=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_76 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode76 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput76 [] raw21_chunk_checked_76
#print axioms raw21_chunk_evidence_76

end FullTurnCertificate
