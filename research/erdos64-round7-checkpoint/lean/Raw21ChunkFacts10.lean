import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput49 : List Char := ['C','G','1','2','3','4','h','s','t','u','m','l','k','j','i','R','Q','L']
theorem raw21_chunk_checked_49 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode49 raw21ChunkInput49=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_49 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode49 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput49 [] raw21_chunk_checked_49
#print axioms raw21_chunk_evidence_49

def raw21ChunkInput50 : List Char := ['O','F','7','P','O','N','o','n','m','l','u','t','s','h','4','5','6']
theorem raw21_chunk_checked_50 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode50 raw21ChunkInput50=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_50 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode50 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput50 [] raw21_chunk_checked_50
#print axioms raw21_chunk_evidence_50

def raw21ChunkInput51 : List Char := ['O','F','7','P','O','N','o','n','m','l','u','t','s','h','4','5','6']
theorem raw21_chunk_checked_51 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode51 raw21ChunkInput51=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_51 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode51 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput51 [] raw21_chunk_checked_51
#print axioms raw21_chunk_evidence_51

def raw21ChunkInput52 : List Char := ['O','D','7','P','O','N','o','n','m','x','y','z','-','5','6']
theorem raw21_chunk_checked_52 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode52 raw21ChunkInput52=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_52 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode52 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput52 [] raw21_chunk_checked_52
#print axioms raw21_chunk_evidence_52

end FullTurnCertificate
