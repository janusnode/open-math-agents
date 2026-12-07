import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput94 : List Char := ['O','D','n','m','l','g','h','4','5','6','7','P','O','N','o']
theorem raw21_chunk_checked_94 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode94 raw21ChunkInput94=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_94 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode94 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput94 [] raw21_chunk_checked_94
#print axioms raw21_chunk_evidence_94

def raw21ChunkInput95 : List Char := ['O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j']
theorem raw21_chunk_checked_95 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode95 raw21ChunkInput95=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_95 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode95 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput95 [] raw21_chunk_checked_95
#print axioms raw21_chunk_evidence_95

def raw21ChunkInput96 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','v','j','i','R','Q','L']
theorem raw21_chunk_checked_96 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode96 raw21ChunkInput96=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_96 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode96 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput96 [] raw21_chunk_checked_96
#print axioms raw21_chunk_evidence_96

def raw21ChunkInput97 : List Char := ['C','G','1','2','C','D','b','c','d','e','f','g','k','j','i','R','Q','L']
theorem raw21_chunk_checked_97 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode97 raw21ChunkInput97=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_97 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode97 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput97 [] raw21_chunk_checked_97
#print axioms raw21_chunk_evidence_97

end FullTurnCertificate
