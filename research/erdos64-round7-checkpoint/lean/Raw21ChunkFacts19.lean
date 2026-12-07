import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput85 : List Char := ['C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_85 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode85 raw21ChunkInput85=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_85 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode85 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput85 [] raw21_chunk_checked_85
#print axioms raw21_chunk_evidence_85

def raw21ChunkInput87 : List Char := ['C','W','0','1','2','3','4','h','g','t','u','v','w','x','y','z','-','5','6','7','P','O','N','M','L','Q','R','S','T','G','H','I','J','K']
theorem raw21_chunk_checked_87 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode87 raw21ChunkInput87=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_87 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode87 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput87 [] raw21_chunk_checked_87
#print axioms raw21_chunk_evidence_87

def raw21ChunkInput88 : List Char := ['C','G','1','2','C','D','b','c','d','e','f','g','m','n','o','N','M','L']
theorem raw21_chunk_checked_88 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode88 raw21ChunkInput88=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_88 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode88 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput88 [] raw21_chunk_checked_88
#print axioms raw21_chunk_evidence_88

def raw21ChunkInput89 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','k','j','i','R','Q','L']
theorem raw21_chunk_checked_89 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode89 raw21ChunkInput89=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_89 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode89 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput89 [] raw21_chunk_checked_89
#print axioms raw21_chunk_evidence_89

end FullTurnCertificate
