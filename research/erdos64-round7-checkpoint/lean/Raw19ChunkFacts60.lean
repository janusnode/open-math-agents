import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4813 : List Char := ['C','W','0','1','2','C','D','E','F','G','H','s','t','u','v','w','8','7','6','5','4','e','d','f','g','h','i','j','k','l','p','I','J','K','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','I','J','K']
theorem raw19_chunk_checked_4813 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4813 raw19ChunkInput4813=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4813 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4813 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4813 [] raw19_chunk_checked_4813
#print axioms raw19_chunk_evidence_4813

def raw19ChunkInput4820 : List Char := ['C','G','0','1','2','C','D','E','F','G','t','u','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','I','J','K']
theorem raw19_chunk_checked_4820 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4820 raw19ChunkInput4820=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4820 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4820 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4820 [] raw19_chunk_checked_4820
#print axioms raw19_chunk_evidence_4820

def raw19ChunkInput4827 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','l','k','q','F','G','H','I','J','K']
theorem raw19_chunk_checked_4827 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4827 raw19ChunkInput4827=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4827 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4827 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4827 [] raw19_chunk_checked_4827
#print axioms raw19_chunk_evidence_4827

def raw19ChunkInput4834 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','u','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','H','I','J','K']
theorem raw19_chunk_checked_4834 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4834 raw19ChunkInput4834=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4834 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4834 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4834 [] raw19_chunk_checked_4834
#print axioms raw19_chunk_evidence_4834

end FullTurnCertificate
