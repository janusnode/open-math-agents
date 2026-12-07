import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4940 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','u','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','H','I','J','K']
theorem raw19_chunk_checked_4940 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4940 raw19ChunkInput4940=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4940 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4940 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4940 [] raw19_chunk_checked_4940
#print axioms raw19_chunk_evidence_4940

def raw19ChunkInput4951 : List Char := ['C','G','0','1','2','C','D','E','r','q','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','E','r','q','k','l','6','7','8','9','A','B','C','G','0','1','2','C','D','E','r','U','T','l','6','7','8','9','A','B']
theorem raw19_chunk_checked_4951 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4951 raw19ChunkInput4951=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4951 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4951 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4951 [] raw19_chunk_checked_4951
#print axioms raw19_chunk_evidence_4951

def raw19ChunkInput4962 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','G','H','I','J','K']
theorem raw19_chunk_checked_4962 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4962 raw19ChunkInput4962=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4962 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4962 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4962 [] raw19_chunk_checked_4962
#print axioms raw19_chunk_evidence_4962

def raw19ChunkInput4973 : List Char := ['C','G','0','1','2','C','D','E','r','q','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','E','r','q','k','l','6','7','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','C','D','E','r','U','T','l','6','7','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B']
theorem raw19_chunk_checked_4973 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4973 raw19ChunkInput4973=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4973 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4973 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4973 [] raw19_chunk_checked_4973
#print axioms raw19_chunk_evidence_4973

end FullTurnCertificate
