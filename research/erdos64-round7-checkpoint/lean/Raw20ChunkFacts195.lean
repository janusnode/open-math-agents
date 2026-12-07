import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4545 : List Char := ['C','G','2','1','0','K','J','I','r','q','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','I','r','q','k','l','8','7','6','5','4','3','C','G','2','1','0','K','J','I','r','b','a','l','8','7','6','5','4','3']
theorem raw20_chunk_checked_4545 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4545 raw20ChunkInput4545=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4545 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4545 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4545 [] raw20_chunk_checked_4545
#print axioms raw20_chunk_evidence_4545

def raw20ChunkInput4554 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','G','F','E','D','C']
theorem raw20_chunk_checked_4554 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4554 raw20ChunkInput4554=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4554 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4554 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4554 [] raw20_chunk_checked_4554
#print axioms raw20_chunk_evidence_4554

def raw20ChunkInput4563 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','G','F','E','D','C','S','6','F','E','D','X','r','s']
theorem raw20_chunk_checked_4563 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4563 raw20ChunkInput4563=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4563 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4563 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4563 [] raw20_chunk_checked_4563
#print axioms raw20_chunk_evidence_4563

def raw20ChunkInput4572 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','H','G','F','E','D','C','S','6','F','E','D','X','r','s']
theorem raw20_chunk_checked_4572 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4572 raw20ChunkInput4572=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4572 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4572 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4572 [] raw20_chunk_checked_4572
#print axioms raw20_chunk_evidence_4572

end FullTurnCertificate
