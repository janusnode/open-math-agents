import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4349 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','u','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','F','E','D','C']
theorem raw20_chunk_checked_4349 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4349 raw20ChunkInput4349=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4349 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4349 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4349 [] raw20_chunk_checked_4349
#print axioms raw20_chunk_evidence_4349

def raw20ChunkInput4358 : List Char := ['D','D','C','E','X','q','D','D','C','E','X','q','S','A','w','6','5','4','3','2','C','t','u','v','S','A','w','6','5','4','3','2','C','t','u','v']
theorem raw20_chunk_checked_4358 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4358 raw20ChunkInput4358=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4358 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4358 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4358 [] raw20_chunk_checked_4358
#print axioms raw20_chunk_evidence_4358

def raw20ChunkInput4368 : List Char := ['O','D','A','B','0','1','2','C','D','E','q','p','l','8','9','O','D','A','B','0','1','2','C','D','E','q','k','l','8','9']
theorem raw20_chunk_checked_4368 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4368 raw20ChunkInput4368=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4368 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4368 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4368 [] raw20_chunk_checked_4368
#print axioms raw20_chunk_evidence_4368

def raw20ChunkInput4375 : List Char := ['O','D','A','B','0','1','2','C','D','E','q','p','l','8','9','O','D','A','B','0','1','2','C','D','E','q','k','l','8','9']
theorem raw20_chunk_checked_4375 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4375 raw20ChunkInput4375=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4375 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4375 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4375 [] raw20_chunk_checked_4375
#print axioms raw20_chunk_evidence_4375

end FullTurnCertificate
