import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4448 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','l','k','q','H','G','F','E','D','C']
theorem raw20_chunk_checked_4448 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4448 raw20ChunkInput4448=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4448 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4448 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4448 [] raw20_chunk_checked_4448
#print axioms raw20_chunk_evidence_4448

def raw20ChunkInput4455 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','u','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','F','E','D','C']
theorem raw20_chunk_checked_4455 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4455 raw20ChunkInput4455=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4455 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4455 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4455 [] raw20_chunk_checked_4455
#print axioms raw20_chunk_evidence_4455

def raw20ChunkInput4462 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','u','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','F','E','D','C','S','4','E','D','X','r']
theorem raw20_chunk_checked_4462 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4462 raw20ChunkInput4462=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4462 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4462 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4462 [] raw20_chunk_checked_4462
#print axioms raw20_chunk_evidence_4462

def raw20ChunkInput4471 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','G','F','E','D','C','S','4','E','D','X','r']
theorem raw20_chunk_checked_4471 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4471 raw20ChunkInput4471=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4471 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4471 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4471 [] raw20_chunk_checked_4471
#print axioms raw20_chunk_evidence_4471

end FullTurnCertificate
