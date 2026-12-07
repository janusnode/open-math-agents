import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4314 : List Char := ['C','G','2','1','0','K','J','I','H','G','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','k','l','8','7','6','5','4','3','S','4','t','Q','J','I','S','4','J','Q','t','I']
theorem raw20_chunk_checked_4314 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4314 raw20ChunkInput4314=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4314 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4314 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4314 [] raw20_chunk_checked_4314
#print axioms raw20_chunk_evidence_4314

def raw20ChunkInput4326 : List Char := ['C','G','2','1','0','K','J','I','H','G','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','k','l','8','7','6','5','4','3']
theorem raw20_chunk_checked_4326 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4326 raw20ChunkInput4326=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4326 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4326 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4326 [] raw20_chunk_checked_4326
#print axioms raw20_chunk_evidence_4326

def raw20ChunkInput4333 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','u','t','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','t','E','D','C']
theorem raw20_chunk_checked_4333 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4333 raw20ChunkInput4333=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4333 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4333 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4333 [] raw20_chunk_checked_4333
#print axioms raw20_chunk_evidence_4333

def raw20ChunkInput4340 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','u','t','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','t','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','t','E','D','C']
theorem raw20_chunk_checked_4340 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4340 raw20ChunkInput4340=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4340 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4340 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4340 [] raw20_chunk_checked_4340
#print axioms raw20_chunk_evidence_4340

end FullTurnCertificate
