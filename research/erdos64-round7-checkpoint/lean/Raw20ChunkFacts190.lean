import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4382 : List Char := ['C','G','2','1','0','K','J','I','H','G','t','u','v','w','6','5','4','3','C','G','2','1','0','K','J','I','H','G','t','u','v','w','6','5','4','3']
theorem raw20_chunk_checked_4382 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4382 raw20ChunkInput4382=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4382 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4382 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4382 [] raw20_chunk_checked_4382
#print axioms raw20_chunk_evidence_4382

def raw20ChunkInput4389 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','F','E','D','C','C','G','2','1','L','M','N','O','P','7','8','l','k','q','F','E','D','C']
theorem raw20_chunk_checked_4389 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4389 raw20ChunkInput4389=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4389 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4389 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4389 [] raw20_chunk_checked_4389
#print axioms raw20_chunk_evidence_4389

def raw20ChunkInput4396 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','u','t','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','t','E','D','C']
theorem raw20_chunk_checked_4396 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4396 raw20ChunkInput4396=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4396 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4396 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4396 [] raw20_chunk_checked_4396
#print axioms raw20_chunk_evidence_4396

def raw20ChunkInput4403 : List Char := ['O','F','9','A','B','0','1','2','C','D','E','F','G','q','p','l','8','O','F','9','A','B','0','1','2','C','D','E','F','G','q','k','l','8']
theorem raw20_chunk_checked_4403 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4403 raw20ChunkInput4403=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4403 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4403 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4403 [] raw20_chunk_checked_4403
#print axioms raw20_chunk_evidence_4403

end FullTurnCertificate
