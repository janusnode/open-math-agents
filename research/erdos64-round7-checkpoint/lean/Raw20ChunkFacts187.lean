import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4281 : List Char := ['O','D','A','B','0','1','2','C','D','E','F','p','l','8','9','O','D','A','B','0','1','2','C','D','E','F','k','l','8','9']
theorem raw20_chunk_checked_4281 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4281 raw20ChunkInput4281=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4281 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4281 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4281 [] raw20_chunk_checked_4281
#print axioms raw20_chunk_evidence_4281

def raw20ChunkInput4288 : List Char := ['O','D','A','B','0','1','2','C','D','E','F','p','l','8','9','O','D','A','B','0','1','2','C','D','E','F','k','l','8','9']
theorem raw20_chunk_checked_4288 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4288 raw20ChunkInput4288=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4288 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4288 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4288 [] raw20_chunk_checked_4288
#print axioms raw20_chunk_evidence_4288

def raw20ChunkInput4295 : List Char := ['O','D','A','B','0','1','2','C','D','E','F','p','l','8','9','O','D','A','B','0','1','2','C','D','E','F','k','l','8','9']
theorem raw20_chunk_checked_4295 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4295 raw20ChunkInput4295=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4295 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4295 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4295 [] raw20_chunk_checked_4295
#print axioms raw20_chunk_evidence_4295

def raw20ChunkInput4302 : List Char := ['C','G','2','1','0','K','J','I','H','G','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','k','l','8','7','6','5','4','3','S','6','s','t','Q','J','I','H','S','6','s','t','Q','J','I','H']
theorem raw20_chunk_checked_4302 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4302 raw20ChunkInput4302=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4302 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4302 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4302 [] raw20_chunk_checked_4302
#print axioms raw20_chunk_evidence_4302

end FullTurnCertificate
