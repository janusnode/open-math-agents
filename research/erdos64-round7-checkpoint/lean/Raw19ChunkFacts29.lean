import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput2269 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','t','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','t','I','J','K','S','4','t','Q','J','I','S','4','t','Q','J','I','S','4','t','Q','J','I','S','4','t','Q','J','I','S','6','u','R','Q','J','I','t','S','6','J','Q','R','u','t','I']
theorem raw19_chunk_checked_2269 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2269 raw19ChunkInput2269=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2269 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2269 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2269 [] raw19_chunk_checked_2269
#print axioms raw19_chunk_evidence_2269

def raw19ChunkInput2293 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','p','q','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','l','k','q','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','l','p','q','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','l','k','q','H','I','J','K']
theorem raw19_chunk_checked_2293 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2293 raw19ChunkInput2293=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2293 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2293 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2293 [] raw19_chunk_checked_2293
#print axioms raw19_chunk_evidence_2293

def raw19ChunkInput2305 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','p','q','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','l','k','q','H','I','J','K']
theorem raw19_chunk_checked_2305 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2305 raw19ChunkInput2305=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2305 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2305 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2305 [] raw19_chunk_checked_2305
#print axioms raw19_chunk_evidence_2305

def raw19ChunkInput2314 : List Char := ['C','G','0','1','2','C','D','E','F','u','v','w','P','7','8','9','A','B','C','G','0','1','2','C','D','E','F','u','v','w','P','7','8','9','A','B']
theorem raw19_chunk_checked_2314 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2314 raw19ChunkInput2314=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2314 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2314 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2314 [] raw19_chunk_checked_2314
#print axioms raw19_chunk_evidence_2314

end FullTurnCertificate
