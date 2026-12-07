import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput2237 : List Char := ['O','D','G','F','E','D','C','2','3','4','5','6','l','p','q','O','D','G','F','E','D','C','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_2237 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2237 raw19ChunkInput2237=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2237 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2237 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2237 [] raw19_chunk_checked_2237
#print axioms raw19_chunk_evidence_2237

def raw19ChunkInput2246 : List Char := ['O','D','G','F','E','D','C','2','3','4','5','6','l','p','q','O','D','G','F','E','D','C','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_2246 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2246 raw19ChunkInput2246=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2246 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2246 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2246 [] raw19_chunk_checked_2246
#print axioms raw19_chunk_evidence_2246

def raw19ChunkInput2253 : List Char := ['O','D','G','F','E','D','C','2','3','4','5','6','l','p','q','O','D','G','F','E','D','C','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_2253 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2253 raw19ChunkInput2253=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2253 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2253 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2253 [] raw19_chunk_checked_2253
#print axioms raw19_chunk_evidence_2253

def raw19ChunkInput2262 : List Char := ['O','D','v','u','E','D','C','2','3','4','5','6','7','P','w','O','D','v','u','E','D','C','2','3','4','5','6','7','P','w']
theorem raw19_chunk_checked_2262 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2262 raw19ChunkInput2262=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2262 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2262 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2262 [] raw19_chunk_checked_2262
#print axioms raw19_chunk_evidence_2262

end FullTurnCertificate
