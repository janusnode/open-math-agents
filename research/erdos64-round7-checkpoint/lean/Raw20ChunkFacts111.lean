import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2250 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','G','F','E','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','G','F','E','D','C']
theorem raw20_chunk_checked_2250 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2250 raw20ChunkInput2250=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2250 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2250 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2250 [] raw20_chunk_checked_2250
#print axioms raw20_chunk_evidence_2250

def raw20ChunkInput2259 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','G','F','E','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','G','F','E','D','C']
theorem raw20_chunk_checked_2259 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2259 raw20ChunkInput2259=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2259 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2259 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2259 [] raw20_chunk_checked_2259
#print axioms raw20_chunk_evidence_2259

def raw20ChunkInput2268 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','F','E','D','C']
theorem raw20_chunk_checked_2268 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2268 raw20ChunkInput2268=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2268 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2268 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2268 [] raw20_chunk_checked_2268
#print axioms raw20_chunk_evidence_2268

def raw20ChunkInput2277 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','G','F','E','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','G','F','E','D','C']
theorem raw20_chunk_checked_2277 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2277 raw20ChunkInput2277=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2277 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2277 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2277 [] raw20_chunk_checked_2277
#print axioms raw20_chunk_evidence_2277

end FullTurnCertificate
