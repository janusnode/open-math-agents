import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2165 : List Char := ['O','D','9','8','l','p','q','X','D','C','2','1','0','B','A','O','D','9','8','l','k','q','X','D','C','2','1','0','B','A','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_2165 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2165 raw20ChunkInput2165=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2165 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2165 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2165 [] raw20_chunk_checked_2165
#print axioms raw20_chunk_evidence_2165

def raw20ChunkInput2177 : List Char := ['O','D','9','8','l','p','q','X','D','C','2','1','0','B','A','O','D','9','8','l','k','q','X','D','C','2','1','0','B','A','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_2177 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2177 raw20ChunkInput2177=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2177 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2177 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2177 [] raw20_chunk_checked_2177
#print axioms raw20_chunk_evidence_2177

def raw20ChunkInput2189 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','F','E','D','C','S','4','E','D','X','r']
theorem raw20_chunk_checked_2189 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2189 raw20ChunkInput2189=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2189 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2189 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2189 [] raw20_chunk_checked_2189
#print axioms raw20_chunk_evidence_2189

def raw20ChunkInput2200 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','G','F','E','D','C','S','4','E','D','X','r']
theorem raw20_chunk_checked_2200 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2200 raw20ChunkInput2200=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2200 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2200 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2200 [] raw20_chunk_checked_2200
#print axioms raw20_chunk_evidence_2200

end FullTurnCertificate
