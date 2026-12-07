import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2211 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','r','E','D','C','C','G','2','1','L','M','N','O','P','7','8','l','k','q','r','E','D','C','C','G','2','1','L','M','N','O','P','7','8','l','p','q','r','E','D','C','C','G','2','1','L','M','N','O','P','7','8','l','k','q','r','E','D','C']
theorem raw20_chunk_checked_2211 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2211 raw20ChunkInput2211=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2211 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2211 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2211 [] raw20_chunk_checked_2211
#print axioms raw20_chunk_evidence_2211

def raw20ChunkInput2223 : List Char := ['O','F','9','A','B','0','1','2','C','D','E','F','r','q','p','l','8','O','F','9','A','B','0','1','2','C','D','E','F','r','q','k','l','8']
theorem raw20_chunk_checked_2223 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2223 raw20ChunkInput2223=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2223 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2223 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2223 [] raw20_chunk_checked_2223
#print axioms raw20_chunk_evidence_2223

def raw20ChunkInput2232 : List Char := ['O','F','9','A','B','0','1','2','C','D','E','F','r','q','p','l','8','O','F','9','A','B','0','1','2','C','D','E','F','r','q','k','l','8']
theorem raw20_chunk_checked_2232 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2232 raw20ChunkInput2232=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2232 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2232 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2232 [] raw20_chunk_checked_2232
#print axioms raw20_chunk_evidence_2232

def raw20ChunkInput2241 : List Char := ['O','D','N','M','L','1','2','C','D','E','u','v','w','P','O','O','D','N','M','L','1','2','C','D','E','u','v','w','P','O']
theorem raw20_chunk_checked_2241 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2241 raw20ChunkInput2241=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2241 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2241 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2241 [] raw20_chunk_checked_2241
#print axioms raw20_chunk_evidence_2241

end FullTurnCertificate
