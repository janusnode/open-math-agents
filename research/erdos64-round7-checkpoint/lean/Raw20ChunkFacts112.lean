import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2286 : List Char := ['O','H','8','9','A','B','0','1','2','C','D','E','F','G','H','r','q','p','l','O','H','8','9','A','B','0','1','2','C','D','E','F','G','H','r','q','k','l']
theorem raw20_chunk_checked_2286 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2286 raw20ChunkInput2286=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2286 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2286 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2286 [] raw20_chunk_checked_2286
#print axioms raw20_chunk_evidence_2286

def raw20ChunkInput2295 : List Char := ['O','F','O','N','M','L','1','2','C','D','E','F','G','u','v','w','P','O','F','O','N','M','L','1','2','C','D','E','F','G','u','v','w','P']
theorem raw20_chunk_checked_2295 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2295 raw20ChunkInput2295=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2295 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2295 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2295 [] raw20_chunk_checked_2295
#print axioms raw20_chunk_evidence_2295

def raw20ChunkInput2304 : List Char := ['O','D','N','M','L','1','2','C','D','E','F','v','w','P','O','O','D','N','M','L','1','2','C','D','E','F','v','w','P','O']
theorem raw20_chunk_checked_2304 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2304 raw20ChunkInput2304=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2304 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2304 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2304 [] raw20_chunk_checked_2304
#print axioms raw20_chunk_evidence_2304

def raw20ChunkInput2313 : List Char := ['C','G','2','1','0','K','J','I','r','q','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','I','r','q','k','l','8','7','6','5','4','3','C','G','2','1','0','K','J','I','r','b','a','l','8','7','6','5','4','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','K','J','I','r','q','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','I','r','q','k','l','8','7','6','5','4','3','C','G','2','1','0','K','J','I','r','b','a','l','8','7','6','5','4','3']
theorem raw20_chunk_checked_2313 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2313 raw20ChunkInput2313=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2313 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2313 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2313 [] raw20_chunk_checked_2313
#print axioms raw20_chunk_evidence_2313

end FullTurnCertificate
