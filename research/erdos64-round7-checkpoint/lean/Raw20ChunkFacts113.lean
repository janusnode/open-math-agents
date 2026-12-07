import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2335 : List Char := ['C','G','2','1','0','K','J','I','H','u','v','w','P','7','6','5','4','3','C','G','2','1','0','K','J','I','H','u','v','w','P','7','6','5','4','3','C','G','2','1','0','K','J','I','H','u','v','w','P','7','6','5','4','3']
theorem raw20_chunk_checked_2335 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2335 raw20ChunkInput2335=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2335 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2335 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2335 [] raw20_chunk_checked_2335
#print axioms raw20_chunk_evidence_2335

def raw20ChunkInput2346 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','G','F','E','D','C']
theorem raw20_chunk_checked_2346 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2346 raw20ChunkInput2346=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2346 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2346 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2346 [] raw20_chunk_checked_2346
#print axioms raw20_chunk_evidence_2346

def raw20ChunkInput2357 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','r','X','D','C','C','G','2','1','L','M','N','O','P','7','8','l','k','q','r','X','D','C','C','G','2','1','L','M','N','O','P','7','8','l','p','q','Y','X','D','C','C','G','2','1','L','M','N','O','P','7','8','l','k','q','Y','X','D','C']
theorem raw20_chunk_checked_2357 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2357 raw20ChunkInput2357=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2357 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2357 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2357 [] raw20_chunk_checked_2357
#print axioms raw20_chunk_evidence_2357

def raw20ChunkInput2369 : List Char := ['C','G','2','1','0','K','J','I','H','G','F','w','P','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','F','w','P','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','F','w','P','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','F','w','P','7','6','5','4','3']
theorem raw20_chunk_checked_2369 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2369 raw20ChunkInput2369=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2369 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2369 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2369 [] raw20_chunk_checked_2369
#print axioms raw20_chunk_evidence_2369

end FullTurnCertificate
