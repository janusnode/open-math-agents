import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2478 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','G','F','E','D','C']
theorem raw20_chunk_checked_2478 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2478 raw20ChunkInput2478=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2478 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2478 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2478 [] raw20_chunk_checked_2478
#print axioms raw20_chunk_evidence_2478

def raw20ChunkInput2494 : List Char := ['C','G','2','1','0','K','J','I','H','G','F','w','P','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','F','w','P','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','F','w','P','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','F','w','P','7','6','5','4','3','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_2494 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2494 raw20ChunkInput2494=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2494 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2494 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2494 [] raw20_chunk_checked_2494
#print axioms raw20_chunk_evidence_2494

def raw20ChunkInput2510 : List Char := ['O','D','L','1','0','K','J','I','H','v','w','P','O','N','M','O','F','O','N','M','L','1','2','C','D','E','F','G','H','v','w','P','O','D','r','b','a','Z','Y','X','D','E','F','G','H','I','s','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_2510 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2510 raw20ChunkInput2510=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2510 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2510 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2510 [] raw20_chunk_checked_2510
#print axioms raw20_chunk_evidence_2510

def raw20ChunkInput2528 : List Char := ['O','D','N','M','L','1','2','C','D','E','F','G','w','P','O','O','D','N','M','L','1','2','C','D','E','F','G','w','P','O','O','D','r','b','a','Z','Y','X','D','E','F','G','H','I','s','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','N','M','L','1','2','C','D','E','F','G','w','P','O','O','D','N','M','L','1','2','C','D','E','F','G','w','P','O']
theorem raw20_chunk_checked_2528 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2528 raw20ChunkInput2528=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2528 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2528 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2528 [] raw20_chunk_checked_2528
#print axioms raw20_chunk_evidence_2528

end FullTurnCertificate
