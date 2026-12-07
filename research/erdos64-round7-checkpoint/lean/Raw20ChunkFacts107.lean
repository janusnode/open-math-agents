import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2066 : List Char := ['O','F','9','A','B','0','1','2','C','D','E','F','G','q','p','l','8','O','F','9','A','B','0','1','2','C','D','E','F','G','q','k','l','8']
theorem raw20_chunk_checked_2066 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2066 raw20ChunkInput2066=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2066 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2066 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2066 [] raw20_chunk_checked_2066
#print axioms raw20_chunk_evidence_2066

def raw20ChunkInput2075 : List Char := ['O','D','N','M','L','1','2','C','D','E','u','v','w','P','O','O','D','N','M','L','1','2','C','D','E','u','v','w','P','O']
theorem raw20_chunk_checked_2075 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2075 raw20ChunkInput2075=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2075 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2075 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2075 [] raw20_chunk_checked_2075
#print axioms raw20_chunk_evidence_2075

def raw20ChunkInput2084 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','l','k','q','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','S','4','t','Q','J','I','S','4','t','Q','J','I']
theorem raw20_chunk_checked_2084 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2084 raw20ChunkInput2084=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2084 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2084 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2084 [] raw20_chunk_checked_2084
#print axioms raw20_chunk_evidence_2084

def raw20ChunkInput2108 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','l','k','q','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','q','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','l','k','q','H','G','F','E','D','C']
theorem raw20_chunk_checked_2108 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2108 raw20ChunkInput2108=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2108 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2108 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2108 [] raw20_chunk_checked_2108
#print axioms raw20_chunk_evidence_2108

end FullTurnCertificate
