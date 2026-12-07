import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2126 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','l','k','q','H','G','F','E','D','C']
theorem raw20_chunk_checked_2126 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2126 raw20ChunkInput2126=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2126 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2126 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2126 [] raw20_chunk_checked_2126
#print axioms raw20_chunk_evidence_2126

def raw20ChunkInput2135 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','F','E','D','C']
theorem raw20_chunk_checked_2135 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2135 raw20ChunkInput2135=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2135 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2135 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2135 [] raw20_chunk_checked_2135
#print axioms raw20_chunk_evidence_2135

def raw20ChunkInput2144 : List Char := ['D','D','C','E','X','u','D','D','C','E','X','u','C','G','7','6','5','4','3','e','d','c','b','a','Z','Y','X','v','w','P','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','q','r','C']
theorem raw20_chunk_checked_2144 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2144 raw20ChunkInput2144=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2144 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2144 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2144 [] raw20_chunk_checked_2144
#print axioms raw20_chunk_evidence_2144

def raw20ChunkInput2156 : List Char := ['C','G','1','0','K','J','I','H','G','F','E','v','w','P','O','N','M','L','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','q','r','C']
theorem raw20_chunk_checked_2156 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2156 raw20ChunkInput2156=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2156 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2156 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2156 [] raw20_chunk_checked_2156
#print axioms raw20_chunk_evidence_2156

end FullTurnCertificate
