import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1846 : List Char := ['C','G','2','1','0','K','J','I','H','G','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','k','l','8','7','6','5','4','3','C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','S','6','s','t','Q','J','I','H','S','6','s','t','Q','J','I','H']
theorem raw20_chunk_checked_1846 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1846 raw20ChunkInput1846=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1846 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1846 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1846 [] raw20_chunk_checked_1846
#print axioms raw20_chunk_evidence_1846

def raw20ChunkInput1876 : List Char := ['C','G','2','1','0','K','J','I','H','G','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','k','l','8','7','6','5','4','3','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','S','4','t','Q','J','I','S','4','J','Q','t','I']
theorem raw20_chunk_checked_1876 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1876 raw20ChunkInput1876=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1876 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1876 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1876 [] raw20_chunk_checked_1876
#print axioms raw20_chunk_evidence_1876

def raw20ChunkInput1900 : List Char := ['C','G','2','1','0','K','J','I','H','G','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','k','l','8','7','6','5','4','3','S','6','F','E','D','X','t','s','S','6','F','E','D','X','t','s','S','6','E','D','X','t','s','F','S','6','E','D','X','t','s','F','S','8','s','t','u','Y','X','D','E','F','S','8','s','t','u','Y','X','D','E','F']
theorem raw20_chunk_checked_1900 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1900 raw20ChunkInput1900=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1900 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1900 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1900 [] raw20_chunk_checked_1900
#print axioms raw20_chunk_evidence_1900

def raw20ChunkInput1918 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','t','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','t','E','D','C','S','4','E','D','X','t','S','4','E','D','X','t','S','4','D','X','t','E','S','4','D','X','t','E','S','6','t','u','Y','X','D','E','S','6','D','X','Y','u','t','E']
theorem raw20_chunk_checked_1918 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1918 raw20ChunkInput1918=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1918 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1918 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1918 [] raw20_chunk_checked_1918
#print axioms raw20_chunk_evidence_1918

end FullTurnCertificate
