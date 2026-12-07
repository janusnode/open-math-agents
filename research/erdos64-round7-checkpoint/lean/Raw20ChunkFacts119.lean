import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2752 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','O','D','s','r','a','Z','Y','X','D','E','F','G','H','I','t','O','D','s','b','a','Z','Y','X','D','E','F','G','H','I','t','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','O','D','s','b','a','Z','Y','X','D','E','F','G','H','I','t','O','D','s','b','a','Z','Y','X','D','E','F','G','H','I','t','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','S','4','t','Q','J','I','S','4','t','Q','J','I','S','4','J','Q','t','I','S','4','J','Q','t','I','S','4','J','Q','t','I','S','4','J','Q','t','I']
theorem raw20_chunk_checked_2752 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2752 raw20ChunkInput2752=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2752 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2752 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2752 [] raw20_chunk_checked_2752
#print axioms raw20_chunk_evidence_2752

def raw20ChunkInput2810 : List Char := ['C','G','A','9','8','7','P','G','H','I','J','Q','R','S','T','U','V','W','C','G','A','9','8','7','P','G','H','I','J','Q','R','S','T','U','V','W','C','G','2','1','0','K','J','I','t','s','r','Z','a','b','c','d','e','3','C','G','2','1','0','K','J','I','t','s','r','b','a','Z','Y','X','D','C','C','G','2','1','0','K','J','I','t','s','c','b','a','Z','Y','X','D','C','S','A','E','F','G','P','7','8','l','Y','X','D','S','A','E','F','G','P','7','8','l','Y','X','D','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','O','D','l','p','a','Z','Y','X','D','E','F','G','P','7','8','O','D','s','b','a','Z','Y','X','D','E','F','G','H','I','t','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','C','G','2','1','L','M','N','O','P','7','8','l','p','q','c','d','e','3','C','G','2','1','L','M','N','O','P','7','8','l','k','q','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C','S','4','t','Q','J','I','S','4','t','Q','J','I','S','4','J','Q','t','I','S','4','J','Q','t','I','S','4','Q','J','I','t']
theorem raw20_chunk_checked_2810 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2810 raw20ChunkInput2810=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2810 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2810 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2810 [] raw20_chunk_checked_2810
#print axioms raw20_chunk_evidence_2810

def raw20ChunkInput2862 : List Char := ['C','G','A','9','8','7','P','G','H','I','J','Q','R','S','T','U','V','W','C','G','A','9','8','7','P','G','H','I','J','Q','R','S','T','U','V','W','C','G','1','0','B','A','W','V','f','g','u','F','G','P','O','N','M','L','S','A','t','u','F','E','D','X','Y','Z','r','s','S','8','u','F','E','D','X','Y','s','t','C','G','2','1','L','M','N','O','P','7','8','l','a','Z','Y','X','D','C','C','G','2','1','0','K','J','I','H','G','F','u','t','s','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','S','8','u','F','E','D','X','Y','s','t','S','8','u','F','E','D','X','Y','s','t','S','6','F','E','D','X','t','u','S','6','F','E','D','X','t','u','S','6','F','E','D','X','t','u','S','6','F','E','D','X','t','u']
theorem raw20_chunk_checked_2862 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2862 raw20ChunkInput2862=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2862 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2862 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2862 [] raw20_chunk_checked_2862
#print axioms raw20_chunk_evidence_2862

def raw20ChunkInput2892 : List Char := ['C','G','0','B','A','9','8','l','p','q','r','s','t','u','H','I','J','K','C','G','0','B','A','9','8','l','k','q','r','s','t','u','H','I','J','K','C','G','2','1','0','B','A','W','V','f','g','u','H','G','F','E','D','C','C','G','2','1','0','K','J','I','H','u','t','s','r','Z','Y','X','D','C','C','G','2','1','0','K','J','I','H','u','t','s','r','b','c','d','e','3','C','G','2','1','L','M','N','O','P','7','8','l','a','Z','Y','X','D','C','S','A','E','F','G','P','7','8','l','Y','X','D','S','A','E','F','G','P','7','8','l','Y','X','D','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','G','H','u','t','d','e','3','C','G','2','1','0','B','A','9','8','7','P','G','H','u','t','d','e','3','O','D','l','p','a','Z','Y','X','D','E','F','G','P','7','8','O','D','s','b','a','Z','Y','X','D','E','F','G','H','u','t','O','D','l','p','a','Z','Y','X','D','E','F','G','P','7','8','O','D','c','b','a','Z','Y','X','D','E','F','G','H','u','t','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','C','G','2','1','0','K','J','I','H','u','t','b','a','Z','Y','X','D','C','C','G','2','1','0','K','J','I','H','u','t','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','G','H','u','t','d','e','3','C','G','2','1','0','B','A','9','8','7','P','G','H','u','t','d','e','3','O','D','c','b','a','Z','Y','X','D','E','F','G','H','u','t','O','D','c','b','a','Z','Y','X','D','E','F','G','H','u','t','C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','G','H','u','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','G','H','u','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','G','H','u','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','G','H','u','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','G','H','u','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','G','H','u','c','d','e','3','S','6','u','t','Q','J','I','H','S','6','u','t','Q','J','I','H','S','6','I','J','Q','t','u','H','S','6','I','J','Q','t','u','H','S','6','t','Q','J','I','H','u']
theorem raw20_chunk_checked_2892 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2892 raw20ChunkInput2892=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2892 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2892 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2892 [] raw20_chunk_checked_2892
#print axioms raw20_chunk_evidence_2892

end FullTurnCertificate
