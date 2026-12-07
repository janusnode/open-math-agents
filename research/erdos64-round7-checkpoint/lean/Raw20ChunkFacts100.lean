import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1630 : List Char := ['C','G','2','1','0','K','J','I','H','G','F','l','8','7','6','5','4','3','C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','S','A','X','Y','Z','P','7','8','l','F','E','D','S','A','X','Y','Z','P','7','8','l','F','E','D','S','8','r','s','t','Q','J','I','H','G']
theorem raw20_chunk_checked_1630 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1630 raw20ChunkInput1630=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1630 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1630 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1630 [] raw20_chunk_checked_1630
#print axioms raw20_chunk_evidence_1630

def raw20ChunkInput1653 : List Char := ['C','G','2','1','0','K','J','I','H','G','F','l','8','7','6','5','4','3','C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','S','A','X','Y','Z','P','7','8','l','F','E','D','S','A','X','Y','Z','P','7','8','l','F','E','D','S','6','s','t','Q','J','I','H']
theorem raw20_chunk_checked_1653 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1653 raw20ChunkInput1653=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1653 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1653 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1653 [] raw20_chunk_checked_1653
#print axioms raw20_chunk_evidence_1653

def raw20ChunkInput1676 : List Char := ['C','G','2','1','0','K','J','I','H','G','F','l','8','7','6','5','4','3','S','4','E','D','X','r','S','4','E','D','X','r','S','6','r','E','D','X','Y','s','S','6','r','E','D','X','Y','s','S','8','s','r','E','D','X','Y','Z','t','C','G','2','1','0','K','J','I','H','G','F','l','8','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','F','l','8','7','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','t','s','r','E','D','C','S','4','E','D','X','r']
theorem raw20_chunk_checked_1676 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1676 raw20ChunkInput1676=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1676 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1676 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1676 [] raw20_chunk_checked_1676
#print axioms raw20_chunk_evidence_1676

def raw20ChunkInput1711 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','t','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','R','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','R','S','t','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','R','S','Y','X','D','C']
theorem raw20_chunk_checked_1711 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1711 raw20ChunkInput1711=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1711 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1711 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1711 [] raw20_chunk_checked_1711
#print axioms raw20_chunk_evidence_1711

end FullTurnCertificate
