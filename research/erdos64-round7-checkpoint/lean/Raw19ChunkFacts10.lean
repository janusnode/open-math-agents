import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput1115 : List Char := ['O','F','u','Q','J','K','0','1','2','3','4','5','6','7','P','w','v','O','F','u','Q','J','K','0','1','2','3','4','5','6','7','P','w','v']
theorem raw19_chunk_checked_1115 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1115 raw19ChunkInput1115=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1115 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1115 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1115 [] raw19_chunk_checked_1115
#print axioms raw19_chunk_evidence_1115

def raw19ChunkInput1120 : List Char := ['O','F','R','Q','J','K','0','1','2','3','4','5','6','l','p','q','S','O','F','R','Q','J','K','0','1','2','3','4','5','6','l','k','q','S','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','T','U','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','T','U','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','T','U','O','F','V','W','X','B','0','1','2','3','4','e','d','c','b','T','U','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','V','W','X','B','0','1','2','C','D','Y','Z','T','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','T','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','T','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','T','U','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','F','R','Q','J','K','0','1','2','3','4','5','6','l','p','q','S','O','F','R','Q','J','K','0','1','2','3','4','5','6','l','k','q','S','O','D','V','W','X','B','0','1','2','C','D','Y','t','T','U','O','D','V','W','X','B','0','1','2','C','D','Y','t','T','U']
theorem raw19_chunk_checked_1120 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1120 raw19ChunkInput1120=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1120 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1120 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1120 [] raw19_chunk_checked_1120
#print axioms raw19_chunk_evidence_1120

def raw19ChunkInput1149 : List Char := ['O','F','R','Q','J','K','0','1','2','3','4','5','6','l','p','q','S','O','D','8','7','P','w','v','u','U','V','W','X','B','A','9','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U']
theorem raw19_chunk_checked_1149 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1149 raw19ChunkInput1149=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1149 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1149 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1149 [] raw19_chunk_checked_1149
#print axioms raw19_chunk_evidence_1149

def raw19ChunkInput1157 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','t','Q','J','K']
theorem raw19_chunk_checked_1157 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1157 raw19ChunkInput1157=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1157 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1157 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1157 [] raw19_chunk_checked_1157
#print axioms raw19_chunk_evidence_1157

end FullTurnCertificate
