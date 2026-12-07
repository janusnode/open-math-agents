import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput1171 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','p','q','R','Q','J','K','C','G','0','1','L','M','N','O','P','7','6','l','k','q','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','t','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','t','S','R','Q','J','K','C','G','0','1','L','M','N','O','P','7','6','l','p','q','R','Q','J','K','C','G','0','1','L','M','N','O','P','7','6','l','k','q','R','Q','J','K']
theorem raw19_chunk_checked_1171 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1171 raw19ChunkInput1171=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1171 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1171 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1171 [] raw19_chunk_checked_1171
#print axioms raw19_chunk_evidence_1171

def raw19ChunkInput1197 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','p','q','R','Q','J','K','C','G','0','1','L','M','N','O','P','7','6','l','k','q','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','T','S','R','Q','J','K','C','G','0','1','L','M','N','O','P','7','6','l','p','q','R','Q','J','K','C','G','0','1','L','M','N','O','P','7','6','l','k','q','R','Q','J','K']
theorem raw19_chunk_checked_1197 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1197 raw19ChunkInput1197=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1197 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1197 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1197 [] raw19_chunk_checked_1197
#print axioms raw19_chunk_evidence_1197

def raw19ChunkInput1208 : List Char := ['O','F','N','O','P','w','v','u','t','R','Q','J','K','0','1','L','M','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','q','O','D','C','D','Y','Z','a','t','R','Q','J','K','0','1','2','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_1208 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1208 raw19ChunkInput1208=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1208 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1208 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1208 [] raw19_chunk_checked_1208
#print axioms raw19_chunk_evidence_1208

def raw19ChunkInput1225 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','p','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','p','q','O','D','Q','J','K','0','1','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_1225 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1225 raw19ChunkInput1225=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1225 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1225 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1225 [] raw19_chunk_checked_1225
#print axioms raw19_chunk_evidence_1225

end FullTurnCertificate
