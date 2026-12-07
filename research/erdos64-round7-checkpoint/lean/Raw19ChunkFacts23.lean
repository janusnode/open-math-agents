import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput1826 : List Char := ['C','G','0','1','2','C','D','E','F','G','H','l','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','l','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','l','6','7','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','t','s','r','I','J','K','S','4','J','Q','r','I','S','4','J','Q','r','I','S','4','J','Q','r','I','S','6','s','R','Q','J','I','r','S','6','s','R','Q','J','I','r','S','8','t','S','R','Q','J','I','r','s']
theorem raw19_chunk_checked_1826 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode1826 raw19ChunkInput1826=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1826 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode1826 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1826 [] raw19_chunk_checked_1826
#print axioms raw19_chunk_evidence_1826

def raw19ChunkInput1867 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','R','Q','J','K']
theorem raw19_chunk_checked_1867 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode1867 raw19ChunkInput1867=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1867 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode1867 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1867 [] raw19_chunk_checked_1867
#print axioms raw19_chunk_evidence_1867

def raw19ChunkInput1888 : List Char := ['C','G','0','1','2','C','D','E','F','G','H','l','6','7','8','9','A','B','S','8','F','E','D','Y','t','s','r','G','C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','S','A','R','S','P','7','6','l','H','I','J','Q','S','A','R','S','P','7','6','l','H','I','J','Q']
theorem raw19_chunk_checked_1888 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode1888 raw19ChunkInput1888=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1888 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode1888 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1888 [] raw19_chunk_checked_1888
#print axioms raw19_chunk_evidence_1888

def raw19ChunkInput1921 : List Char := ['C','G','0','1','2','C','D','E','F','G','H','l','6','7','8','9','A','B','S','6','F','E','D','Y','t','s','C','G','0','1','2','3','4','5','6','7','P','w','v','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','T','S','R','Q','J','K','S','A','R','S','P','7','6','l','H','I','J','Q','S','A','R','S','P','7','6','l','H','I','J','Q']
theorem raw19_chunk_checked_1921 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode1921 raw19ChunkInput1921=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1921 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode1921 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1921 [] raw19_chunk_checked_1921
#print axioms raw19_chunk_evidence_1921

end FullTurnCertificate
