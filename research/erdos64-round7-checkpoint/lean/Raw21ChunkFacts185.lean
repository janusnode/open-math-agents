import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput6083 : List Char := ['C','G','0','1','2','C','D','E','F','G','T','z','6','7','8','9','A','B','S','8','j','i','R','S','w','v','u','k','S','6','v','w','S','R','i','j','S','6','i','R','S','w','v','j','S','4','w','S','R','i','S','4','R','S','w','i','C','G','0','1','2','C','D','E','F','G','T','z','6','7','8','9','A','B','S','6','v','w','S','R','i','j','S','4','R','S','w','i','S','4','w','S','R','i','C','G','0','1','2','C','D','E','F','G','T','z','6','7','8','9','A','B','S','4','R','S','w','i','C','G','0','1','2','C','D','E','F','G','T','z','6','7','8','9','A','B','S','4','R','S','w','i','C','G','0','1','2','3','4','5','6','z','T','S','w','v','Z','a','A','B','C','G','0','1','2','C','D','E','F','G','T','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','T','z','6','7','8','9','A','B','C','G','0','1','2','3','4','5','6','z','T','S','w','v','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','T','S','w','v','Z','a','A','B','O','D','a','A','B','0','1','2','3','4','h','s','X','Y','Z','O','D','B','0','1','L','Q','R','S','w','v','Y','Z','a','A','C','G','0','1','2','C','D','E','F','G','T','z','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','T','z','6','7','8','9','A','B','C','G','0','1','2','3','4','5','6','z','T','S','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','T','S','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','T','S','w','Y','Z','a','A','B','S','8','j','i','R','S','w','Y','Z','k','C','G','0','1','2','3','4','5','6','z','T','S','w','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','T','S','w','Y','Z','a','A','B','S','8','k','j','i','R','S','w','Y','X','C','G','0','1','2','3','4','5','6','z','T','S','w','Y','Z','a','A','B']
theorem raw21_chunk_checked_6083 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport4
      raw21ChunkPlan4 raw21ChunkNode6083 raw21ChunkInput6083=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6083 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode6083 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6083 [] raw21_chunk_checked_6083
#print axioms raw21_chunk_evidence_6083

def raw21ChunkInput6167 : List Char := []
theorem raw21_chunk_checked_6167 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport3
      raw21ChunkPlan3 raw21ChunkNode6167 raw21ChunkInput6167=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6167 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport3 raw21ChunkPlan3 raw21ChunkNode6167 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6167 [] raw21_chunk_checked_6167
#print axioms raw21_chunk_evidence_6167

def raw21ChunkInput6174 : List Char := []
theorem raw21_chunk_checked_6174 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport3
      raw21ChunkPlan3 raw21ChunkNode6174 raw21ChunkInput6174=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6174 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport3 raw21ChunkPlan3 raw21ChunkNode6174 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6174 [] raw21_chunk_checked_6174
#print axioms raw21_chunk_evidence_6174

def raw21ChunkInput6181 : List Char := []
theorem raw21_chunk_checked_6181 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport3
      raw21ChunkPlan3 raw21ChunkNode6181 raw21ChunkInput6181=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_6181 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport3 raw21ChunkPlan3 raw21ChunkNode6181 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput6181 [] raw21_chunk_checked_6181
#print axioms raw21_chunk_evidence_6181

end FullTurnCertificate
