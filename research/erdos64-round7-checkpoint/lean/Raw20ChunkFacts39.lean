import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput907 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','W','V','U','T','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_907 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode907 raw20ChunkInput907=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_907 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode907 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput907 [] raw20_chunk_checked_907
#print axioms raw20_chunk_evidence_907

def raw20ChunkInput910 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_910 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode910 raw20ChunkInput910=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_910 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode910 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput910 [] raw20_chunk_checked_910
#print axioms raw20_chunk_evidence_910

def raw20ChunkInput913 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','S','T','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','v','S','T','d','e','3']
theorem raw20_chunk_checked_913 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode913 raw20ChunkInput913=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_913 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode913 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput913 [] raw20_chunk_checked_913
#print axioms raw20_chunk_evidence_913

def raw20ChunkInput916 : List Char := ['O','F','R','S','T','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','T','a','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_916 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode916 raw20ChunkInput916=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_916 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode916 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput916 [] raw20_chunk_checked_916
#print axioms raw20_chunk_evidence_916

end FullTurnCertificate
