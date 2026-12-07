import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput982 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_982 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode982 raw20ChunkInput982=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_982 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode982 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput982 [] raw20_chunk_checked_982
#print axioms raw20_chunk_evidence_982

def raw20ChunkInput985 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','R','S','T','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','R','S','T','d','e','3']
theorem raw20_chunk_checked_985 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode985 raw20ChunkInput985=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_985 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode985 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput985 [] raw20_chunk_checked_985
#print axioms raw20_chunk_evidence_985

def raw20ChunkInput988 : List Char := ['O','F','R','S','T','s','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','T','s','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_988 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode988 raw20ChunkInput988=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_988 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode988 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput988 [] raw20_chunk_checked_988
#print axioms raw20_chunk_evidence_988

def raw20ChunkInput991 : List Char := ['O','D','Q','R','S','T','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','T','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_991 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode991 raw20ChunkInput991=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_991 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode991 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput991 [] raw20_chunk_checked_991
#print axioms raw20_chunk_evidence_991

end FullTurnCertificate
