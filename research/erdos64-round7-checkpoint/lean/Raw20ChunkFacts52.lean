import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1054 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','W','V','U','T','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1054 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1054 raw20ChunkInput1054=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1054 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1054 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1054 [] raw20_chunk_checked_1054
#print axioms raw20_chunk_evidence_1054

def raw20ChunkInput1057 : List Char := ['O','D','9','8','l','p','q','X','D','C','2','1','0','B','A','O','D','9','8','l','k','q','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_1057 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1057 raw20ChunkInput1057=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1057 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1057 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1057 [] raw20_chunk_checked_1057
#print axioms raw20_chunk_evidence_1057

def raw20ChunkInput1062 : List Char := ['O','D','v','R','Q','J','K','0','1','L','M','N','O','P','w','O','D','v','R','Q','J','K','0','1','L','M','N','O','P','w']
theorem raw20_chunk_checked_1062 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1062 raw20ChunkInput1062=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1062 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1062 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1062 [] raw20_chunk_checked_1062
#print axioms raw20_chunk_evidence_1062

def raw20ChunkInput1065 : List Char := ['O','F','R','S','s','r','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_1065 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1065 raw20ChunkInput1065=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1065 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1065 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1065 [] raw20_chunk_checked_1065
#print axioms raw20_chunk_evidence_1065

end FullTurnCertificate
