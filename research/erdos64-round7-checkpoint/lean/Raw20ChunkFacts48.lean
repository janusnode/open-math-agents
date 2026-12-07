import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1006 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1006 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1006 raw20ChunkInput1006=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1006 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1006 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1006 [] raw20_chunk_checked_1006
#print axioms raw20_chunk_evidence_1006

def raw20ChunkInput1009 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1009 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1009 raw20ChunkInput1009=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1009 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1009 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1009 [] raw20_chunk_checked_1009
#print axioms raw20_chunk_evidence_1009

def raw20ChunkInput1012 : List Char := ['O','D','Q','R','S','T','s','X','D','C','2','1','0','K','J','O','D','Q','R','S','T','s','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1012 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1012 raw20ChunkInput1012=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1012 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1012 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1012 [] raw20_chunk_checked_1012
#print axioms raw20_chunk_evidence_1012

def raw20ChunkInput1015 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_1015 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1015 raw20ChunkInput1015=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1015 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1015 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1015 [] raw20_chunk_checked_1015
#print axioms raw20_chunk_evidence_1015

end FullTurnCertificate
