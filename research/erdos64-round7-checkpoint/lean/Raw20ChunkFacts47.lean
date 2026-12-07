import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput994 : List Char := ['O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_994 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode994 raw20ChunkInput994=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_994 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode994 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput994 [] raw20_chunk_checked_994
#print axioms raw20_chunk_evidence_994

def raw20ChunkInput997 : List Char := ['O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_997 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode997 raw20ChunkInput997=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_997 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode997 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput997 [] raw20_chunk_checked_997
#print axioms raw20_chunk_evidence_997

def raw20ChunkInput1000 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1000 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1000 raw20ChunkInput1000=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1000 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1000 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1000 [] raw20_chunk_checked_1000
#print axioms raw20_chunk_evidence_1000

def raw20ChunkInput1003 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','R','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','R','S','T','X','D','C']
theorem raw20_chunk_checked_1003 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1003 raw20ChunkInput1003=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1003 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1003 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1003 [] raw20_chunk_checked_1003
#print axioms raw20_chunk_evidence_1003

end FullTurnCertificate
