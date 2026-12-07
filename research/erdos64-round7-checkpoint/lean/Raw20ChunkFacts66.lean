import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1205 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1205 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1205 raw20ChunkInput1205=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1205 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1205 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1205 [] raw20_chunk_checked_1205
#print axioms raw20_chunk_evidence_1205

def raw20ChunkInput1208 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1208 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1208 raw20ChunkInput1208=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1208 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1208 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1208 [] raw20_chunk_checked_1208
#print axioms raw20_chunk_evidence_1208

def raw20ChunkInput1211 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','Q','R','s','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1211 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1211 raw20ChunkInput1211=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1211 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1211 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1211 [] raw20_chunk_checked_1211
#print axioms raw20_chunk_evidence_1211

def raw20ChunkInput1214 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1214 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1214 raw20ChunkInput1214=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1214 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1214 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1214 [] raw20_chunk_checked_1214
#print axioms raw20_chunk_evidence_1214

end FullTurnCertificate
