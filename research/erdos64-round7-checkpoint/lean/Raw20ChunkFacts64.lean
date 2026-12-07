import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1183 : List Char := ['C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1183 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1183 raw20ChunkInput1183=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1183 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1183 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1183 [] raw20_chunk_checked_1183
#print axioms raw20_chunk_evidence_1183

def raw20ChunkInput1185 : List Char := ['C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1185 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1185 raw20ChunkInput1185=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1185 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1185 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1185 [] raw20_chunk_checked_1185
#print axioms raw20_chunk_evidence_1185

def raw20ChunkInput1187 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1187 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1187 raw20ChunkInput1187=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1187 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1187 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1187 [] raw20_chunk_checked_1187
#print axioms raw20_chunk_evidence_1187

def raw20ChunkInput1190 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1190 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1190 raw20ChunkInput1190=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1190 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1190 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1190 [] raw20_chunk_checked_1190
#print axioms raw20_chunk_evidence_1190

end FullTurnCertificate
