import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1167 : List Char := ['C','G','2','1','0','K','J','Q','R','s','r','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1167 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1167 raw20ChunkInput1167=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1167 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1167 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1167 [] raw20_chunk_checked_1167
#print axioms raw20_chunk_evidence_1167

def raw20ChunkInput1169 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','s','Y','X','D','C']
theorem raw20_chunk_checked_1169 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1169 raw20ChunkInput1169=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1169 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1169 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1169 [] raw20_chunk_checked_1169
#print axioms raw20_chunk_evidence_1169

def raw20ChunkInput1171 : List Char := ['C','G','2','1','0','K','J','Q','R','s','r','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1171 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1171 raw20ChunkInput1171=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1171 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1171 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1171 [] raw20_chunk_checked_1171
#print axioms raw20_chunk_evidence_1171

def raw20ChunkInput1173 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','s','c','d','e','3']
theorem raw20_chunk_checked_1173 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1173 raw20ChunkInput1173=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1173 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1173 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1173 [] raw20_chunk_checked_1173
#print axioms raw20_chunk_evidence_1173

end FullTurnCertificate
