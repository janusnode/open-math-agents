import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1253 : List Char := ['C','G','2','1','0','K','J','Q','R','S','v','w','P','7','6','5','4','3']
theorem raw20_chunk_checked_1253 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1253 raw20ChunkInput1253=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1253 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1253 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1253 [] raw20_chunk_checked_1253
#print axioms raw20_chunk_evidence_1253

def raw20ChunkInput1255 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','s','c','d','e','3']
theorem raw20_chunk_checked_1255 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1255 raw20ChunkInput1255=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1255 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1255 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1255 [] raw20_chunk_checked_1255
#print axioms raw20_chunk_evidence_1255

def raw20ChunkInput1257 : List Char := ['O','D','Q','R','s','r','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1257 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1257 raw20ChunkInput1257=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1257 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1257 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1257 [] raw20_chunk_checked_1257
#print axioms raw20_chunk_evidence_1257

def raw20ChunkInput1259 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_1259 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1259 raw20ChunkInput1259=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1259 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1259 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1259 [] raw20_chunk_checked_1259
#print axioms raw20_chunk_evidence_1259

end FullTurnCertificate
