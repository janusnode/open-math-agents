import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4078 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_4078 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4078 raw20ChunkInput4078=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4078 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4078 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4078 [] raw20_chunk_checked_4078
#print axioms raw20_chunk_evidence_4078

def raw20ChunkInput4080 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_4080 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4080 raw20ChunkInput4080=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4080 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4080 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4080 [] raw20_chunk_checked_4080
#print axioms raw20_chunk_evidence_4080

def raw20ChunkInput4082 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_4082 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4082 raw20ChunkInput4082=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4082 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4082 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4082 [] raw20_chunk_checked_4082
#print axioms raw20_chunk_evidence_4082

def raw20ChunkInput4084 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_4084 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4084 raw20ChunkInput4084=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4084 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4084 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4084 [] raw20_chunk_checked_4084
#print axioms raw20_chunk_evidence_4084

end FullTurnCertificate
