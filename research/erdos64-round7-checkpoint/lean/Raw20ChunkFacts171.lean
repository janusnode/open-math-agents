import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4004 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_4004 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4004 raw20ChunkInput4004=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4004 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4004 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4004 [] raw20_chunk_checked_4004
#print axioms raw20_chunk_evidence_4004

def raw20ChunkInput4007 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_4007 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4007 raw20ChunkInput4007=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4007 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4007 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4007 [] raw20_chunk_checked_4007
#print axioms raw20_chunk_evidence_4007

def raw20ChunkInput4010 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_4010 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4010 raw20ChunkInput4010=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4010 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4010 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4010 [] raw20_chunk_checked_4010
#print axioms raw20_chunk_evidence_4010

def raw20ChunkInput4013 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','a','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_4013 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4013 raw20ChunkInput4013=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4013 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4013 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4013 [] raw20_chunk_checked_4013
#print axioms raw20_chunk_evidence_4013

end FullTurnCertificate
