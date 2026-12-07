import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4152 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_4152 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4152 raw20ChunkInput4152=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4152 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4152 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4152 [] raw20_chunk_checked_4152
#print axioms raw20_chunk_evidence_4152

def raw20ChunkInput4155 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_4155 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4155 raw20ChunkInput4155=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4155 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4155 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4155 [] raw20_chunk_checked_4155
#print axioms raw20_chunk_evidence_4155

def raw20ChunkInput4158 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','q','r','b','c','d','e','3']
theorem raw20_chunk_checked_4158 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4158 raw20ChunkInput4158=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4158 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4158 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4158 [] raw20_chunk_checked_4158
#print axioms raw20_chunk_evidence_4158

def raw20ChunkInput4161 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','Z','Y','X','D','C']
theorem raw20_chunk_checked_4161 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4161 raw20ChunkInput4161=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4161 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4161 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4161 [] raw20_chunk_checked_4161
#print axioms raw20_chunk_evidence_4161

end FullTurnCertificate
