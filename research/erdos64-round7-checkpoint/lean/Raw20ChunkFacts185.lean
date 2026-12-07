import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4164 : List Char := ['C','G','2','1','0','K','J','I','H','G','F','l','8','7','6','5','4','3','S','8','r','s','t','Q','J','I','H','G']
theorem raw20_chunk_checked_4164 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4164 raw20ChunkInput4164=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4164 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4164 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4164 [] raw20_chunk_checked_4164
#print axioms raw20_chunk_evidence_4164

def raw20ChunkInput4174 : List Char := ['C','G','2','1','0','K','J','I','H','G','F','l','8','7','6','5','4','3','S','6','s','t','Q','J','I','H']
theorem raw20_chunk_checked_4174 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4174 raw20ChunkInput4174=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4174 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4174 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4174 [] raw20_chunk_checked_4174
#print axioms raw20_chunk_evidence_4174

def raw20ChunkInput4184 : List Char := ['C','G','2','1','0','K','J','I','H','G','F','l','8','7','6','5','4','3','S','4','E','D','X','r','S','4','E','D','X','r','S','6','r','E','D','X','Y','s','C','G','2','1','0','B','A','W','V','U','T','S','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3','S','4','E','D','X','r']
theorem raw20_chunk_checked_4184 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4184 raw20ChunkInput4184=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4184 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4184 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4184 [] raw20_chunk_checked_4184
#print axioms raw20_chunk_evidence_4184

def raw20ChunkInput4210 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','u','t','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','R','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','R','S','t','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','R','S','Y','X','D','C']
theorem raw20_chunk_checked_4210 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4210 raw20ChunkInput4210=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4210 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4210 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4210 [] raw20_chunk_checked_4210
#print axioms raw20_chunk_evidence_4210

end FullTurnCertificate
