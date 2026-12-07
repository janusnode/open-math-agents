import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4232 : List Char := ['C','W','2','1','0','K','J','I','H','G','F','s','t','u','v','w','6','7','8','9','A','W','V','f','g','h','i','j','k','l','p','E','D','C','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','E','D','C']
theorem raw20_chunk_checked_4232 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4232 raw20ChunkInput4232=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4232 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4232 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4232 [] raw20_chunk_checked_4232
#print axioms raw20_chunk_evidence_4232

def raw20ChunkInput4239 : List Char := ['C','G','2','1','0','K','J','I','H','G','t','u','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','E','D','C']
theorem raw20_chunk_checked_4239 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4239 raw20ChunkInput4239=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4239 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4239 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4239 [] raw20_chunk_checked_4239
#print axioms raw20_chunk_evidence_4239

def raw20ChunkInput4246 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','u','t','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','t','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','R','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','R','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','R','S','t','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','R','S','t','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','R','S','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','R','S','Y','X','D','C']
theorem raw20_chunk_checked_4246 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4246 raw20ChunkInput4246=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4246 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4246 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4246 [] raw20_chunk_checked_4246
#print axioms raw20_chunk_evidence_4246

def raw20ChunkInput4274 : List Char := ['S','A','5','4','3','2','C','t','u','v','w','6','S','A','5','4','3','2','C','t','u','v','w','6']
theorem raw20_chunk_checked_4274 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4274 raw20ChunkInput4274=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4274 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4274 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4274 [] raw20_chunk_checked_4274
#print axioms raw20_chunk_evidence_4274

end FullTurnCertificate
