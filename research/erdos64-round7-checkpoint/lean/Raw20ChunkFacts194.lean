import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4508 : List Char := ['C','G','2','1','0','B','A','9','8','7','6','w','v','u','F','E','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','u','F','E','D','C']
theorem raw20_chunk_checked_4508 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4508 raw20ChunkInput4508=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4508 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4508 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4508 [] raw20_chunk_checked_4508
#print axioms raw20_chunk_evidence_4508

def raw20ChunkInput4515 : List Char := ['O','F','w','6','5','4','3','2','C','D','E','F','G','H','I','u','v','O','F','w','6','5','4','3','2','C','D','E','F','G','H','I','u','v']
theorem raw20_chunk_checked_4515 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4515 raw20ChunkInput4515=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4515 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4515 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4515 [] raw20_chunk_checked_4515
#print axioms raw20_chunk_evidence_4515

def raw20ChunkInput4522 : List Char := ['O','D','6','5','4','3','2','C','D','E','F','G','u','v','w','O','D','6','5','4','3','2','C','D','E','F','G','u','v','w']
theorem raw20_chunk_checked_4522 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4522 raw20ChunkInput4522=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4522 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4522 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4522 [] raw20_chunk_checked_4522
#print axioms raw20_chunk_evidence_4522

def raw20ChunkInput4529 : List Char := ['C','G','2','1','0','K','J','I','r','q','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','I','r','q','k','l','8','7','6','5','4','3','C','G','2','1','0','K','J','I','r','b','a','l','8','7','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','w','6','5','4','3']
theorem raw20_chunk_checked_4529 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode4529 raw20ChunkInput4529=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4529 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode4529 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4529 [] raw20_chunk_checked_4529
#print axioms raw20_chunk_evidence_4529

end FullTurnCertificate
