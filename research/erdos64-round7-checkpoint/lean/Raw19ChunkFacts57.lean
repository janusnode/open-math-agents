import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4693 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','u','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','Z','a','R','Q','J','K']
theorem raw19_chunk_checked_4693 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4693 raw19ChunkInput4693=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4693 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4693 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4693 [] raw19_chunk_checked_4693
#print axioms raw19_chunk_evidence_4693

def raw19ChunkInput4711 : List Char := ['C','G','0','1','2','C','D','E','F','G','H','l','6','7','8','9','A','B','S','8','F','E','D','Y','t','s','r','G']
theorem raw19_chunk_checked_4711 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4711 raw19ChunkInput4711=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4711 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4711 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4711 [] raw19_chunk_checked_4711
#print axioms raw19_chunk_evidence_4711

def raw19ChunkInput4719 : List Char := ['C','G','0','1','2','C','D','E','F','G','H','l','6','7','8','9','A','B','S','6','F','E','D','Y','t','s']
theorem raw19_chunk_checked_4719 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4719 raw19ChunkInput4719=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4719 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4719 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4719 [] raw19_chunk_checked_4719
#print axioms raw19_chunk_evidence_4719

def raw19ChunkInput4727 : List Char := ['C','G','0','1','2','C','D','E','F','G','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','k','l','6','7','8','9','A','B']
theorem raw19_chunk_checked_4727 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4727 raw19ChunkInput4727=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4727 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4727 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4727 [] raw19_chunk_checked_4727
#print axioms raw19_chunk_evidence_4727

end FullTurnCertificate
