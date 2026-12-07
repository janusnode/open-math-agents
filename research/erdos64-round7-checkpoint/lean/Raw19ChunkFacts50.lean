import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4304 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','p','q','V','W','X','B','C','G','0','1','L','M','N','O','P','7','6','l','k','q','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','U','T','S','R','Q','J','K','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','C','G','0','1','2','3','4','e','d','c','b','a','Z','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B']
theorem raw19_chunk_checked_4304 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4304 raw19ChunkInput4304=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4304 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4304 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4304 [] raw19_chunk_checked_4304
#print axioms raw19_chunk_evidence_4304

def raw19ChunkInput4330 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','p','q','V','W','X','B','C','G','0','1','L','M','N','O','P','7','6','l','k','q','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B']
theorem raw19_chunk_checked_4330 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4330 raw19ChunkInput4330=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4330 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4330 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4330 [] raw19_chunk_checked_4330
#print axioms raw19_chunk_evidence_4330

def raw19ChunkInput4341 : List Char := ['S','A','w','v','u','t','W','X','B','A','9','8','S','A','t','u','v','w','8','9','A','B','X','W','S','A','w','8','9','A','B','X','W','b','a','v','S','A','w','8','9','A','B','X','W','b','a','v','S','A','w','8','9','A','B','X','W','b','a','Z','S','A','w','8','9','A','B','X','W','b','a','Z','S','A','w','8','9','A','B','X','W','t','a','Z','S','A','w','8','9','A','B','X','W','t','a','Z']
theorem raw19_chunk_checked_4341 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4341 raw19ChunkInput4341=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4341 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4341 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4341 [] raw19_chunk_checked_4341
#print axioms raw19_chunk_evidence_4341

def raw19ChunkInput4355 : List Char := ['S','8','u','v','w','8','9','A','B','X','S','8','9','A','B','X','u','v','w','8']
theorem raw19_chunk_checked_4355 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4355 raw19ChunkInput4355=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4355 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4355 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4355 [] raw19_chunk_checked_4355
#print axioms raw19_chunk_evidence_4355

end FullTurnCertificate
