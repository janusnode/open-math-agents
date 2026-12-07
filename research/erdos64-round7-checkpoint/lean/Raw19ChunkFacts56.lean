import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4643 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','S','R','Q','J','K']
theorem raw19_chunk_checked_4643 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4643 raw19ChunkInput4643=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4643 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4643 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4643 [] raw19_chunk_checked_4643
#print axioms raw19_chunk_evidence_4643

def raw19ChunkInput4648 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','S','R','Q','J','K']
theorem raw19_chunk_checked_4648 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4648 raw19ChunkInput4648=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4648 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4648 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4648 [] raw19_chunk_checked_4648
#print axioms raw19_chunk_evidence_4648

def raw19ChunkInput4659 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','S','R','Q','J','K']
theorem raw19_chunk_checked_4659 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4659 raw19ChunkInput4659=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4659 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4659 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4659 [] raw19_chunk_checked_4659
#print axioms raw19_chunk_evidence_4659

def raw19ChunkInput4667 : List Char := ['C','G','0','1','2','C','D','E','F','G','H','l','6','7','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','S','4','J','Q','r','I','S','4','J','Q','r','I','S','4','J','Q','r','I','S','6','s','R','Q','J','I','r']
theorem raw19_chunk_checked_4667 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4667 raw19ChunkInput4667=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4667 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4667 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4667 [] raw19_chunk_checked_4667
#print axioms raw19_chunk_evidence_4667

end FullTurnCertificate
