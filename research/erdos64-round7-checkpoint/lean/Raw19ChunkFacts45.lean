import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput3670 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','U','a','Z','Y','v','w','8','9','A','B','X','W','V','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','U','s','b','a','Z','w','8','9','A','B','X','W','V','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R']
theorem raw19_chunk_checked_3670 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode3670 raw19ChunkInput3670=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3670 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode3670 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3670 [] raw19_chunk_checked_3670
#print axioms raw19_chunk_evidence_3670

def raw19ChunkInput3700 : List Char := ['C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','O','D','c','b','a','s','r','Q','R','l','6','5','4','e','d','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_3700 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode3700 raw19ChunkInput3700=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3700 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode3700 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3700 [] raw19_chunk_checked_3700
#print axioms raw19_chunk_evidence_3700

def raw19ChunkInput3724 : List Char := ['C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','O','D','F','G','H','I','J','Q','R','S','r','Z','Y','D','E','O','D','F','G','H','I','J','Q','R','S','r','Z','Y','D','E','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','O','D','c','b','a','s','r','S','R','l','6','5','4','e','d','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','O','D','F','G','H','I','J','Q','R','S','r','s','Y','D','E','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_3724 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode3724 raw19ChunkInput3724=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3724 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode3724 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3724 [] raw19_chunk_checked_3724
#print axioms raw19_chunk_evidence_3724

def raw19ChunkInput3764 : List Char := ['C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','O','D','F','G','H','I','J','Q','R','S','T','Z','Y','D','E','O','D','F','G','H','I','J','Q','R','S','T','Z','Y','D','E','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','O','D','c','b','a','s','T','S','R','l','6','5','4','e','d','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','O','D','F','G','H','I','J','Q','R','S','T','s','Y','D','E','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_3764 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode3764 raw19ChunkInput3764=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3764 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode3764 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3764 [] raw19_chunk_checked_3764
#print axioms raw19_chunk_evidence_3764

end FullTurnCertificate
