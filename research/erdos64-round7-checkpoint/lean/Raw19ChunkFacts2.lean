import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput274 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R']
theorem raw19_chunk_checked_274 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode274 raw19ChunkInput274=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_274 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode274 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput274 [] raw19_chunk_checked_274
#print axioms raw19_chunk_evidence_274

def raw19ChunkInput304 : List Char := ['C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','O','D','c','b','a','s','r','Q','R','l','6','5','4','e','d','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_304 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode304 raw19ChunkInput304=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_304 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode304 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput304 [] raw19_chunk_checked_304
#print axioms raw19_chunk_evidence_304

def raw19ChunkInput328 : List Char := ['C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','O','D','F','G','H','I','J','Q','R','S','r','Z','Y','D','E','O','D','F','G','H','I','J','Q','R','S','r','Z','Y','D','E','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','O','D','c','b','a','s','r','S','R','l','6','5','4','e','d','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','O','D','F','G','H','I','J','Q','R','S','r','s','Y','D','E','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_328 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode328 raw19ChunkInput328=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_328 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode328 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput328 [] raw19_chunk_checked_328
#print axioms raw19_chunk_evidence_328

def raw19ChunkInput368 : List Char := ['C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','O','D','F','G','H','I','J','Q','R','S','T','Z','Y','D','E','O','D','F','G','H','I','J','Q','R','S','T','Z','Y','D','E','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','O','D','c','b','a','s','T','S','R','l','6','5','4','e','d','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','O','D','F','G','H','I','J','Q','R','S','T','s','Y','D','E','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','R','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_368 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode368 raw19ChunkInput368=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_368 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode368 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput368 [] raw19_chunk_checked_368
#print axioms raw19_chunk_evidence_368

end FullTurnCertificate
