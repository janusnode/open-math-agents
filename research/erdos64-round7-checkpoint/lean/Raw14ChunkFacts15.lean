import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput471 : List Char := ['D','4','3','5','o','-','C','G','1','2','3','4','o','z','y','x','S','R','Q','P','O','N','M','L','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','t','Q','R','S','T','B']
theorem raw14_chunk_checked_471 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode471 raw14ChunkInput471=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_471 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode471 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput471 [] raw14_chunk_checked_471
#print axioms raw14_chunk_evidence_471

def raw14ChunkInput479 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','w','P','Q','R','S','T','B','C','G','0','1','2','3','4','o','n','m','l','k','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','w','P','Q','R','S','T','B','C','G','0','1','2','3','4','o','n','m','l','k','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','c','d','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','c','d','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','e','d','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','e','d','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','f','e','d','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','f','e','d','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','d','e','w','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','d','e','w','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','f','e','w','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','f','e','w','P','Q','R','S','T','B','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','e','f','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','e','f','g','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','d','c','w','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','d','c','w','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','e','d','c','w','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','e','d','c','w','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','e','f','x','w','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','e','f','x','w','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','e','d','x','w','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','e','d','x','w','P','Q','R','S','T','B']
theorem raw14_chunk_checked_479 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode479 raw14ChunkInput479=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_479 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode479 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput479 [] raw14_chunk_checked_479
#print axioms raw14_chunk_evidence_479

def raw14ChunkInput559 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','d','e','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','d','e','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','f','e','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','f','e','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','e','f','x','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','e','f','x','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','e','d','x','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','e','d','x','O','P','Q','R','S','T','B']
theorem raw14_chunk_checked_559 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode559 raw14ChunkInput559=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_559 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode559 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput559 [] raw14_chunk_checked_559
#print axioms raw14_chunk_evidence_559

def raw14ChunkInput595 : List Char := ['D','4','3','5','o','-','C','G','4','5','6','7','8','9','A','B','T','S','R','Q','x','y','z','o','D','4','3','5','o','-','C','G','4','5','6','7','8','9','A','B','T','S','R','Q','x','y','z','o','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','Q','P','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','Q','P','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','P','Q','x','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','P','Q','x','d','c','b','J','K']
theorem raw14_chunk_checked_595 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode595 raw14ChunkInput595=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_595 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode595 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput595 [] raw14_chunk_checked_595
#print axioms raw14_chunk_evidence_595

end FullTurnCertificate
