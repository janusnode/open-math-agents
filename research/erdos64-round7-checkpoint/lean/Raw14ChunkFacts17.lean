import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput705 : List Char := ['D','4','3','5','o','-','C','G','1','2','3','4','o','z','y','x','S','R','Q','P','O','N','M','L','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','R','S','T','B']
theorem raw14_chunk_checked_705 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode705 raw14ChunkInput705=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_705 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode705 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput705 [] raw14_chunk_checked_705
#print axioms raw14_chunk_evidence_705

def raw14ChunkInput713 : List Char := ['D','4','3','5','o','-','C','G','3','4','5','6','7','8','9','A','B','T','S','R','u','t','s','a','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','R','Q','x','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','R','Q','x','d','c','b','J','K']
theorem raw14_chunk_checked_713 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode713 raw14ChunkInput713=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_713 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode713 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput713 [] raw14_chunk_checked_713
#print axioms raw14_chunk_evidence_713

def raw14ChunkInput728 : List Char := ['D','4','3','5','o','-','C','G','3','4','5','6','7','8','9','A','B','T','S','R','u','t','s','a','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','R','Q','P','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','R','Q','P','d','c','b','J','K']
theorem raw14_chunk_checked_728 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode728 raw14ChunkInput728=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_728 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode728 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput728 [] raw14_chunk_checked_728
#print axioms raw14_chunk_evidence_728

def raw14ChunkInput743 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','v','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','v','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','P','O','v','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','P','O','v','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','P','O','v','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','P','O','v','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','P','O','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','P','O','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','P','O','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','P','O','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','v','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','v','O','P','Q','R','S','T','B']
theorem raw14_chunk_checked_743 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode743 raw14ChunkInput743=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_743 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode743 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput743 [] raw14_chunk_checked_743
#print axioms raw14_chunk_evidence_743

end FullTurnCertificate
