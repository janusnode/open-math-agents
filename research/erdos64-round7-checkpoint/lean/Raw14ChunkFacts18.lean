import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput786 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','v','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','v','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','O','v','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','O','v','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','O','v','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','O','v','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','O','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','O','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','O','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','O','e','d','c','b','J','K']
theorem raw14_chunk_checked_786 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode786 raw14ChunkInput786=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_786 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode786 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput786 [] raw14_chunk_checked_786
#print axioms raw14_chunk_evidence_786

def raw14ChunkInput822 : List Char := ['D','4','3','5','o','-','O','D','S','T','B','0','1','2','3','4','o','z','y','Q','R','D','4','3','5','o','-','O','D','S','T','B','0','1','2','3','4','o','z','y','Q','R','D','4','3','5','o','-','O','D','S','T','B','0','1','2','3','4','o','z','y','Q','R','D','4','3','5','o','-','O','D','S','T','B','0','1','2','3','4','o','z','y','Q','R','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','a','s','t','e','f','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','a','Z','t','e','f','g']
theorem raw14_chunk_checked_822 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode822 raw14ChunkInput822=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_822 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode822 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput822 [] raw14_chunk_checked_822
#print axioms raw14_chunk_evidence_822

def raw14ChunkInput844 : List Char := ['D','4','3','5','o','-','C','G','M','N','O','P','Q','v','u','t','s','a','Z','Y','X','W','V','U','D','4','3','5','o','-','C','W','0','1','2','3','4','5','6','7','8','9','A','B','T','S','R','y','z','o','n','m','l','k','j','i','D','E','F','G','H','I','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','R','Q','v','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','R','Q','v','d','c','b','J','K']
theorem raw14_chunk_checked_844 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode844 raw14ChunkInput844=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_844 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode844 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput844 [] raw14_chunk_checked_844
#print axioms raw14_chunk_evidence_844

def raw14ChunkInput859 : List Char := ['D','4','3','5','o','-','C','G','3','4','o','z','y','P','O','N','M','U','V','W','X','Y','Z','a','D','4','3','5','o','-','C','G','3','4','o','z','y','P','O','N','M','U','V','W','X','Y','Z','a','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','P','Q','v','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','P','Q','v','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','v','Q','P','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','v','Q','P','d','c','b','J','K']
theorem raw14_chunk_checked_859 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode859 raw14ChunkInput859=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_859 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode859 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput859 [] raw14_chunk_checked_859
#print axioms raw14_chunk_evidence_859

end FullTurnCertificate
