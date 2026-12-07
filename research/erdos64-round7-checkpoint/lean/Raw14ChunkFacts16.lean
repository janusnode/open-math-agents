import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput617 : List Char := ['D','4','3','5','o','-','C','W','0','1','2','3','4','5','6','7','8','9','A','B','T','S','R','y','z','o','n','m','l','k','j','i','D','E','F','G','H','I','J','K','D','4','3','5','o','-','C','W','0','1','2','3','4','5','6','7','8','9','A','B','T','S','R','y','z','o','n','m','l','k','j','i','D','E','F','G','H','I','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','R','Q','P','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','R','Q','P','d','c','b','J','K']
theorem raw14_chunk_checked_617 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode617 raw14ChunkInput617=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_617 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode617 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput617 [] raw14_chunk_checked_617
#print axioms raw14_chunk_evidence_617

def raw14ChunkInput632 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','x','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','d','e','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','d','e','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','f','e','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','f','e','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','e','f','x','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','e','f','x','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','e','d','x','O','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','e','d','x','O','P','Q','R','S','T','B']
theorem raw14_chunk_checked_632 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode632 raw14ChunkInput632=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_632 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode632 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput632 [] raw14_chunk_checked_632
#print axioms raw14_chunk_evidence_632

def raw14ChunkInput675 : List Char := ['D','4','3','5','o','-','O','D','S','T','B','0','1','2','3','4','o','z','y','x','R','D','4','3','5','o','-','O','D','3','a','Z','t','u','Q','R','S','T','B','0','1','2']
theorem raw14_chunk_checked_675 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode675 raw14ChunkInput675=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_675 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode675 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput675 [] raw14_chunk_checked_675
#print axioms raw14_chunk_evidence_675

def raw14ChunkInput683 : List Char := ['D','4','3','5','o','-','O','D','S','T','B','0','1','2','3','a','s','t','u','Q','R','D','4','3','5','o','-','O','D','S','T','B','0','1','2','3','a','Z','t','u','Q','R','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','e','f','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','4','o','z','e','f','g','D','4','3','5','o','-','O','D','S','T','B','0','1','2','3','a','s','t','u','Q','R','D','4','3','5','o','-','O','D','S','T','B','0','1','2','3','a','Z','t','u','Q','R']
theorem raw14_chunk_checked_683 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode683 raw14ChunkInput683=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_683 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode683 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput683 [] raw14_chunk_checked_683
#print axioms raw14_chunk_evidence_683

end FullTurnCertificate
