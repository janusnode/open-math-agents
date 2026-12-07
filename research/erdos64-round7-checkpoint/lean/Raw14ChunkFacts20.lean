import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput983 : List Char := ['D','4','3','5','o','-','C','G','1','2','3','a','s','t','u','v','w','R','Q','P','O','N','M','L','D','4','3','5','o','-','C','G','1','2','3','a','Z','t','u','v','w','R','Q','P','O','N','M','L','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','R','w','v','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','R','w','v','d','c','b','J','K']
theorem raw14_chunk_checked_983 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode983 raw14ChunkInput983=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_983 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode983 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput983 [] raw14_chunk_checked_983
#print axioms raw14_chunk_evidence_983

def raw14ChunkInput998 : List Char := ['D','4','3','5','o','-','C','G','0','B','A','9','8','7','6','5','4','o','z','y','x','I','J','K','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','H','I','J','K']
theorem raw14_chunk_checked_998 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport2
      raw14ChunkPlan2 raw14ChunkNode998 raw14ChunkInput998=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_998 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14ChunkNode998 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput998 [] raw14_chunk_checked_998
#print axioms raw14_chunk_evidence_998

def raw14ChunkInput1007 : List Char := ['D','4','3','5','o','-','C','W','0','B','T','S','R','Q','P','O','N','M','L','1','2','C','D','E','F','G','x','y','z','o','4','3','a','s','t','u','H','I','J','K','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','H','I','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','H','G','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','H','G','P','Q','R','S','T','B']
theorem raw14_chunk_checked_1007 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport2
      raw14ChunkPlan2 raw14ChunkNode1007 raw14ChunkInput1007=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1007 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14ChunkNode1007 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1007 [] raw14_chunk_checked_1007
#print axioms raw14_chunk_evidence_1007

def raw14ChunkInput1024 : List Char := ['D','4','3','5','o','-','C','G','0','B','A','9','8','7','6','5','4','o','z','y','H','I','J','K','D','4','3','5','o','-','C','G','0','B','A','9','8','7','6','5','4','o','z','y','H','I','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','H','G','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','y','H','G','P','Q','R','S','T','B']
theorem raw14_chunk_checked_1024 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport2
      raw14ChunkPlan2 raw14ChunkNode1024 raw14ChunkInput1024=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_1024 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14ChunkNode1024 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput1024 [] raw14_chunk_checked_1024
#print axioms raw14_chunk_evidence_1024

end FullTurnCertificate
