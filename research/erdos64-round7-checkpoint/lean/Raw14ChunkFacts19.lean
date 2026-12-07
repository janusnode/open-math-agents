import Raw14ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkInput881 : List Char := ['D','4','3','5','o','-','O','D','S','T','B','0','1','2','3','4','o','z','y','Q','R','D','4','3','5','o','-','O','D','3','4','o','z','y','Q','R','S','T','B','0','1','2']
theorem raw14_chunk_checked_881 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode881 raw14ChunkInput881=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_881 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode881 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput881 [] raw14_chunk_checked_881
#print axioms raw14_chunk_evidence_881

def raw14ChunkInput889 : List Char := ['D','4','3','5','o','-','C','G','1','2','3','a','s','t','u','v','S','R','Q','P','O','N','M','L','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','v','S','T','B']
theorem raw14_chunk_checked_889 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode889 raw14ChunkInput889=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_889 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode889 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput889 [] raw14_chunk_checked_889
#print axioms raw14_chunk_evidence_889

def raw14ChunkInput897 : List Char := ['D','4','3','5','o','-','C','G','1','2','3','a','s','t','u','v','S','R','Q','P','O','N','M','L','D','4','3','5','o','-','C','G','0','1','L','M','U','V','W','X','Y','Z','t','u','v','S','T','B']
theorem raw14_chunk_checked_897 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode897 raw14ChunkInput897=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_897 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode897 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput897 [] raw14_chunk_checked_897
#print axioms raw14_chunk_evidence_897

def raw14ChunkInput905 : List Char := ['D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','u','v','w','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','u','v','w','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','w','v','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','w','v','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','a','s','e','d','c','w','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','e','d','c','w','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','w','v','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','w','v','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','w','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','w','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','d','e','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','d','e','f','g','h','A','B','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','a','s','t','e','f','g','D','4','3','5','o','-','O','D','h','A','B','0','1','2','3','a','Z','t','e','f','g','D','4','3','5','o','-','C','G','0','1','2','3','a','s','t','d','c','w','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','a','Z','t','d','c','w','P','Q','R','S','T','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','w','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','w','e','d','c','b','J','K','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','d','e','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','d','e','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','d','e','f','g','h','A','B','D','4','3','5','o','-','C','G','0','1','2','3','4','o','z','Q','P','d','e','f','g','h','A','B']
theorem raw14_chunk_checked_905 :
    checkRefinementTree raw14ChunkLeaf raw14ChunkPrune raw14ChunkSupport3
      raw14ChunkPlan3 raw14ChunkNode905 raw14ChunkInput905=some [] := by
  decide +kernel
theorem raw14_chunk_evidence_905 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode905 :=
  refinementEvidence_checked _ _ _ _ _ _ raw14ChunkLeaf raw14_chunk_leaf_sound
    raw14ChunkInput905 [] raw14_chunk_checked_905
#print axioms raw14_chunk_evidence_905

end FullTurnCertificate
