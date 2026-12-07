import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3855 : List Char := ['C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K']
theorem raw21_chunk_checked_3855 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport4
      raw21ChunkPlan4 raw21ChunkNode3855 raw21ChunkInput3855=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3855 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode3855 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3855 [] raw21_chunk_checked_3855
#print axioms raw21_chunk_evidence_3855

def raw21ChunkInput3891 : List Char := ['C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','C','G','0','1','L','M','N','o','n','m','l','k','j','W','V','U','J','K','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','C','G','0','1','L','M','N','o','n','m','l','k','j','Y','Z','a','A','B','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','L','Q','R','S','T','z','-','5','6','7','8','9','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K']
theorem raw21_chunk_checked_3891 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport4
      raw21ChunkPlan4 raw21ChunkNode3891 raw21ChunkInput3891=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3891 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode3891 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3891 [] raw21_chunk_checked_3891
#print axioms raw21_chunk_evidence_3891

def raw21ChunkInput3927 : List Char := ['O','D','S','R','Q','L','1','2','3','4','5','-','z','y','T','O','D','F','G','T','y','z','-','5','4','3','2','C','D','E','O','D','B','0','1','L','Q','R','S','v','u','Y','Z','a','A','O','D','3','2','1','L','Q','R','S','v','Y','X','s','h','4','O','D','0','K','J','U','V','W','X','g','h','4','3','2','1']
theorem raw21_chunk_checked_3927 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport4
      raw21ChunkPlan4 raw21ChunkNode3927 raw21ChunkInput3927=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3927 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode3927 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3927 [] raw21_chunk_checked_3927
#print axioms raw21_chunk_evidence_3927

def raw21ChunkInput3947 : List Char := ['C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','S','T','G','H','I','J','K']
theorem raw21_chunk_checked_3947 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport4
      raw21ChunkPlan4 raw21ChunkNode3947 raw21ChunkInput3947=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3947 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode3947 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3947 [] raw21_chunk_checked_3947
#print axioms raw21_chunk_evidence_3947

end FullTurnCertificate
