import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3755 : List Char := ['O','F','j','i','R','Q','L','1','2','3','4','h','g','t','u','v','k']
theorem raw21_chunk_checked_3755 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3755 raw21ChunkInput3755=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3755 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3755 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3755 [] raw21_chunk_checked_3755
#print axioms raw21_chunk_evidence_3755

def raw21ChunkInput3756 : List Char := ['C','G','0','1','2','3','4','h','g','t','u','v','j','k','V','U','J','K']
theorem raw21_chunk_checked_3756 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode3756 raw21ChunkInput3756=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3756 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode3756 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3756 [] raw21_chunk_checked_3756
#print axioms raw21_chunk_evidence_3756

def raw21ChunkInput3757 : List Char := ['C','G','0','1','2','3','4','h','g','f','e','d','c','x','V','U','J','K']
theorem raw21_chunk_checked_3757 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode3757 raw21ChunkInput3757=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3757 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3757 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3757 [] raw21_chunk_checked_3757
#print axioms raw21_chunk_evidence_3757

def raw21ChunkInput3759 : List Char := ['C','G','2','3','4','5','-','z','y','x','w','S','T','G','F','E','D','C','S','4','R','S','w','i','S','4','R','S','w','i','S','6','i','R','S','w','x','j','C','G','1','2','C','D','b','c','d','e','f','g','t','T','S','R','Q','L','S','4','w','S','R','i','S','4','w','S','R','i','S','6','x','w','S','R','i','j','C','G','0','1','2','3','4','h','s','t','T','S','w','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','T','S','w','Y','Z','a','A','B','C','G','0','1','2','3','4','h','s','t','T','S','w','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','t','T','S','w','Y','Z','a','A','B','C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3759 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport4
      raw21ChunkPlan4 raw21ChunkNode3759 raw21ChunkInput3759=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3759 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode3759 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3759 [] raw21_chunk_checked_3759
#print axioms raw21_chunk_evidence_3759

end FullTurnCertificate
