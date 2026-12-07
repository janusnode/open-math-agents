import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3794 : List Char := ['C','G','0','1','L','Q','R','i','y','z','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','i','j','z','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','i','y','z','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','i','j','z','-','5','6','7','8','9','A','B','C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','W','V','U','J','K']
theorem raw21_chunk_checked_3794 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport4
      raw21ChunkPlan4 raw21ChunkNode3794 raw21ChunkInput3794=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3794 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode3794 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3794 [] raw21_chunk_checked_3794
#print axioms raw21_chunk_evidence_3794

def raw21ChunkInput3811 : List Char := ['C','G','0','1','2','3','4','5','-','z','y','x','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','x','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','y','x','T','G','H','I','J','K']
theorem raw21_chunk_checked_3811 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport4
      raw21ChunkPlan4 raw21ChunkNode3811 raw21ChunkInput3811=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3811 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode3811 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3811 [] raw21_chunk_checked_3811
#print axioms raw21_chunk_evidence_3811

def raw21ChunkInput3824 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','S','T','G','H','I','J','K','C','G','0','1','2','3','4','h','s','t','u','S','T','G','H','I','J','K','C','G','0','1','2','3','4','h','g','t','u','S','T','G','H','I','J','K','C','G','0','1','2','3','4','h','g','t','u','S','T','G','H','I','J','K','C','G','0','1','2','3','4','h','X','Y','u','S','T','G','H','I','J','K','C','G','0','1','2','3','4','h','X','Y','u','S','T','G','H','I','J','K','C','G','0','1','2','3','4','h','s','t','u','S','T','G','H','I','J','K','C','G','0','1','2','3','4','h','g','t','u','S','T','G','H','I','J','K']
theorem raw21_chunk_checked_3824 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport4
      raw21ChunkPlan4 raw21ChunkNode3824 raw21ChunkInput3824=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3824 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode3824 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3824 [] raw21_chunk_checked_3824
#print axioms raw21_chunk_evidence_3824

def raw21ChunkInput3847 : List Char := ['O','D','S','R','Q','L','1','2','3','4','h','s','t','u','T','O','D','R','S','x','y','z','-','5','4','3','2','1','L','Q']
theorem raw21_chunk_checked_3847 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport4
      raw21ChunkPlan4 raw21ChunkNode3847 raw21ChunkInput3847=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3847 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode3847 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3847 [] raw21_chunk_checked_3847
#print axioms raw21_chunk_evidence_3847

end FullTurnCertificate
