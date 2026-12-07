import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4200 : List Char := ['O','D','F','G','T','y','z','-','5','4','3','2','C','D','E','O','D','2','C','D','E','F','G','H','u','t','g','h','4','3']
theorem raw21_chunk_checked_4200 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4200 raw21ChunkInput4200=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4200 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4200 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4200 [] raw21_chunk_checked_4200
#print axioms raw21_chunk_evidence_4200

def raw21ChunkInput4213 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','z','y','U','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','y','U','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','k','l','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','I','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','I','J','K','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_4213 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4213 raw21ChunkInput4213=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4213 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4213 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4213 [] raw21_chunk_checked_4213
#print axioms raw21_chunk_evidence_4213

def raw21ChunkInput4234 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','s','t','u','I','J','K','C','G','0','B','A','9','8','7','6','5','4','h','l','m','u','I','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','I','J','K']
theorem raw21_chunk_checked_4234 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4234 raw21ChunkInput4234=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4234 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4234 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4234 [] raw21_chunk_checked_4234
#print axioms raw21_chunk_evidence_4234

def raw21ChunkInput4245 : List Char := []
theorem raw21_chunk_checked_4245 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4245 raw21ChunkInput4245=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4245 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4245 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4245 [] raw21_chunk_checked_4245
#print axioms raw21_chunk_evidence_4245

end FullTurnCertificate
