import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput420 : List Char := ['C','G','0','1','L','M','N','s','r','q','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','V','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','V','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_420 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode420 raw18ChunkInput420=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_420 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode420 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput420 [] raw18_chunk_checked_420
#print axioms raw18_chunk_evidence_420

def raw18ChunkInput426 : List Char := ['C','G','0','1','L','M','N','s','r','q','p','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','O','D','a','A','B','0','1','2','3','4','h','g','f','Y','Z','C','G','0','1','2','3','4','h','g','f','e','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','Y','X','W','V','U','J','K','O','D','s','N','M','L','1','2','3','4','h','g','f','e','r','C','G','0','1','2','3','4','h','g','f','e','d','c','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','d','c','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','p','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','p','Y','Z','a','A','B']
theorem raw18_chunk_checked_426 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode426 raw18ChunkInput426=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_426 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode426 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput426 [] raw18_chunk_checked_426
#print axioms raw18_chunk_evidence_426

def raw18ChunkInput440 : List Char := ['C','G','0','1','L','M','N','s','r','q','Z','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','Z','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','Z','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_440 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode440 raw18ChunkInput440=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_440 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode440 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput440 [] raw18_chunk_checked_440
#print axioms raw18_chunk_evidence_440

def raw18ChunkInput446 : List Char := ['C','G','7','8','9','A','a','Z','Y','n','m','l','Q','L','M','N','O','P','C','G','0','1','2','C','D','b','c','d','e','f','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','X','W','V','U','J','K']
theorem raw18_chunk_checked_446 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode446 raw18ChunkInput446=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_446 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode446 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput446 [] raw18_chunk_checked_446
#print axioms raw18_chunk_evidence_446

end FullTurnCertificate
