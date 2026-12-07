import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput302 : List Char := ['C','G','0','1','L','Q','R','m','n','o','Z','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','Z','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','Z','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_302 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode302 raw18ChunkInput302=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_302 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode302 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput302 [] raw18_chunk_checked_302
#print axioms raw18_chunk_evidence_302

def raw18ChunkInput308 : List Char := ['C','G','0','1','L','Q','R','m','n','o','Z','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','Z','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','Z','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_308 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode308 raw18ChunkInput308=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_308 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode308 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput308 [] raw18_chunk_checked_308
#print axioms raw18_chunk_evidence_308

def raw18ChunkInput314 : List Char := ['O','D','Y','Z','a','A','B','0','1','L','M','t','s','r','X','O','D','Z','a','A','B','0','1','2','C','D','b','c','d','Y','O','D','a','A','B','0','1','2','3','4','h','g','f','Y','Z']
theorem raw18_chunk_checked_314 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode314 raw18ChunkInput314=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_314 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode314 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput314 [] raw18_chunk_checked_314
#print axioms raw18_chunk_evidence_314

def raw18ChunkInput320 : List Char := ['C','G','7','8','9','A','a','Z','Y','X','W','r','s','t','M','N','O','P','C','G','0','1','2','3','4','h','g','f','e','d','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','X','W','V','U','J','K']
theorem raw18_chunk_checked_320 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode320 raw18ChunkInput320=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_320 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode320 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput320 [] raw18_chunk_checked_320
#print axioms raw18_chunk_evidence_320

end FullTurnCertificate
