import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput452 : List Char := ['C','G','0','B','A','9','8','7','P','O','N','s','r','W','V','U','J','K']
theorem raw18_chunk_checked_452 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode452 raw18ChunkInput452=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_452 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode452 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput452 [] raw18_chunk_checked_452
#print axioms raw18_chunk_evidence_452

def raw18ChunkInput456 : List Char := ['C','G','0','1','L','M','N','s','r','q','Z','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','Z','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','Z','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_456 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode456 raw18ChunkInput456=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_456 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode456 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput456 [] raw18_chunk_checked_456
#print axioms raw18_chunk_evidence_456

def raw18ChunkInput462 : List Char := ['O','D','Y','Z','a','A','B','0','1','L','Q','l','m','n','X','O','D','U','J','K','0','1','2','3','4','h','g','f','W','V','O','D','V','U','J','K','0','1','2','C','D','b','c','d','W']
theorem raw18_chunk_checked_462 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode462 raw18ChunkInput462=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_462 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode462 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput462 [] raw18_chunk_checked_462
#print axioms raw18_chunk_evidence_462

def raw18ChunkInput468 : List Char := ['O','D','Y','Z','a','A','B','0','1','L','Q','l','m','n','X','O','D','a','A','B','0','1','2','3','4','h','g','f','Y','Z','O','D','Z','a','A','B','0','1','2','C','D','b','c','d','Y']
theorem raw18_chunk_checked_468 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode468 raw18ChunkInput468=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_468 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode468 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput468 [] raw18_chunk_checked_468
#print axioms raw18_chunk_evidence_468

end FullTurnCertificate
