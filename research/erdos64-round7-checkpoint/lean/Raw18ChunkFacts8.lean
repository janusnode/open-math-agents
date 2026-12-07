import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput280 : List Char := ['O','D','Y','Z','a','A','B','0','1','L','Q','R','m','n','X','O','D','a','A','B','0','1','2','3','4','h','g','f','Y','Z','O','D','Z','a','A','B','0','1','2','C','D','b','c','d','Y']
theorem raw18_chunk_checked_280 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode280 raw18ChunkInput280=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_280 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode280 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput280 [] raw18_chunk_checked_280
#print axioms raw18_chunk_evidence_280

def raw18ChunkInput286 : List Char := ['C','G','0','1','L','M','t','s','r','q','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','V','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','V','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_286 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode286 raw18ChunkInput286=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_286 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode286 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput286 [] raw18_chunk_checked_286
#print axioms raw18_chunk_evidence_286

def raw18ChunkInput292 : List Char := ['C','G','7','8','9','A','a','Z','Y','X','q','r','s','t','M','N','O','P','C','G','0','1','2','C','D','b','c','d','e','f','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','X','W','V','U','J','K']
theorem raw18_chunk_checked_292 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode292 raw18ChunkInput292=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_292 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode292 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput292 [] raw18_chunk_checked_292
#print axioms raw18_chunk_evidence_292

def raw18ChunkInput298 : List Char := ['C','W','0','1','2','3','4','h','g','f','e','d','c','b','D','E','F','G','T','S','R','Q','L','M','t','s','r','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_298 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode298 raw18ChunkInput298=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_298 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode298 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput298 [] raw18_chunk_checked_298
#print axioms raw18_chunk_evidence_298

end FullTurnCertificate
