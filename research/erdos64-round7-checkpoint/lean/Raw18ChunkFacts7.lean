import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput258 : List Char := ['C','G','0','B','A','a','Z','Y','n','m','R','S','T','G','H','I','J','K','C','G','0','1','2','C','D','b','c','d','e','f','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','X','W','V','U','J','K']
theorem raw18_chunk_checked_258 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode258 raw18ChunkInput258=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_258 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode258 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput258 [] raw18_chunk_checked_258
#print axioms raw18_chunk_evidence_258

def raw18ChunkInput264 : List Char := ['C','G','0','B','A','a','Z','Y','n','m','R','S','T','G','H','I','J','K']
theorem raw18_chunk_checked_264 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode264 raw18ChunkInput264=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_264 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode264 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput264 [] raw18_chunk_checked_264
#print axioms raw18_chunk_evidence_264

def raw18ChunkInput268 : List Char := ['C','G','0','1','L','M','t','s','r','q','Z','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','Z','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','Z','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_268 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode268 raw18ChunkInput268=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_268 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode268 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput268 [] raw18_chunk_checked_268
#print axioms raw18_chunk_evidence_268

def raw18ChunkInput274 : List Char := ['O','D','Y','Z','a','A','B','0','1','L','Q','R','m','n','X','O','D','U','J','K','0','1','2','3','4','h','g','f','W','V','O','D','V','U','J','K','0','1','2','C','D','b','c','d','W']
theorem raw18_chunk_checked_274 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode274 raw18ChunkInput274=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_274 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode274 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput274 [] raw18_chunk_checked_274
#print axioms raw18_chunk_evidence_274

end FullTurnCertificate
