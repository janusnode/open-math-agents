import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput350 : List Char := ['C','G','0','1','L','Q','R','m','n','o','p','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','p','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','d','c','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','p','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','O','D','m','R','Q','L','1','2','3','4','h','g','f','e','n','O','D','a','A','B','0','1','2','3','4','h','g','f','Y','Z','C','G','0','1','2','3','4','h','g','f','e','d','c','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_350 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode350 raw18ChunkInput350=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_350 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode350 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput350 [] raw18_chunk_checked_350
#print axioms raw18_chunk_evidence_350

def raw18ChunkInput364 : List Char := ['C','G','0','1','L','Q','R','m','n','o','p','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','d','p','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','c','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','p','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','O','D','m','R','Q','L','1','2','3','4','h','g','f','e','n','O','D','U','J','K','0','1','2','3','4','h','g','f','W','V','C','G','0','1','2','3','4','h','g','f','e','d','c','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_364 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode364 raw18ChunkInput364=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_364 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode364 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput364 [] raw18_chunk_checked_364
#print axioms raw18_chunk_evidence_364

def raw18ChunkInput380 : List Char := ['C','W','0','1','L','M','N','s','r','q','p','o','n','m','l','Q','R','S','T','G','F','E','D','C','2','3','4','5','6','7','8','9','A','B','C','G','1','2','3','4','h','g','f','e','d','p','q','r','s','N','M','L','C','G','1','2','3','4','h','g','f','e','d','c','q','r','s','N','M','L','C','G','1','2','C','D','b','c','d','e','f','p','q','r','s','N','M','L','C','G','1','2','C','D','b','c','d','e','f','g','q','r','s','N','M','L','C','G','4','5','6','7','P','O','N','M','L','Q','l','m','n','f','g','h','C','G','2','3','4','5','6','7','P','O','N','s','r','d','c','b','D','C','C','G','1','2','C','D','b','c','d','e','f','g','q','r','s','N','M','L','O','D','m','l','Q','L','1','2','3','4','h','g','f','e','n','O','D','m','l','Q','L','1','2','3','4','h','g','f','e','n','C','G','1','2','3','4','h','g','f','e','d','c','q','r','s','N','M','L','C','W','0','1','2','3','4','h','g','f','e','d','n','m','l','Q','L','M','N','O','P','7','8','9','A','a','Z','Y','X','W','V','U','J','K','C','W','0','1','2','3','4','h','g','f','e','d','n','m','l','Q','L','M','N','O','P','7','8','9','A','a','Z','Y','X','W','V','U','J','K','C','G','1','2','C','D','b','c','d','e','f','g','o','n','m','l','Q','L','C','G','1','2','C','D','b','c','d','e','f','g','o','n','m','l','Q','L','O','D','m','l','Q','L','1','2','3','4','h','g','f','o','n','C','G','2','3','4','5','6','7','P','O','N','s','r','d','c','b','D','C','C','G','D','E','F','G','T','S','R','Q','l','m','n','o','e','d','c','b','O','D','s','N','M','L','1','2','3','4','h','g','f','e','r','C','G','1','2','3','4','h','g','f','e','d','c','o','n','m','l','Q','L','C','G','1','2','3','4','h','g','f','e','d','c','o','n','m','l','Q','L','C','G','1','2','C','D','b','c','d','e','f','p','o','n','m','l','Q','L','C','G','1','2','3','4','h','g','f','e','d','p','o','n','m','l','Q','L']
theorem raw18_chunk_checked_380 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode380 raw18ChunkInput380=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_380 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode380 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput380 [] raw18_chunk_checked_380
#print axioms raw18_chunk_evidence_380

def raw18ChunkInput406 : List Char := ['C','G','0','1','L','M','N','s','r','q','p','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','O','D','U','J','K','0','1','2','3','4','h','g','f','W','V','C','G','0','1','2','3','4','h','g','f','e','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','W','X','Y','Z','a','A','B','O','D','s','N','M','L','1','2','3','4','h','g','f','e','r','C','G','0','1','2','3','4','h','g','f','e','d','c','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','c','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','p','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','d','p','W','V','U','J','K']
theorem raw18_chunk_checked_406 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode406 raw18ChunkInput406=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_406 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode406 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput406 [] raw18_chunk_checked_406
#print axioms raw18_chunk_evidence_406

end FullTurnCertificate
