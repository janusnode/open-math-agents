import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput299 : List Char := ['C','G','2','1','0','K','J','Q','R','q','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','Q','R','q','k','l','8','7','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','b','c','d','e','3','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','v','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','Z','Y','X','D','C','C','G','2','1','0','K','J','Q','a','Z','Y','w','P','7','6','5','4','3','C','G','2','1','0','K','J','Q','a','Z','Y','w','P','7','6','5','4','3','C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','v','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','C','G','2','1','0','K','J','Q','R','q','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','Q','R','q','k','l','8','7','6','5','4','3','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_299 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode299 raw20ChunkInput299=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_299 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode299 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput299 [] raw20_chunk_checked_299
#print axioms raw20_chunk_evidence_299

def raw20ChunkInput344 : List Char := ['C','G','2','1','0','K','J','Q','R','q','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','Q','R','q','k','l','8','7','6','5','4','3']
theorem raw20_chunk_checked_344 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode344 raw20ChunkInput344=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_344 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode344 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput344 [] raw20_chunk_checked_344
#print axioms raw20_chunk_evidence_344

def raw20ChunkInput347 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C']
theorem raw20_chunk_checked_347 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode347 raw20ChunkInput347=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_347 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode347 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput347 [] raw20_chunk_checked_347
#print axioms raw20_chunk_evidence_347

def raw20ChunkInput349 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','R','b','c','d','e','3']
theorem raw20_chunk_checked_349 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode349 raw20ChunkInput349=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_349 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode349 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput349 [] raw20_chunk_checked_349
#print axioms raw20_chunk_evidence_349

end FullTurnCertificate
