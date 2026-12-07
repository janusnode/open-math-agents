import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2381 : List Char := ['O','D','N','M','L','1','2','C','D','E','F','v','w','P','O','O','D','N','M','L','1','2','C','D','E','F','v','w','P','O','S','6','s','E','D','X','Y','r','S','4','E','D','X','s','S','4','E','D','X','s','S','4','E','D','X','s']
theorem raw20_chunk_checked_2381 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2381 raw20ChunkInput2381=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2381 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2381 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2381 [] raw20_chunk_checked_2381
#print axioms raw20_chunk_evidence_2381

def raw20ChunkInput2397 : List Char := ['O','D','N','M','L','1','2','C','D','E','F','G','w','P','O','O','D','N','M','L','1','2','C','D','E','F','G','w','P','O','S','6','s','E','D','X','Y','r','S','4','E','D','X','s','S','4','E','D','X','s','S','4','E','D','X','s']
theorem raw20_chunk_checked_2397 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2397 raw20ChunkInput2397=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2397 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2397 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2397 [] raw20_chunk_checked_2397
#print axioms raw20_chunk_evidence_2397

def raw20ChunkInput2413 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','G','F','E','D','C','S','6','F','E','D','X','r','s']
theorem raw20_chunk_checked_2413 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2413 raw20ChunkInput2413=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2413 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2413 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2413 [] raw20_chunk_checked_2413
#print axioms raw20_chunk_evidence_2413

def raw20ChunkInput2424 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','S','6','F','E','D','X','r','s']
theorem raw20_chunk_checked_2424 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2424 raw20ChunkInput2424=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2424 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2424 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2424 [] raw20_chunk_checked_2424
#print axioms raw20_chunk_evidence_2424

end FullTurnCertificate
