import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput2365 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','t','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','t','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','t','I','J','K']
theorem raw19_chunk_checked_2365 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2365 raw19ChunkInput2365=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2365 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2365 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2365 [] raw19_chunk_checked_2365
#print axioms raw19_chunk_evidence_2365

def raw19ChunkInput2379 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','H','I','J','K']
theorem raw19_chunk_checked_2379 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2379 raw19ChunkInput2379=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2379 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2379 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2379 [] raw19_chunk_checked_2379
#print axioms raw19_chunk_evidence_2379

def raw19ChunkInput2393 : List Char := ['C','G','0','1','2','C','D','E','F','u','v','w','P','7','8','9','A','B','C','G','0','1','2','C','D','E','F','u','v','w','P','7','8','9','A','B','C','G','0','1','2','C','D','E','F','u','v','w','P','7','8','9','A','B']
theorem raw19_chunk_checked_2393 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2393 raw19ChunkInput2393=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2393 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2393 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2393 [] raw19_chunk_checked_2393
#print axioms raw19_chunk_evidence_2393

def raw19ChunkInput2407 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','G','H','I','J','K']
theorem raw19_chunk_checked_2407 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2407 raw19ChunkInput2407=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2407 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2407 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2407 [] raw19_chunk_checked_2407
#print axioms raw19_chunk_evidence_2407

end FullTurnCertificate
