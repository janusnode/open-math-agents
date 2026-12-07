import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2435 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','s','F','E','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','s','F','E','D','C']
theorem raw20_chunk_checked_2435 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2435 raw20ChunkInput2435=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2435 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2435 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2435 [] raw20_chunk_checked_2435
#print axioms raw20_chunk_evidence_2435

def raw20ChunkInput2444 : List Char := ['O','D','L','1','0','K','J','I','H','v','w','P','O','N','M','O','F','O','N','M','L','1','2','C','D','E','F','G','H','v','w','P']
theorem raw20_chunk_checked_2444 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2444 raw20ChunkInput2444=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2444 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2444 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2444 [] raw20_chunk_checked_2444
#print axioms raw20_chunk_evidence_2444

def raw20ChunkInput2453 : List Char := ['O','D','N','M','L','1','2','C','D','E','F','v','w','P','O','O','D','N','M','L','1','2','C','D','E','F','v','w','P','O']
theorem raw20_chunk_checked_2453 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2453 raw20ChunkInput2453=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2453 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2453 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2453 [] raw20_chunk_checked_2453
#print axioms raw20_chunk_evidence_2453

def raw20ChunkInput2462 : List Char := ['C','G','2','1','L','M','N','O','P','w','v','I','H','G','F','E','D','C','C','G','2','1','L','M','N','O','P','w','v','I','H','G','F','E','D','C','C','G','2','1','0','K','J','I','H','s','r','b','a','Z','Y','X','D','C','C','G','2','1','0','K','J','I','H','s','c','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_2462 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2462 raw20ChunkInput2462=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2462 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2462 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2462 [] raw20_chunk_checked_2462
#print axioms raw20_chunk_evidence_2462

end FullTurnCertificate
