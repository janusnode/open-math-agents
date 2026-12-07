import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1979 : List Char := ['O','D','A','B','0','1','2','C','D','E','q','p','l','8','9','O','D','A','B','0','1','2','C','D','E','q','k','l','8','9']
theorem raw20_chunk_checked_1979 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1979 raw20ChunkInput1979=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1979 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1979 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1979 [] raw20_chunk_checked_1979
#print axioms raw20_chunk_evidence_1979

def raw20ChunkInput1988 : List Char := ['O','D','O','P','w','v','u','X','D','C','2','1','L','M','N','O','D','O','P','w','v','u','X','D','C','2','1','L','M','N','O','D','O','P','w','v','Y','X','D','C','2','1','L','M','N','O','D','O','P','w','v','Y','X','D','C','2','1','L','M','N']
theorem raw20_chunk_checked_1988 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1988 raw20ChunkInput1988=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1988 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1988 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1988 [] raw20_chunk_checked_1988
#print axioms raw20_chunk_evidence_1988

def raw20ChunkInput2000 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','F','E','D','C','C','G','2','1','L','M','N','O','P','7','8','l','k','q','F','E','D','C']
theorem raw20_chunk_checked_2000 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2000 raw20ChunkInput2000=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2000 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2000 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2000 [] raw20_chunk_checked_2000
#print axioms raw20_chunk_evidence_2000

def raw20ChunkInput2009 : List Char := ['C','G','2','1','0','K','J','I','H','u','v','w','P','7','6','5','4','3','C','G','2','1','0','K','J','I','H','u','v','w','P','7','6','5','4','3']
theorem raw20_chunk_checked_2009 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2009 raw20ChunkInput2009=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2009 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2009 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2009 [] raw20_chunk_checked_2009
#print axioms raw20_chunk_evidence_2009

end FullTurnCertificate
