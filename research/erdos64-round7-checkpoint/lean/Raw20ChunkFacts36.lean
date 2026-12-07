import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput871 : List Char := ['O','F','R','S','T','s','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','T','s','Z','Y','X','D','C','2','1','0','K','J','Q']
theorem raw20_chunk_checked_871 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode871 raw20ChunkInput871=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_871 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode871 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput871 [] raw20_chunk_checked_871
#print axioms raw20_chunk_evidence_871

def raw20ChunkInput874 : List Char := ['O','D','Q','R','S','T','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','T','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_874 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode874 raw20ChunkInput874=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_874 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode874 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput874 [] raw20_chunk_checked_874
#print axioms raw20_chunk_evidence_874

def raw20ChunkInput877 : List Char := ['O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_877 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode877 raw20ChunkInput877=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_877 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode877 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput877 [] raw20_chunk_checked_877
#print axioms raw20_chunk_evidence_877

def raw20ChunkInput880 : List Char := ['O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9']
theorem raw20_chunk_checked_880 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode880 raw20ChunkInput880=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_880 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode880 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput880 [] raw20_chunk_checked_880
#print axioms raw20_chunk_evidence_880

end FullTurnCertificate
