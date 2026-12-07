import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1067 : List Char := ['O','D','Q','R','S','s','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1067 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1067 raw20ChunkInput1067=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1067 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1067 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1067 [] raw20_chunk_checked_1067
#print axioms raw20_chunk_evidence_1067

def raw20ChunkInput1069 : List Char := ['O','H','S','s','r','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','R']
theorem raw20_chunk_checked_1069 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1069 raw20ChunkInput1069=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1069 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1069 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1069 [] raw20_chunk_checked_1069
#print axioms raw20_chunk_evidence_1069

def raw20ChunkInput1071 : List Char := ['O','H','S','s','c','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','R']
theorem raw20_chunk_checked_1071 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1071 raw20ChunkInput1071=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1071 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1071 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1071 [] raw20_chunk_checked_1071
#print axioms raw20_chunk_evidence_1071

def raw20ChunkInput1073 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_1073 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1073 raw20ChunkInput1073=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1073 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1073 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1073 [] raw20_chunk_checked_1073
#print axioms raw20_chunk_evidence_1073

end FullTurnCertificate
