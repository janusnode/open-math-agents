import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput843 : List Char := ['C','G','2','1','0','K','J','Q','R','S','v','w','P','7','6','5','4','3']
theorem raw20_chunk_checked_843 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode843 raw20ChunkInput843=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_843 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode843 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput843 [] raw20_chunk_checked_843
#print axioms raw20_chunk_evidence_843

def raw20ChunkInput845 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_845 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode845 raw20ChunkInput845=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_845 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode845 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput845 [] raw20_chunk_checked_845
#print axioms raw20_chunk_evidence_845

def raw20ChunkInput847 : List Char := ['O','D','Q','R','S','T','s','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_847 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode847 raw20ChunkInput847=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_847 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode847 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput847 [] raw20_chunk_checked_847
#print axioms raw20_chunk_evidence_847

def raw20ChunkInput849 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_849 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode849 raw20ChunkInput849=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_849 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode849 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput849 [] raw20_chunk_checked_849
#print axioms raw20_chunk_evidence_849

end FullTurnCertificate
