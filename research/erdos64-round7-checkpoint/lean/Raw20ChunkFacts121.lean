import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2981 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_2981 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode2981 raw20ChunkInput2981=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2981 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode2981 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2981 [] raw20_chunk_checked_2981
#print axioms raw20_chunk_evidence_2981

def raw20ChunkInput2983 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_2983 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode2983 raw20ChunkInput2983=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2983 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode2983 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2983 [] raw20_chunk_checked_2983
#print axioms raw20_chunk_evidence_2983

def raw20ChunkInput2985 : List Char := ['O','D','w','v','u','t','s','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_2985 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode2985 raw20ChunkInput2985=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2985 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode2985 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2985 [] raw20_chunk_checked_2985
#print axioms raw20_chunk_evidence_2985

def raw20ChunkInput2987 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_2987 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode2987 raw20ChunkInput2987=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2987 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode2987 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2987 [] raw20_chunk_checked_2987
#print axioms raw20_chunk_evidence_2987

end FullTurnCertificate
