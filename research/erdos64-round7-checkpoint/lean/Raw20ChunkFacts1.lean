import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput34 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_34 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode34 raw20ChunkInput34=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_34 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode34 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput34 [] raw20_chunk_checked_34
#print axioms raw20_chunk_evidence_34

def raw20ChunkInput36 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_36 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode36 raw20ChunkInput36=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_36 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode36 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput36 [] raw20_chunk_checked_36
#print axioms raw20_chunk_evidence_36

def raw20ChunkInput38 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_38 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode38 raw20ChunkInput38=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_38 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode38 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput38 [] raw20_chunk_checked_38
#print axioms raw20_chunk_evidence_38

def raw20ChunkInput40 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_40 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode40 raw20ChunkInput40=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_40 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode40 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput40 [] raw20_chunk_checked_40
#print axioms raw20_chunk_evidence_40

end FullTurnCertificate
