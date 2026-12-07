import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput956 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_956 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode956 raw20ChunkInput956=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_956 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode956 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput956 [] raw20_chunk_checked_956
#print axioms raw20_chunk_evidence_956

def raw20ChunkInput958 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','s','r','b','c','d','e','3']
theorem raw20_chunk_checked_958 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode958 raw20ChunkInput958=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_958 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode958 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput958 [] raw20_chunk_checked_958
#print axioms raw20_chunk_evidence_958

def raw20ChunkInput960 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_960 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode960 raw20ChunkInput960=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_960 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode960 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput960 [] raw20_chunk_checked_960
#print axioms raw20_chunk_evidence_960

def raw20ChunkInput962 : List Char := ['O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_962 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode962 raw20ChunkInput962=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_962 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode962 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput962 [] raw20_chunk_checked_962
#print axioms raw20_chunk_evidence_962

end FullTurnCertificate
