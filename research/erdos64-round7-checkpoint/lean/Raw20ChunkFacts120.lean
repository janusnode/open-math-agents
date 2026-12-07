import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2971 : List Char := ['C','W','2','1','L','M','N','O','P','7','8','9','A','W','V','f','g','h','i','j','k','l','p','q','r','s','t','u','v','w','6','5','4','3','C','W','2','1','L','M','N','O','P','7','8','l','k','q','r','s','t','u','v','w','6','5','4','3','e','d','c','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','f','g','u','v','w','6','5','4','3']
theorem raw20_chunk_checked_2971 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode2971 raw20ChunkInput2971=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2971 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode2971 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2971 [] raw20_chunk_checked_2971
#print axioms raw20_chunk_evidence_2971

def raw20ChunkInput2975 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_2975 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode2975 raw20ChunkInput2975=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2975 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode2975 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2975 [] raw20_chunk_checked_2975
#print axioms raw20_chunk_evidence_2975

def raw20ChunkInput2977 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_2977 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode2977 raw20ChunkInput2977=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2977 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode2977 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2977 [] raw20_chunk_checked_2977
#print axioms raw20_chunk_evidence_2977

def raw20ChunkInput2979 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_2979 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode2979 raw20ChunkInput2979=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2979 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode2979 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2979 [] raw20_chunk_checked_2979
#print axioms raw20_chunk_evidence_2979

end FullTurnCertificate
