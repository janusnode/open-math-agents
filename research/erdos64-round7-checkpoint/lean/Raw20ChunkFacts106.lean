import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2018 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','t','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','t','E','D','C','S','4','E','D','X','t','S','4','E','D','X','t','S','4','D','X','t','E','S','4','D','X','t','E','S','6','t','u','Y','X','D','E','S','6','t','u','Y','X','D','E']
theorem raw20_chunk_checked_2018 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2018 raw20ChunkInput2018=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2018 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2018 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2018 [] raw20_chunk_checked_2018
#print axioms raw20_chunk_evidence_2018

def raw20ChunkInput2036 : List Char := ['C','G','2','1','L','M','N','O','P','7','8','l','p','q','F','E','D','C','C','G','2','1','L','M','N','O','P','7','8','l','k','q','F','E','D','C','C','G','2','1','L','M','N','O','P','7','8','l','p','q','F','E','D','C','C','G','2','1','L','M','N','O','P','7','8','l','k','q','F','E','D','C']
theorem raw20_chunk_checked_2036 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2036 raw20ChunkInput2036=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2036 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2036 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2036 [] raw20_chunk_checked_2036
#print axioms raw20_chunk_evidence_2036

def raw20ChunkInput2048 : List Char := ['O','F','9','A','B','0','1','2','C','D','E','F','G','q','p','l','8','O','F','9','A','B','0','1','2','C','D','E','F','G','q','k','l','8']
theorem raw20_chunk_checked_2048 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2048 raw20ChunkInput2048=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2048 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2048 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2048 [] raw20_chunk_checked_2048
#print axioms raw20_chunk_evidence_2048

def raw20ChunkInput2057 : List Char := ['O','F','9','A','B','0','1','2','C','D','E','F','G','q','p','l','8','O','F','9','A','B','0','1','2','C','D','E','F','G','q','k','l','8']
theorem raw20_chunk_checked_2057 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2057 raw20ChunkInput2057=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2057 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2057 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2057 [] raw20_chunk_checked_2057
#print axioms raw20_chunk_evidence_2057

end FullTurnCertificate
