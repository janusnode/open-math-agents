import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1936 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','t','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','t','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','t','E','D','C']
theorem raw20_chunk_checked_1936 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1936 raw20ChunkInput1936=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1936 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1936 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1936 [] raw20_chunk_checked_1936
#print axioms raw20_chunk_evidence_1936

def raw20ChunkInput1947 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','F','E','D','C']
theorem raw20_chunk_checked_1947 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1947 raw20ChunkInput1947=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1947 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1947 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1947 [] raw20_chunk_checked_1947
#print axioms raw20_chunk_evidence_1947

def raw20ChunkInput1958 : List Char := ['D','D','C','E','X','q','D','D','C','E','X','q','C','G','0','B','A','9','8','l','p','X','D','E','F','G','H','I','J','K','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','X','D','C']
theorem raw20_chunk_checked_1958 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1958 raw20ChunkInput1958=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1958 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1958 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1958 [] raw20_chunk_checked_1958
#print axioms raw20_chunk_evidence_1958

def raw20ChunkInput1970 : List Char := ['O','D','A','B','0','1','2','C','D','E','q','p','l','8','9','O','D','A','B','0','1','2','C','D','E','q','k','l','8','9']
theorem raw20_chunk_checked_1970 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1970 raw20ChunkInput1970=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1970 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1970 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1970 [] raw20_chunk_checked_1970
#print axioms raw20_chunk_evidence_1970

end FullTurnCertificate
