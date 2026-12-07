import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput3142 : List Char := ['C','G','2','1','0','K','J','Q','R','S','t','u','v','w','6','5','4','3','C','G','2','1','0','K','J','Q','R','S','t','u','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','b','c','d','e','3','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','6','w','v','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','6','w','v','Z','Y','X','D','C']
theorem raw20_chunk_checked_3142 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode3142 raw20ChunkInput3142=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3142 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3142 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3142 [] raw20_chunk_checked_3142
#print axioms raw20_chunk_evidence_3142

def raw20ChunkInput3161 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','u','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','u','v','w','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','b','c','d','e','3','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_3161 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode3161 raw20ChunkInput3161=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3161 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3161 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3161 [] raw20_chunk_checked_3161
#print axioms raw20_chunk_evidence_3161

def raw20ChunkInput3174 : List Char := ['C','G','1','0','K','J','Q','R','u','v','w','6','7','P','O','N','M','L','C','G','1','0','K','J','Q','R','u','v','w','6','7','P','O','N','M','L','C','G','2','1','0','B','A','W','V','U','T','S','r','Z','Y','X','D','C','C','G','2','1','0','K','J','Q','R','S','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','W','V','U','T','S','r','b','c','d','e','3','C','G','2','1','0','K','J','Q','R','S','c','b','a','Z','Y','X','D','C','O','D','Q','R','S','r','Y','X','D','C','2','1','0','K','J','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','K','J','Q','R','S','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','X','D','C']
theorem raw20_chunk_checked_3174 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode3174 raw20ChunkInput3174=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3174 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3174 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3174 [] raw20_chunk_checked_3174
#print axioms raw20_chunk_evidence_3174

def raw20ChunkInput3223 : List Char := ['C','G','2','3','4','5','6','w','v','Q','J','I','H','G','F','E','D','C','C','G','2','3','4','5','6','w','v','Q','J','I','H','G','F','E','D','C','C','G','2','1','0','B','A','W','V','U','T','S','r','Z','Y','X','D','C','C','G','2','1','0','K','J','Q','R','S','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','W','V','U','T','S','r','b','c','d','e','3','C','G','2','1','0','K','J','Q','R','S','c','b','a','Z','Y','X','D','C','O','D','Q','R','S','r','Y','X','D','C','2','1','0','K','J','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','K','J','Q','R','S','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','X','D','C']
theorem raw20_chunk_checked_3223 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode3223 raw20ChunkInput3223=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_3223 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3223 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput3223 [] raw20_chunk_checked_3223
#print axioms raw20_chunk_evidence_3223

end FullTurnCertificate
