import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput3400 : List Char := ['C','W','0','1','L','M','N','O','P','7','6','5','4','e','d','f','g','h','i','j','k','l','p','q','r','s','t','u','v','w','8','9','A','B','C','W','0','1','L','M','N','O','P','7','6','l','k','q','r','s','t','u','v','w','8','9','A','B','X','W','V','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','f','g','u','v','w','8','9','A','B','C','G','0','1','2','C','D','Y','Z','q','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','q','k','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','a','t','u','v','w','8','9','A','B','C','G','0','1','2','C','D','Y','Z','a','t','u','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','u','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','u','v','w','8','9','A','B','C','G','1','2','C','D','Y','Z','u','v','w','8','7','P','O','N','M','L','C','G','1','2','C','D','Y','Z','u','v','w','8','7','P','O','N','M','L','C','G','0','B','A','9','8','w','v','Y','D','E','F','G','H','I','J','K','C','G','0','B','A','9','8','w','v','Y','D','E','F','G','H','I','J','K','C','G','0','1','2','3','4','e','d','c','b','u','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','u','v','w','8','9','A','B','O','D','r','Z','Y','D','C','2','3','4','5','6','l','p','q','O','D','v','u','Y','D','C','2','3','4','5','6','7','8','w','O','D','r','Z','Y','D','C','2','3','4','5','6','l','p','q','O','D','r','Z','Y','D','C','2','3','4','5','6','l','k','q','C','G','0','1','2','C','D','Y','r','q','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','r','q','k','l','6','7','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','C','G','0','B','A','9','8','w','v','Y','D','E','F','G','H','I','J','K','C','G','0','B','A','9','8','w','v','Y','D','E','F','G','H','I','J','K','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','O','D','r','s','Y','D','C','2','3','4','5','6','l','k','q','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B']
theorem raw19_chunk_checked_3400 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode3400 raw19ChunkInput3400=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3400 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode3400 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3400 [] raw19_chunk_checked_3400
#print axioms raw19_chunk_evidence_3400

def raw19ChunkInput3460 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','r','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','r','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','r','S','R','Q','J','K','O','D','v','u','Y','D','C','2','3','4','5','6','7','8','w','O','D','r','Z','Y','D','C','2','3','4','5','6','l','T','S','C','G','0','1','2','C','D','Y','r','S','T','l','6','7','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','C','G','0','1','2','C','D','Y','Z','s','r','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','O','D','r','s','Y','D','C','2','3','4','5','6','l','T','S','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B']
theorem raw19_chunk_checked_3460 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode3460 raw19ChunkInput3460=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3460 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode3460 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3460 [] raw19_chunk_checked_3460
#print axioms raw19_chunk_evidence_3460

def raw19ChunkInput3500 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','T','S','R','Q','J','K','C','G','0','1','2','C','D','Y','Z','a','R','S','T','U','V','W','X','B','C','G','0','1','2','C','D','Y','Z','a','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','u','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','C','G','0','1','2','3','4','e','d','c','b','a','Z','s','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','s','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B']
theorem raw19_chunk_checked_3500 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode3500 raw19ChunkInput3500=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3500 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode3500 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3500 [] raw19_chunk_checked_3500
#print axioms raw19_chunk_evidence_3500

def raw19ChunkInput3524 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','r','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','r','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','r','U','V','W','X','B','O','D','v','u','Y','D','C','2','3','4','5','6','7','8','w','O','D','r','Z','Y','D','C','2','3','4','5','6','l','T','U','C','G','0','1','2','C','D','Y','r','U','T','l','6','7','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','O','D','v','Z','Y','D','C','2','3','4','5','6','7','8','w','C','G','0','1','2','C','D','Y','Z','s','r','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','v','w','8','9','A','B','O','D','r','s','Y','D','C','2','3','4','5','6','l','T','U','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','w','8','9','A','B']
theorem raw19_chunk_checked_3524 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode3524 raw19ChunkInput3524=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3524 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode3524 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3524 [] raw19_chunk_checked_3524
#print axioms raw19_chunk_evidence_3524

end FullTurnCertificate
