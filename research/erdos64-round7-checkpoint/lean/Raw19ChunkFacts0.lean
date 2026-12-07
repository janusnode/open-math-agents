import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4 : List Char := ['C','W','0','1','2','3','4','5','6','l','p','q','r','s','t','u','v','w','P','7','8','9','A','B','X','W','V','U','T','S','R','Q','J','K','C','W','0','1','2','3','4','5','6','l','k','q','r','s','t','u','v','w','P','7','8','9','A','B','X','W','V','U','T','S','R','Q','J','K','C','G','1','2','3','4','e','d','f','g','u','v','w','P','O','N','M','L','C','G','0','1','2','C','D','Y','Z','q','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','q','k','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','q','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','q','k','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','q','p','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','q','k','l','6','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','u','v','w','P','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','u','v','w','P','7','8','9','A','B','C','W','0','1','2','3','4','5','6','l','p','q','r','a','Z','Y','v','w','P','7','8','9','A','B','X','W','V','U','T','S','R','Q','J','K','C','W','0','1','2','3','4','5','6','l','k','q','r','a','Z','Y','v','w','P','7','8','9','A','B','X','W','V','U','T','S','R','Q','J','K','C','G','1','2','3','4','e','d','c','b','u','v','w','P','O','N','M','L','C','G','1','2','3','4','e','d','c','b','u','v','w','P','O','N','M','L','O','D','r','Z','Y','D','C','2','3','4','5','6','l','p','q','O','D','v','u','Y','D','C','2','3','4','5','6','7','P','w','O','D','r','Z','Y','D','C','2','3','4','5','6','l','p','q','O','D','r','Z','Y','D','C','2','3','4','5','6','l','k','q','C','G','0','1','2','C','D','Y','Z','u','v','w','P','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','u','v','w','P','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','a','v','w','P','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','a','v','w','P','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','a','v','w','P','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','a','v','w','P','7','8','9','A','B','C','G','1','2','3','4','e','d','c','b','a','Z','w','P','O','N','M','L','C','G','1','2','3','4','e','d','c','b','a','Z','w','P','O','N','M','L','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','C','G','Z','a','b','c','d','f','g','h','i','j','k','l','p','q','r','s','C','W','0','1','2','3','4','5','6','l','k','q','r','s','Z','Y','v','w','P','7','8','9','A','B','X','W','V','U','T','S','R','Q','J','K','C','G','0','1','2','C','D','Y','Z','a','v','w','P','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','a','v','w','P','7','8','9','A','B','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','r','s','Y','D','C','2','3','4','5','6','l','k','q','C','G','1','2','3','4','e','d','c','b','a','Z','w','P','O','N','M','L','C','G','1','2','3','4','e','d','c','b','a','Z','w','P','O','N','M','L','C','G','1','2','3','4','e','d','c','b','a','Z','w','P','O','N','M','L','C','G','1','2','3','4','e','d','c','b','a','Z','w','P','O','N','M','L']
theorem raw19_chunk_checked_4 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode4 raw19ChunkInput4=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode4 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4 [] raw19_chunk_checked_4
#print axioms raw19_chunk_evidence_4

def raw19ChunkInput64 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','r','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','r','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','r','S','R','Q','J','K','O','D','v','u','Y','D','C','2','3','4','5','6','7','P','w','O','D','r','Z','Y','D','C','2','3','4','5','6','l','T','S','C','G','0','1','2','C','D','Y','Z','u','v','w','P','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','a','v','w','P','7','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','s','r','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','s','r','S','R','Q','J','K','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','C','G','0','1','2','C','D','Y','Z','s','r','S','T','U','V','W','X','B','C','G','0','1','2','C','D','Y','Z','a','v','w','P','7','8','9','A','B','O','D','r','s','Y','D','C','2','3','4','5','6','l','T','S','C','G','0','1','2','C','D','Y','Z','a','t','s','r','S','R','Q','J','K','C','G','0','1','2','C','D','Y','t','s','r','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_64 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode64 raw19ChunkInput64=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_64 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode64 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput64 [] raw19_chunk_checked_64
#print axioms raw19_chunk_evidence_64

def raw19ChunkInput104 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','T','S','R','Q','J','K','C','G','0','1','2','C','D','Y','Z','a','R','S','T','U','V','W','X','B','C','G','0','1','2','C','D','Y','Z','a','R','S','T','U','V','W','X','B','C','G','0','1','2','C','D','Y','Z','a','R','S','T','U','V','W','X','B','C','G','0','1','2','C','D','Y','Z','a','v','w','P','7','8','9','A','B','C','G','0','1','L','M','N','O','P','7','6','l','T','S','R','Q','J','K','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','C','G','0','1','2','3','4','e','d','c','b','a','Z','s','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','s','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','t','s','R','Q','J','K','C','G','0','1','2','C','D','Y','t','s','R','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_104 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode104 raw19ChunkInput104=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_104 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode104 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput104 [] raw19_chunk_checked_104
#print axioms raw19_chunk_evidence_104

def raw19ChunkInput128 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','r','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','r','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','r','U','V','W','X','B','O','D','v','u','Y','D','C','2','3','4','5','6','7','P','w','O','D','r','Z','Y','D','C','2','3','4','5','6','l','T','U','C','G','0','1','2','C','D','Y','Z','u','v','w','P','7','8','9','A','B','C','G','0','1','2','C','D','Y','Z','a','v','w','P','7','8','9','A','B','C','G','0','1','2','3','4','e','d','c','b','s','r','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','s','r','U','V','W','X','B','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','C','G','0','1','2','C','D','Y','Z','s','r','U','T','S','R','Q','J','K','C','G','0','1','2','C','D','Y','Z','a','v','w','P','7','8','9','A','B','O','D','r','s','Y','D','C','2','3','4','5','6','l','T','U','C','G','0','1','2','C','D','Y','Z','a','t','s','r','U','V','W','X','B','C','G','0','1','2','C','D','Y','t','s','r','U','T','S','R','Q','J','K']
theorem raw19_chunk_checked_128 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode128 raw19ChunkInput128=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_128 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode128 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput128 [] raw19_chunk_checked_128
#print axioms raw19_chunk_evidence_128

end FullTurnCertificate
