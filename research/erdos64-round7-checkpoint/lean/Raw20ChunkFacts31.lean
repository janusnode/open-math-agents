import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput665 : List Char := ['O','D','v','u','Q','J','K','0','1','L','M','N','O','P','w','O','D','v','u','Q','J','K','0','1','L','M','N','O','P','w','O','D','Q','R','r','Z','Y','X','D','C','2','1','0','K','J','O','F','R','r','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','Q','R','r','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A','O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','O','D','0','1','L','M','N','O','P','Z','a','u','Q','J','K','O','D','0','1','L','M','N','O','P','Z','a','u','Q','J','K']
theorem raw20_chunk_checked_665 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode665 raw20ChunkInput665=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_665 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode665 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput665 [] raw20_chunk_checked_665
#print axioms raw20_chunk_evidence_665

def raw20ChunkInput705 : List Char := ['O','D','p','l','8','9','A','B','0','K','J','Q','R','r','q','O','D','k','l','8','9','A','B','0','K','J','Q','R','r','q','O','D','Q','R','r','Z','Y','X','D','C','2','1','0','K','J','O','F','R','r','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','Q','R','r','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A','O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','D','U','T','S','b','a','Z','P','7','8','9','A','W','V','O','D','U','T','S','b','a','Z','P','7','8','9','A','W','V','O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','O','D','U','T','S','u','a','Z','P','7','8','9','A','W','V','O','D','U','T','S','u','a','Z','P','7','8','9','A','W','V','O','D','U','T','S','u','Y','Z','P','7','8','9','A','W','V','O','D','U','T','S','u','Y','Z','P','7','8','9','A','W','V']
theorem raw20_chunk_checked_705 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode705 raw20ChunkInput705=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_705 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode705 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput705 [] raw20_chunk_checked_705
#print axioms raw20_chunk_evidence_705

def raw20ChunkInput763 : List Char := ['C','G','2','1','0','K','J','Q','R','u','v','w','P','7','6','5','4','3','C','G','2','1','0','K','J','Q','R','u','v','w','P','7','6','5','4','3','C','G','2','1','0','K','J','Q','R','u','v','w','P','7','6','5','4','3','C','G','2','1','0','K','J','Q','R','u','v','w','P','7','6','5','4','3','O','D','Q','r','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','O','D','O','P','w','Z','Y','X','D','C','2','1','L','M','N','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_763 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode763 raw20ChunkInput763=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_763 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode763 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput763 [] raw20_chunk_checked_763
#print axioms raw20_chunk_evidence_763

def raw20ChunkInput805 : List Char := ['C','G','2','1','0','K','J','Q','R','S','v','w','P','7','6','5','4','3','C','G','2','1','0','K','J','Q','R','S','v','w','P','7','6','5','4','3','C','G','2','1','0','K','J','Q','R','S','v','w','P','7','6','5','4','3','C','G','2','1','0','K','J','Q','R','S','v','w','P','7','6','5','4','3','O','D','Q','r','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_805 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode805 raw20ChunkInput805=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_805 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode805 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput805 [] raw20_chunk_checked_805
#print axioms raw20_chunk_evidence_805

end FullTurnCertificate
