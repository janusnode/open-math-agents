import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput899 : List Char := ['C','G','0','1','L','M','N','O','P','w','v','u','t','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','S','T','U','V','W','X','B','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','Z','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','t','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','t','S','R','Q','J','K','C','G','0','1','2','C','D','Y','Z','w','P','7','6','l','p','Q','J','K','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','Q','J','K']
theorem raw19_chunk_checked_899 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode899 raw19ChunkInput899=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_899 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode899 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput899 [] raw19_chunk_checked_899
#print axioms raw19_chunk_evidence_899

def raw19ChunkInput925 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','p','q','V','W','X','B','C','G','0','1','L','M','N','O','P','7','6','l','k','q','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','U','T','S','R','Q','J','K','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','C','G','0','1','2','3','4','e','d','c','b','a','Z','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','t','U','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','t','U','V','W','X','B','C','G','0','1','L','M','N','O','P','7','6','l','p','q','V','W','X','B','C','G','0','1','L','M','N','O','P','7','6','l','k','q','V','W','X','B']
theorem raw19_chunk_checked_925 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode925 raw19ChunkInput925=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_925 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode925 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput925 [] raw19_chunk_checked_925
#print axioms raw19_chunk_evidence_925

def raw19ChunkInput951 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','p','q','V','W','X','B','C','G','0','1','L','M','N','O','P','7','6','l','k','q','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','T','S','R','Q','J','K','C','G','0','1','2','3','4','e','d','c','b','a','T','S','R','Q','J','K','C','G','0','1','L','M','N','O','P','7','6','l','p','q','V','W','X','B','C','G','0','1','L','M','N','O','P','7','6','l','k','q','V','W','X','B']
theorem raw19_chunk_checked_951 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode951 raw19ChunkInput951=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_951 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode951 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput951 [] raw19_chunk_checked_951
#print axioms raw19_chunk_evidence_951

def raw19ChunkInput962 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','t','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','u','t','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','a','b','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','a','b','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','b','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','b','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','t','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','t','W','X','B']
theorem raw19_chunk_checked_962 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode962 raw19ChunkInput962=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_962 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode962 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput962 [] raw19_chunk_checked_962
#print axioms raw19_chunk_evidence_962

end FullTurnCertificate
