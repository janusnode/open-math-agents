import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput168 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','T','S','R','Q','J','K','C','G','0','1','2','C','D','Y','Z','a','V','U','T','S','R','Q','J','K','C','G','0','1','2','C','D','Y','Z','a','V','U','T','S','R','Q','J','K','C','G','0','1','2','C','D','Y','Z','a','V','U','T','S','R','Q','J','K','C','G','0','1','2','C','D','Y','Z','a','v','w','P','7','8','9','A','B','C','G','0','1','L','M','N','O','P','7','6','l','T','S','R','Q','J','K','O','D','v','Z','Y','D','C','2','3','4','5','6','7','P','w','C','G','0','1','2','3','4','e','d','c','b','a','Z','s','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','Z','s','V','W','X','B','C','G','0','1','2','3','4','e','d','c','b','a','t','s','V','W','X','B','C','G','0','1','2','C','D','Y','t','s','V','U','T','S','R','Q','J','K']
theorem raw19_chunk_checked_168 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode168 raw19ChunkInput168=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_168 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode168 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput168 [] raw19_chunk_checked_168
#print axioms raw19_chunk_evidence_168

def raw19ChunkInput192 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R']
theorem raw19_chunk_checked_192 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode192 raw19ChunkInput192=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_192 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode192 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput192 [] raw19_chunk_checked_192
#print axioms raw19_chunk_evidence_192

def raw19ChunkInput222 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','s','O','D','Q','J','K','0','1','2','3','4','e','d','c','b','s','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R']
theorem raw19_chunk_checked_222 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode222 raw19ChunkInput222=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_222 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode222 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput222 [] raw19_chunk_checked_222
#print axioms raw19_chunk_evidence_222

def raw19ChunkInput234 : List Char := ['O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R']
theorem raw19_chunk_checked_234 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode234 raw19ChunkInput234=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_234 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode234 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput234 [] raw19_chunk_checked_234
#print axioms raw19_chunk_evidence_234

end FullTurnCertificate
