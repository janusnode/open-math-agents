import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput1291 : List Char := ['O','F','R','Q','J','K','0','1','2','3','4','5','6','7','P','w','v','O','D','M','N','O','P','w','v','R','Q','J','K','0','1','L']
theorem raw19_chunk_checked_1291 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1291 raw19ChunkInput1291=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1291 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1291 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1291 [] raw19_chunk_checked_1291
#print axioms raw19_chunk_evidence_1291

def raw19ChunkInput1296 : List Char := ['O','H','U','V','W','X','B','0','1','2','3','4','5','6','7','P','w','v','u','O','H','U','V','W','X','B','0','1','2','3','4','5','6','7','P','w','v','u','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U','O','D','V','W','X','B','0','1','2','C','D','Y','Z','a','U']
theorem raw19_chunk_checked_1296 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1296 raw19ChunkInput1296=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1296 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1296 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1296 [] raw19_chunk_checked_1296
#print axioms raw19_chunk_evidence_1296

def raw19ChunkInput1304 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','R','Q','J','K']
theorem raw19_chunk_checked_1304 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1304 raw19ChunkInput1304=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1304 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1304 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1304 [] raw19_chunk_checked_1304
#print axioms raw19_chunk_evidence_1304

def raw19ChunkInput1312 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','r','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','S','R','Q','J','K']
theorem raw19_chunk_checked_1312 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1312 raw19ChunkInput1312=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1312 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1312 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1312 [] raw19_chunk_checked_1312
#print axioms raw19_chunk_evidence_1312

end FullTurnCertificate
