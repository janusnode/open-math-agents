import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput1259 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','r','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','q','r','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','q','r','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','q','r','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','q','r','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','q','r','U','V','W','X','B']
theorem raw19_chunk_checked_1259 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1259 raw19ChunkInput1259=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1259 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1259 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1259 [] raw19_chunk_checked_1259
#print axioms raw19_chunk_evidence_1259

def raw19ChunkInput1270 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','S','R','Q','J','K']
theorem raw19_chunk_checked_1270 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1270 raw19ChunkInput1270=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1270 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1270 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1270 [] raw19_chunk_checked_1270
#print axioms raw19_chunk_evidence_1270

def raw19ChunkInput1275 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','v','u','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','V','W','X','B']
theorem raw19_chunk_checked_1275 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1275 raw19ChunkInput1275=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1275 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1275 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1275 [] raw19_chunk_checked_1275
#print axioms raw19_chunk_evidence_1275

def raw19ChunkInput1283 : List Char := ['O','H','U','V','W','X','B','0','1','2','3','4','5','6','l','p','q','r','T','O','H','U','V','W','X','B','0','1','2','3','4','5','6','l','k','q','r','T','O','D','R','Q','J','K','0','1','2','C','D','Y','Z','a','S','O','D','R','Q','J','K','0','1','2','C','D','Y','Z','a','S']
theorem raw19_chunk_checked_1283 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1283 raw19ChunkInput1283=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1283 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1283 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1283 [] raw19_chunk_checked_1283
#print axioms raw19_chunk_evidence_1283

end FullTurnCertificate
