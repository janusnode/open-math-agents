import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput1650 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_1650 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1650 raw19ChunkInput1650=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1650 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1650 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1650 [] raw19_chunk_checked_1650
#print axioms raw19_chunk_evidence_1650

def raw19ChunkInput1665 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','O','D','r','Z','Y','D','C','2','3','4','5','6','l','p','q','O','D','T','u','Y','D','C','2','3','4','5','6','7','P','S','O','D','r','Z','Y','D','C','2','3','4','5','6','l','p','q','O','D','r','Z','Y','D','C','2','3','4','5','6','l','k','q','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','O','D','T','Z','Y','D','C','2','3','4','5','6','7','P','S','O','D','T','Z','Y','D','C','2','3','4','5','6','7','P','S','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','O','D','T','Z','Y','D','C','2','3','4','5','6','7','P','S','O','D','r','s','Y','D','C','2','3','4','5','6','l','k','q']
theorem raw19_chunk_checked_1665 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1665 raw19ChunkInput1665=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1665 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1665 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1665 [] raw19_chunk_checked_1665
#print axioms raw19_chunk_evidence_1665

def raw19ChunkInput1716 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','O','D','r','Z','Y','D','C','2','3','4','5','6','l','p','q','O','D','C','D','Y','Z','a','u','R','Q','J','K','0','1','2','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','S','T','U','V','W','X','B']
theorem raw19_chunk_checked_1716 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport4
      raw19ChunkPlan4 raw19ChunkNode1716 raw19ChunkInput1716=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1716 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19ChunkNode1716 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1716 [] raw19_chunk_checked_1716
#print axioms raw19_chunk_evidence_1716

def raw19ChunkInput1752 : List Char := []
theorem raw19_chunk_checked_1752 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport3
      raw19ChunkPlan3 raw19ChunkNode1752 raw19ChunkInput1752=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_1752 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport3 raw19ChunkPlan3 raw19ChunkNode1752 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput1752 [] raw19_chunk_checked_1752
#print axioms raw19_chunk_evidence_1752

end FullTurnCertificate
