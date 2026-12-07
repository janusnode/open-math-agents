import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput2792 : List Char := ['C','G','0','1','L','M','N','O','P','w','v','E','F','G','H','I','J','K','C','G','0','1','L','M','N','O','P','w','v','E','F','G','H','I','J','K','C','G','0','1','2','C','D','E','F','s','r','U','T','S','R','Q','J','K','C','G','0','1','2','C','D','E','F','s','V','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','U','T','S','R','Q','J','K']
theorem raw19_chunk_checked_2792 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2792 raw19ChunkInput2792=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2792 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2792 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2792 [] raw19_chunk_checked_2792
#print axioms raw19_chunk_evidence_2792

def raw19ChunkInput2812 : List Char := ['O','D','L','1','0','K','J','I','H','v','w','P','O','N','M','O','F','H','I','J','K','0','1','2','3','4','5','6','7','P','w','v']
theorem raw19_chunk_checked_2812 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2812 raw19ChunkInput2812=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2812 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2812 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2812 [] raw19_chunk_checked_2812
#print axioms raw19_chunk_evidence_2812

def raw19ChunkInput2819 : List Char := ['O','D','v','F','E','D','C','2','3','4','5','6','7','P','w','O','D','v','F','E','D','C','2','3','4','5','6','7','P','w']
theorem raw19_chunk_checked_2819 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2819 raw19ChunkInput2819=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2819 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2819 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2819 [] raw19_chunk_checked_2819
#print axioms raw19_chunk_evidence_2819

def raw19ChunkInput2826 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','r','s','H','I','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','s','H','I','J','K']
theorem raw19_chunk_checked_2826 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2826 raw19ChunkInput2826=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2826 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2826 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2826 [] raw19_chunk_checked_2826
#print axioms raw19_chunk_evidence_2826

end FullTurnCertificate
