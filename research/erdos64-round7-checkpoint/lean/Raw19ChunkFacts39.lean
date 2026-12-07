import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput2833 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','G','H','I','J','K','S','6','I','J','Q','r','s','H']
theorem raw19_chunk_checked_2833 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2833 raw19ChunkInput2833=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2833 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2833 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2833 [] raw19_chunk_checked_2833
#print axioms raw19_chunk_evidence_2833

def raw19ChunkInput2847 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','F','G','H','I','J','K','S','6','I','J','Q','r','s','H']
theorem raw19_chunk_checked_2847 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2847 raw19ChunkInput2847=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2847 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2847 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2847 [] raw19_chunk_checked_2847
#print axioms raw19_chunk_evidence_2847

def raw19ChunkInput2858 : List Char := ['O','D','L','1','0','K','J','I','H','v','w','P','O','N','M','O','F','H','I','J','K','0','1','2','3','4','5','6','7','P','w','v','S','6','r','R','Q','J','I','s','S','4','J','Q','s','I','S','4','s','Q','J','I','S','4','J','Q','s','I']
theorem raw19_chunk_checked_2858 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2858 raw19ChunkInput2858=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2858 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2858 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2858 [] raw19_chunk_checked_2858
#print axioms raw19_chunk_evidence_2858

def raw19ChunkInput2878 : List Char := ['O','D','G','F','E','D','C','2','3','4','5','6','7','P','w','O','D','G','F','E','D','C','2','3','4','5','6','7','P','w','S','6','r','R','Q','J','I','s','S','4','J','Q','s','I','S','4','s','Q','J','I','S','4','J','Q','s','I']
theorem raw19_chunk_checked_2878 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2878 raw19ChunkInput2878=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2878 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2878 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2878 [] raw19_chunk_checked_2878
#print axioms raw19_chunk_evidence_2878

end FullTurnCertificate
