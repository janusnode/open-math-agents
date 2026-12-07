import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput2699 : List Char := ['O','D','r','s','E','D','C','2','3','4','5','6','l','p','q','O','D','r','s','E','D','C','2','3','4','5','6','l','k','q','O','D','r','s','E','D','C','2','3','4','5','6','l','T','U','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','3','2','C','D','E','s','U','T','p','l','6','5','4','O','D','U','s','E','D','C','2','3','4','5','6','l','k','T']
theorem raw19_chunk_checked_2699 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2699 raw19ChunkInput2699=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2699 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2699 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2699 [] raw19_chunk_checked_2699
#print axioms raw19_chunk_evidence_2699

def raw19ChunkInput2723 : List Char := ['O','D','r','s','E','D','C','2','3','4','5','6','l','p','q','O','D','r','s','E','D','C','2','3','4','5','6','l','k','q','O','D','r','s','E','D','C','2','3','4','5','6','l','T','U','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','Q','J','K','0','1','2','3','4','5','6','l','S','R','O','D','3','2','C','D','E','s','U','T','p','l','6','5','4','O','D','U','s','E','D','C','2','3','4','5','6','l','k','T']
theorem raw19_chunk_checked_2723 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2723 raw19ChunkInput2723=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2723 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2723 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2723 [] raw19_chunk_checked_2723
#print axioms raw19_chunk_evidence_2723

def raw19ChunkInput2747 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','G','H','I','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','G','H','I','J','K']
theorem raw19_chunk_checked_2747 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2747 raw19ChunkInput2747=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2747 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2747 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2747 [] raw19_chunk_checked_2747
#print axioms raw19_chunk_evidence_2747

def raw19ChunkInput2772 : List Char := ['C','G','0','1','2','C','D','E','F','G','H','w','P','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','w','P','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','w','P','7','8','9','A','B','C','G','0','1','2','C','D','E','F','G','H','w','P','7','8','9','A','B','C','G','0','1','2','3','4','5','6','l','p','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','U','T','S','R','Q','J','K']
theorem raw19_chunk_checked_2772 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2772 raw19ChunkInput2772=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2772 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2772 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2772 [] raw19_chunk_checked_2772
#print axioms raw19_chunk_evidence_2772

end FullTurnCertificate
