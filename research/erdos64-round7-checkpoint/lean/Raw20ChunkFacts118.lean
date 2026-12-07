import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2670 : List Char := ['O','D','N','M','L','1','2','C','D','E','F','G','w','P','O','O','D','N','M','L','1','2','C','D','E','F','G','w','P','O','O','D','A','B','0','1','2','C','D','E','F','g','f','V','W','S','8','t','F','E','D','X','Y','r','s','S','6','F','E','D','X','s','t','S','6','F','E','D','X','s','t','S','6','F','E','D','X','s','t']
theorem raw20_chunk_checked_2670 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2670 raw20ChunkInput2670=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2670 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2670 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2670 [] raw20_chunk_checked_2670
#print axioms raw20_chunk_evidence_2670

def raw20ChunkInput2687 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','S','8','G','F','E','D','X','r','s','t','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C']
theorem raw20_chunk_checked_2687 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2687 raw20ChunkInput2687=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2687 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2687 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2687 [] raw20_chunk_checked_2687
#print axioms raw20_chunk_evidence_2687

def raw20ChunkInput2706 : List Char := ['C','G','2','1','0','K','J','I','H','G','F','w','P','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','F','w','P','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','F','w','P','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','F','w','P','7','6','5','4','3','C','G','2','1','0','K','J','I','H','G','F','w','P','7','6','5','4','3','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_2706 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2706 raw20ChunkInput2706=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2706 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2706 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2706 [] raw20_chunk_checked_2706
#print axioms raw20_chunk_evidence_2706

def raw20ChunkInput2723 : List Char := ['O','D','M','N','O','P','w','G','H','I','J','K','0','1','L','O','D','N','M','L','1','2','C','D','E','F','G','w','P','O','O','D','r','b','a','Z','Y','X','D','E','F','G','H','t','s','O','D','c','b','a','Z','Y','X','D','E','F','G','H','t','s','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','c','b','a','Z','Y','X','D','E','F','G','H','t','s','O','D','c','b','a','Z','Y','X','D','E','F','G','H','t','s','O','D','N','M','L','1','2','C','D','E','F','G','w','P','O','O','D','N','M','L','1','2','C','D','E','F','G','w','P','O','O','D','N','M','L','1','2','C','D','E','F','G','w','P','O','O','D','N','M','L','1','2','C','D','E','F','G','w','P','O','O','D','N','M','L','1','2','C','D','E','F','G','w','P','O','O','D','N','M','L','1','2','C','D','E','F','G','w','P','O']
theorem raw20_chunk_checked_2723 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2723 raw20ChunkInput2723=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2723 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2723 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2723 [] raw20_chunk_checked_2723
#print axioms raw20_chunk_evidence_2723

end FullTurnCertificate
