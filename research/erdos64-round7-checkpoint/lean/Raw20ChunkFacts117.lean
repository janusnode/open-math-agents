import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput2546 : List Char := ['C','G','2','1','0','K','J','Q','r','q','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','Q','r','q','k','l','8','7','6','5','4','3','C','G','2','1','0','K','J','Q','r','Z','a','l','8','7','6','5','4','3','C','G','2','1','0','K','J','Q','r','b','a','l','8','7','6','5','4','3','O','D','Q','r','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','p','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','p','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','l','k','Z','a','b','c','d','e','3','C','G','2','1','0','K','J','Q','R','q','p','l','8','7','6','5','4','3','C','G','2','1','0','K','J','Q','R','q','k','l','8','7','6','5','4','3','C','G','2','1','0','B','A','W','V','U','T','S','R','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','S','R','b','c','d','e','3','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','l','Y','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_2546 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2546 raw20ChunkInput2546=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2546 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2546 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2546 [] raw20_chunk_checked_2546
#print axioms raw20_chunk_evidence_2546

def raw20ChunkInput2585 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','O','D','Q','r','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C','O','D','Q','R','a','Z','Y','X','D','C','2','1','0','K','J','C','G','2','1','0','B','A','9','8','7','P','w','H','G','F','E','D','C']
theorem raw20_chunk_checked_2585 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2585 raw20ChunkInput2585=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2585 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2585 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2585 [] raw20_chunk_checked_2585
#print axioms raw20_chunk_evidence_2585

def raw20ChunkInput2624 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','s','t','E','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','s','t','E','D','C','C','G','2','1','0','B','A','9','8','l','k','j','i','h','g','E','D','C','S','8','s','t','E','D','X','Y','Z','r','S','6','t','E','D','X','Y','s','S','6','t','E','D','X','Y','s','S','6','t','E','D','X','Y','s','S','4','E','D','X','t','S','4','E','D','X','t','S','4','E','D','X','t','S','4','E','D','X','t']
theorem raw20_chunk_checked_2624 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2624 raw20ChunkInput2624=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2624 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2624 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2624 [] raw20_chunk_checked_2624
#print axioms raw20_chunk_evidence_2624

def raw20ChunkInput2647 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','r','s','t','E','D','C','C','G','2','1','0','B','A','9','8','l','k','q','r','s','t','E','D','C','C','G','2','1','0','B','A','9','8','l','k','j','i','h','g','E','D','C','S','8','s','t','E','D','X','Y','Z','r','S','6','t','E','D','X','Y','s','S','6','t','E','D','X','Y','s','S','6','t','E','D','X','Y','s','S','4','E','D','X','t','S','4','E','D','X','t','S','4','E','D','X','t','S','4','E','D','X','t']
theorem raw20_chunk_checked_2647 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode2647 raw20ChunkInput2647=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_2647 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2647 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput2647 [] raw20_chunk_checked_2647
#print axioms raw20_chunk_evidence_2647

end FullTurnCertificate
