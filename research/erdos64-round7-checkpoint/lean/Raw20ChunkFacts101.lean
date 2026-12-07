import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1738 : List Char := ['C','G','2','1','L','M','N','O','P','w','v','u','t','s','F','E','D','C','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','E','D','C']
theorem raw20_chunk_checked_1738 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1738 raw20ChunkInput1738=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1738 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1738 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1738 [] raw20_chunk_checked_1738
#print axioms raw20_chunk_evidence_1738

def raw20ChunkInput1747 : List Char := ['C','G','2','1','L','M','N','O','P','w','v','u','t','G','F','E','D','C','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','E','D','C']
theorem raw20_chunk_checked_1747 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1747 raw20ChunkInput1747=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1747 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1747 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1747 [] raw20_chunk_checked_1747
#print axioms raw20_chunk_evidence_1747

def raw20ChunkInput1756 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','w','v','u','t','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','t','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','u','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','v','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','R','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','R','S','T','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','R','S','t','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','R','S','t','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','R','S','Y','X','D','C','C','G','2','1','0','B','A','9','8','7','P','w','R','S','Y','X','D','C']
theorem raw20_chunk_checked_1756 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1756 raw20ChunkInput1756=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1756 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1756 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1756 [] raw20_chunk_checked_1756
#print axioms raw20_chunk_evidence_1756

def raw20ChunkInput1789 : List Char := ['C','W','2','1','0','B','A','W','V','f','g','h','i','j','k','l','8','7','P','w','v','u','t','C','D','X','Y','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','E','D','C']
theorem raw20_chunk_checked_1789 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1789 raw20ChunkInput1789=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1789 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1789 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1789 [] raw20_chunk_checked_1789
#print axioms raw20_chunk_evidence_1789

end FullTurnCertificate
