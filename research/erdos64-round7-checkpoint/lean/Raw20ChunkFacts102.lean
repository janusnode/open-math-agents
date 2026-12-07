import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1798 : List Char := ['O','D','A','B','0','1','2','C','D','E','F','p','l','8','9','O','D','A','B','0','1','2','C','D','E','F','k','l','8','9']
theorem raw20_chunk_checked_1798 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1798 raw20ChunkInput1798=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1798 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1798 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1798 [] raw20_chunk_checked_1798
#print axioms raw20_chunk_evidence_1798

def raw20ChunkInput1807 : List Char := ['O','D','A','B','0','1','2','C','D','E','F','p','l','8','9','O','D','A','B','0','1','2','C','D','E','F','k','l','8','9']
theorem raw20_chunk_checked_1807 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1807 raw20ChunkInput1807=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1807 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1807 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1807 [] raw20_chunk_checked_1807
#print axioms raw20_chunk_evidence_1807

def raw20ChunkInput1816 : List Char := ['O','D','A','B','0','1','2','C','D','E','F','p','l','8','9','O','D','A','B','0','1','2','C','D','E','F','k','l','8','9','S','4','E','D','X','s','S','4','E','D','X','s','S','4','E','D','X','s','S','4','E','D','X','s','S','6','s','E','D','X','Y','t','S','6','s','E','D','X','Y','t']
theorem raw20_chunk_checked_1816 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1816 raw20ChunkInput1816=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1816 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1816 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1816 [] raw20_chunk_checked_1816
#print axioms raw20_chunk_evidence_1816

def raw20ChunkInput1834 : List Char := ['O','D','O','P','w','v','u','X','D','C','2','1','L','M','N','O','D','O','P','w','v','u','X','D','C','2','1','L','M','N','O','D','O','P','w','v','Y','X','D','C','2','1','L','M','N','O','D','O','P','w','v','Y','X','D','C','2','1','L','M','N']
theorem raw20_chunk_checked_1834 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport2
      raw20ChunkPlan2 raw20ChunkNode1834 raw20ChunkInput1834=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1834 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode1834 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1834 [] raw20_chunk_checked_1834
#print axioms raw20_chunk_evidence_1834

end FullTurnCertificate
