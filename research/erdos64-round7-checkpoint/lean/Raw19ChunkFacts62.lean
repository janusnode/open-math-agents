import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput4875 : List Char := ['O','D','v','u','E','D','C','2','3','4','5','6','7','8','w','O','D','v','u','E','D','C','2','3','4','5','6','7','8','w']
theorem raw19_chunk_checked_4875 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4875 raw19ChunkInput4875=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4875 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4875 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4875 [] raw19_chunk_checked_4875
#print axioms raw19_chunk_evidence_4875

def raw19ChunkInput4882 : List Char := ['C','G','0','1','2','3','4','5','6','7','8','w','v','u','t','I','J','K','C','G','0','1','2','3','4','5','6','7','8','w','v','u','t','I','J','K']
theorem raw19_chunk_checked_4882 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4882 raw19ChunkInput4882=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4882 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4882 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4882 [] raw19_chunk_checked_4882
#print axioms raw19_chunk_evidence_4882

def raw19ChunkInput4889 : List Char := ['C','G','0','1','2','C','D','E','F','G','t','u','v','w','8','9','A','B','C','G','0','1','2','C','D','E','F','G','t','u','v','w','8','9','A','B']
theorem raw19_chunk_checked_4889 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4889 raw19ChunkInput4889=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4889 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4889 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4889 [] raw19_chunk_checked_4889
#print axioms raw19_chunk_evidence_4889

def raw19ChunkInput4896 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','l','p','q','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','l','k','q','H','I','J','K']
theorem raw19_chunk_checked_4896 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode4896 raw19ChunkInput4896=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_4896 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode4896 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput4896 [] raw19_chunk_checked_4896
#print axioms raw19_chunk_evidence_4896

end FullTurnCertificate
