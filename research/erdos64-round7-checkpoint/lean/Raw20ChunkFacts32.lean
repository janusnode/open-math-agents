import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput834 : List Char := ['C','G','2','1','0','K','J','Q','R','S','v','w','P','7','6','5','4','3','C','G','2','1','0','K','J','Q','R','S','v','w','P','7','6','5','4','3']
theorem raw20_chunk_checked_834 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode834 raw20ChunkInput834=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_834 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode834 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput834 [] raw20_chunk_checked_834
#print axioms raw20_chunk_evidence_834

def raw20ChunkInput837 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','s','r','Z','Y','X','D','C']
theorem raw20_chunk_checked_837 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode837 raw20ChunkInput837=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_837 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode837 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput837 [] raw20_chunk_checked_837
#print axioms raw20_chunk_evidence_837

def raw20ChunkInput839 : List Char := ['C','G','2','1','0','K','J','Q','R','S','v','w','P','7','6','5','4','3']
theorem raw20_chunk_checked_839 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode839 raw20ChunkInput839=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_839 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode839 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput839 [] raw20_chunk_checked_839
#print axioms raw20_chunk_evidence_839

def raw20ChunkInput841 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','s','r','b','c','d','e','3']
theorem raw20_chunk_checked_841 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode841 raw20ChunkInput841=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_841 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode841 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput841 [] raw20_chunk_checked_841
#print axioms raw20_chunk_evidence_841

end FullTurnCertificate
