import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput753 : List Char := []
theorem raw18_chunk_checked_753 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport2
      raw18ChunkPlan2 raw18ChunkNode753 raw18ChunkInput753=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_753 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport2 raw18ChunkPlan2 raw18ChunkNode753 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput753 [] raw18_chunk_checked_753
#print axioms raw18_chunk_evidence_753

def raw18ChunkInput762 : List Char := []
theorem raw18_chunk_checked_762 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport2
      raw18ChunkPlan2 raw18ChunkNode762 raw18ChunkInput762=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_762 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport2 raw18ChunkPlan2 raw18ChunkNode762 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput762 [] raw18_chunk_checked_762
#print axioms raw18_chunk_evidence_762

def raw18ChunkInput765 : List Char := []
theorem raw18_chunk_checked_765 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport1
      raw18ChunkPlan1 raw18ChunkNode765 raw18ChunkInput765=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_765 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport1 raw18ChunkPlan1 raw18ChunkNode765 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput765 [] raw18_chunk_checked_765
#print axioms raw18_chunk_evidence_765

def raw18ChunkInput767 : List Char := []
theorem raw18_chunk_checked_767 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport1
      raw18ChunkPlan1 raw18ChunkNode767 raw18ChunkInput767=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_767 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport1 raw18ChunkPlan1 raw18ChunkNode767 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput767 [] raw18_chunk_checked_767
#print axioms raw18_chunk_evidence_767

end FullTurnCertificate
