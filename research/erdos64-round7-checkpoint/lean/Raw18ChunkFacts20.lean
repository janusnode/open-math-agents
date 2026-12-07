import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput667 : List Char := ['C','W','0','1','2','3','4','h','g','f','e','d','c','b','D','E','F','G','T','S','R','Q','L','M','N','s','r','q','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','X','W','V','U','J','K']
theorem raw18_chunk_checked_667 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode667 raw18ChunkInput667=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_667 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode667 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput667 [] raw18_chunk_checked_667
#print axioms raw18_chunk_evidence_667

def raw18ChunkInput673 : List Char := ['C','W','0','1','2','3','4','h','g','f','e','d','c','b','D','E','F','G','T','S','R','Q','L','M','N','s','r','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_673 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode673 raw18ChunkInput673=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_673 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode673 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput673 [] raw18_chunk_checked_673
#print axioms raw18_chunk_evidence_673

def raw18ChunkInput677 : List Char := ['C','G','0','1','L','Q','R','m','n','o','Z','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','Z','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','Z','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_677 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode677 raw18ChunkInput677=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_677 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode677 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput677 [] raw18_chunk_checked_677
#print axioms raw18_chunk_evidence_677

def raw18ChunkInput683 : List Char := ['C','G','0','1','L','Q','R','m','n','o','Z','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','Z','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','Z','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_683 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode683 raw18ChunkInput683=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_683 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode683 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput683 [] raw18_chunk_checked_683
#print axioms raw18_chunk_evidence_683

end FullTurnCertificate
