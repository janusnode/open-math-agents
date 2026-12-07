import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput689 : List Char := ['O','D','Y','Z','a','A','B','0','1','L','M','N','s','r','X','O','D','Z','a','A','B','0','1','2','C','D','b','c','d','Y','O','D','a','A','B','0','1','2','3','4','h','g','f','Y','Z']
theorem raw18_chunk_checked_689 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode689 raw18ChunkInput689=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_689 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode689 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput689 [] raw18_chunk_checked_689
#print axioms raw18_chunk_evidence_689

def raw18ChunkInput695 : List Char := ['C','G','0','B','A','9','8','7','P','O','N','s','r','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','X','W','V','U','J','K']
theorem raw18_chunk_checked_695 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode695 raw18ChunkInput695=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_695 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode695 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput695 [] raw18_chunk_checked_695
#print axioms raw18_chunk_evidence_695

def raw18ChunkInput701 : List Char := ['C','W','0','1','2','3','4','h','g','f','e','d','c','b','D','E','F','G','T','S','R','Q','L','M','N','s','r','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','X','W','V','U','J','K']
theorem raw18_chunk_checked_701 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode701 raw18ChunkInput701=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_701 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode701 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput701 [] raw18_chunk_checked_701
#print axioms raw18_chunk_evidence_701

def raw18ChunkInput707 : List Char := ['O','D','Y','Z','a','A','B','0','1','L','M','N','s','r','X','O','D','V','U','J','K','0','1','2','C','D','b','c','d','W','O','D','U','J','K','0','1','2','3','4','h','g','f','W','V']
theorem raw18_chunk_checked_707 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode707 raw18ChunkInput707=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_707 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode707 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput707 [] raw18_chunk_checked_707
#print axioms raw18_chunk_evidence_707

end FullTurnCertificate
