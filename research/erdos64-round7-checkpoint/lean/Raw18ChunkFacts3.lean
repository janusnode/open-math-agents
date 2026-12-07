import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput111 : List Char := ['C','W','0','1','2','3','4','h','g','f','e','d','c','b','D','E','F','G','T','S','R','Q','L','M','t','s','r','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_111 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode111 raw18ChunkInput111=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_111 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode111 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput111 [] raw18_chunk_checked_111
#print axioms raw18_chunk_evidence_111

def raw18ChunkInput115 : List Char := ['C','G','0','1','L','Q','l','m','n','o','Z','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','Z','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','Z','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_115 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode115 raw18ChunkInput115=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_115 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode115 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput115 [] raw18_chunk_checked_115
#print axioms raw18_chunk_evidence_115

def raw18ChunkInput121 : List Char := ['C','G','0','1','L','Q','l','m','n','o','Z','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','Z','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','Z','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_121 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode121 raw18ChunkInput121=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_121 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode121 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput121 [] raw18_chunk_checked_121
#print axioms raw18_chunk_evidence_121

def raw18ChunkInput127 : List Char := ['O','D','Y','Z','a','A','B','0','1','L','M','t','s','r','X','O','D','Z','a','A','B','0','1','2','C','D','b','c','d','Y','O','D','a','A','B','0','1','2','3','4','h','g','f','Y','Z']
theorem raw18_chunk_checked_127 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode127 raw18ChunkInput127=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_127 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode127 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput127 [] raw18_chunk_checked_127
#print axioms raw18_chunk_evidence_127

end FullTurnCertificate
