import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput133 : List Char := ['C','G','7','8','9','A','a','Z','Y','X','W','r','s','t','M','N','O','P','C','G','0','1','2','3','4','h','g','f','e','d','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','X','W','V','U','J','K']
theorem raw18_chunk_checked_133 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode133 raw18ChunkInput133=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_133 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode133 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput133 [] raw18_chunk_checked_133
#print axioms raw18_chunk_evidence_133

def raw18ChunkInput139 : List Char := ['C','G','G','H','I','J','U','V','W','X','o','n','m','l','Q','R','S','T','C','G','0','1','2','3','4','h','g','f','e','d','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','X','W','V','U','J','K']
theorem raw18_chunk_checked_139 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode139 raw18ChunkInput139=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_139 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode139 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput139 [] raw18_chunk_checked_139
#print axioms raw18_chunk_evidence_139

def raw18ChunkInput145 : List Char := ['O','D','Y','Z','a','A','B','0','1','L','M','t','s','r','X','O','D','V','U','J','K','0','1','2','C','D','b','c','d','W','O','D','U','J','K','0','1','2','3','4','h','g','f','W','V']
theorem raw18_chunk_checked_145 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode145 raw18ChunkInput145=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_145 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode145 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput145 [] raw18_chunk_checked_145
#print axioms raw18_chunk_evidence_145

def raw18ChunkInput151 : List Char := ['C','G','0','1','L','Q','l','m','n','o','V','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','V','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_151 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode151 raw18ChunkInput151=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_151 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode151 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput151 [] raw18_chunk_checked_151
#print axioms raw18_chunk_evidence_151

end FullTurnCertificate
