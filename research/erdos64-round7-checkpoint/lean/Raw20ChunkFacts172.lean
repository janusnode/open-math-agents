import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput4016 : List Char := ['S','A','w','6','5','4','3','e','d','t','S','R','S','A','w','6','5','4','3','e','d','t','S','R']
theorem raw20_chunk_checked_4016 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4016 raw20ChunkInput4016=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4016 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4016 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4016 [] raw20_chunk_checked_4016
#print axioms raw20_chunk_evidence_4016

def raw20ChunkInput4019 : List Char := ['O','F','R','S','t','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','F','R','S','t','a','Z','Y','X','D','C','2','3','4','5','6','w']
theorem raw20_chunk_checked_4019 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4019 raw20ChunkInput4019=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4019 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4019 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4019 [] raw20_chunk_checked_4019
#print axioms raw20_chunk_evidence_4019

def raw20ChunkInput4022 : List Char := ['O','D','w','R','S','Z','Y','X','D','C','2','3','4','5','6','O','D','w','R','S','Z','Y','X','D','C','2','3','4','5','6']
theorem raw20_chunk_checked_4022 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4022 raw20ChunkInput4022=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4022 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4022 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4022 [] raw20_chunk_checked_4022
#print axioms raw20_chunk_evidence_4022

def raw20ChunkInput4025 : List Char := ['C','G','2','1','0','B','A','9','8','l','p','q','a','Z','Y','X','D','C','C','G','2','1','0','B','A','9','8','l','k','q','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_4025 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode4025 raw20ChunkInput4025=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_4025 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode4025 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput4025 [] raw20_chunk_checked_4025
#print axioms raw20_chunk_evidence_4025

end FullTurnCertificate
