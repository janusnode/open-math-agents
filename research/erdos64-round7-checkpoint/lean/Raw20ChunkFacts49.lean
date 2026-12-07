import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1018 : List Char := ['O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_1018 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1018 raw20ChunkInput1018=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1018 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1018 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1018 [] raw20_chunk_checked_1018
#print axioms raw20_chunk_evidence_1018

def raw20ChunkInput1021 : List Char := ['C','G','2','1','0','K','J','Q','R','w','P','7','8','l','p','X','D','C','C','G','2','1','0','B','A','W','V','f','g','h','i','j','k','X','D','C']
theorem raw20_chunk_checked_1021 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1021 raw20ChunkInput1021=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1021 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1021 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1021 [] raw20_chunk_checked_1021
#print axioms raw20_chunk_evidence_1021

def raw20ChunkInput1024 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','W','V','U','T','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_1024 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1024 raw20ChunkInput1024=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1024 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1024 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1024 [] raw20_chunk_checked_1024
#print axioms raw20_chunk_evidence_1024

def raw20ChunkInput1027 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','b','a','Z','Y','X','D','C','C','G','2','1','0','B','A','W','V','U','T','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1027 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1027 raw20ChunkInput1027=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1027 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1027 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1027 [] raw20_chunk_checked_1027
#print axioms raw20_chunk_evidence_1027

end FullTurnCertificate
