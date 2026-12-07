import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput943 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_943 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode943 raw20ChunkInput943=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_943 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode943 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput943 [] raw20_chunk_checked_943
#print axioms raw20_chunk_evidence_943

def raw20ChunkInput946 : List Char := ['C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3','C','G','2','1','0','B','A','9','8','7','P','Z','a','b','c','d','e','3']
theorem raw20_chunk_checked_946 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode946 raw20ChunkInput946=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_946 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode946 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput946 [] raw20_chunk_checked_946
#print axioms raw20_chunk_evidence_946

def raw20ChunkInput951 : List Char := ['C','G','1','0','B','A','W','V','U','T','S','R','w','P','O','N','M','L','C','G','1','0','B','A','W','V','U','T','S','R','w','P','O','N','M','L']
theorem raw20_chunk_checked_951 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode951 raw20ChunkInput951=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_951 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode951 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput951 [] raw20_chunk_checked_951
#print axioms raw20_chunk_evidence_951

def raw20ChunkInput954 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','s','r','Z','Y','X','D','C']
theorem raw20_chunk_checked_954 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode954 raw20ChunkInput954=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_954 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode954 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput954 [] raw20_chunk_checked_954
#print axioms raw20_chunk_evidence_954

end FullTurnCertificate
