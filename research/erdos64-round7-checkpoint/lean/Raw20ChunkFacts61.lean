import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1153 : List Char := ['O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','R','S','Z','Y','X','D','C','2','1','0','K','J']
theorem raw20_chunk_checked_1153 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1153 raw20ChunkInput1153=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1153 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1153 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1153 [] raw20_chunk_checked_1153
#print axioms raw20_chunk_evidence_1153

def raw20ChunkInput1156 : List Char := ['O','D','9','8','l','p','q','X','D','C','2','1','0','B','A','O','D','9','8','l','k','q','X','D','C','2','1','0','B','A']
theorem raw20_chunk_checked_1156 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1156 raw20ChunkInput1156=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1156 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1156 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1156 [] raw20_chunk_checked_1156
#print axioms raw20_chunk_evidence_1156

def raw20ChunkInput1159 : List Char := ['O','D','0','1','L','M','N','O','P','Z','a','R','Q','J','K','O','D','0','1','L','M','N','O','P','Z','a','R','Q','J','K']
theorem raw20_chunk_checked_1159 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1159 raw20ChunkInput1159=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1159 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1159 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1159 [] raw20_chunk_checked_1159
#print axioms raw20_chunk_evidence_1159

def raw20ChunkInput1164 : List Char := ['C','G','R','S','T','U','V','f','g','h','i','j','k','l','p','q','r','s','C','W','2','1','0','B','A','9','8','l','k','q','r','s','R','Q','v','w','P','7','6','5','4','3','e','d','c','b','a','Z','Y','X','D','C']
theorem raw20_chunk_checked_1164 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1164 raw20ChunkInput1164=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1164 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1164 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1164 [] raw20_chunk_checked_1164
#print axioms raw20_chunk_evidence_1164

end FullTurnCertificate
