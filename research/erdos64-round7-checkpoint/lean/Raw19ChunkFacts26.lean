import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput2124 : List Char := ['C','G','0','1','2','3','4','5','6','7','P','w','v','u','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','b','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','t','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','v','u','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','w','Z','a','R','Q','J','K']
theorem raw19_chunk_checked_2124 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2124 raw19ChunkInput2124=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2124 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2124 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2124 [] raw19_chunk_checked_2124
#print axioms raw19_chunk_evidence_2124

def raw19ChunkInput2151 : List Char := ['C','W','0','1','2','3','4','e','d','f','g','h','i','j','k','l','6','7','P','w','v','u','t','K','J','Q','R','S','T','U','V','W','X','B','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','I','J','K']
theorem raw19_chunk_checked_2151 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2151 raw19ChunkInput2151=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2151 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2151 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2151 [] raw19_chunk_checked_2151
#print axioms raw19_chunk_evidence_2151

def raw19ChunkInput2158 : List Char := ['C','G','0','1','L','M','N','O','P','w','v','u','t','s','H','I','J','K','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','I','J','K']
theorem raw19_chunk_checked_2158 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2158 raw19ChunkInput2158=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2158 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2158 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2158 [] raw19_chunk_checked_2158
#print axioms raw19_chunk_evidence_2158

def raw19ChunkInput2167 : List Char := ['C','G','0','1','L','M','N','O','P','w','v','u','t','G','H','I','J','K','C','G','0','1','2','3','4','e','d','f','g','h','i','j','k','I','J','K']
theorem raw19_chunk_checked_2167 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode2167 raw19ChunkInput2167=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_2167 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2167 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput2167 [] raw19_chunk_checked_2167
#print axioms raw19_chunk_evidence_2167

end FullTurnCertificate
