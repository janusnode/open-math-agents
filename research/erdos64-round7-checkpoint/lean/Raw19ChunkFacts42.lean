import Raw19ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkInput3184 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','r','s','t','I','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','s','t','I','J','K','C','G','0','1','2','3','4','5','6','l','k','j','i','h','g','I','J','K','S','8','r','S','R','Q','J','I','t','s','S','6','s','R','Q','J','I','t','S','6','s','R','Q','J','I','t','S','6','J','Q','R','s','t','I','S','4','t','Q','J','I','S','4','J','Q','t','I','S','4','t','Q','J','I','S','4','t','Q','J','I']
theorem raw19_chunk_checked_3184 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode3184 raw19ChunkInput3184=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3184 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode3184 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3184 [] raw19_chunk_checked_3184
#print axioms raw19_chunk_evidence_3184

def raw19ChunkInput3215 : List Char := ['C','G','0','1','2','3','4','5','6','l','p','q','r','s','t','I','J','K','C','G','0','1','2','3','4','5','6','l','k','q','r','s','t','I','J','K','C','G','0','1','2','3','4','5','6','l','k','j','i','h','g','I','J','K','S','8','r','S','R','Q','J','I','t','s','S','6','s','R','Q','J','I','t','S','6','s','R','Q','J','I','t','S','6','J','Q','R','s','t','I','S','4','t','Q','J','I','S','4','J','Q','t','I','S','4','t','Q','J','I','S','4','t','Q','J','I']
theorem raw19_chunk_checked_3215 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode3215 raw19ChunkInput3215=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3215 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode3215 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3215 [] raw19_chunk_checked_3215
#print axioms raw19_chunk_evidence_3215

def raw19ChunkInput3246 : List Char := ['C','G','2','3','4','5','6','l','p','q','r','s','t','u','F','E','D','C','C','G','2','3','4','5','6','l','k','q','r','s','t','u','F','E','D','C','C','G','0','1','2','3','4','e','d','f','g','u','F','G','H','I','J','K','S','6','F','E','D','Y','t','u','S','6','F','E','D','Y','t','u','C','G','0','1','2','C','D','E','F','u','t','s','r','S','R','Q','J','K','S','6','F','E','D','Y','t','u','C','G','0','1','2','C','D','E','F','u','t','s','r','U','V','W','X','B','S','6','F','E','D','Y','t','u','C','G','0','1','L','M','N','O','P','7','6','l','T','S','R','Q','J','K','S','A','H','G','P','7','6','l','R','Q','J','I','S','6','F','E','D','Y','t','u','S','A','H','G','P','7','6','l','R','Q','J','I','C','G','0','1','2','3','4','5','6','l','p','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','p','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','G','F','u','t','W','X','B','C','G','0','1','2','3','4','5','6','7','P','G','F','u','t','W','X','B','O','D','H','G','F','u','t','s','U','T','S','R','Q','J','I','O','F','V','W','X','B','0','1','2','3','4','5','6','l','k','T','U','O','D','V','W','X','B','0','1','2','C','D','E','F','u','t','O','D','V','W','X','B','0','1','2','C','D','E','F','u','t','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','S','T','U','V','W','X','B','C','G','0','1','2','3','4','5','6','l','k','S','T','U','V','W','X','B','C','G','0','1','2','C','D','E','F','u','t','U','T','S','R','Q','J','K','C','G','0','1','2','C','D','E','F','u','t','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','G','F','u','t','W','X','B','C','G','0','1','2','3','4','5','6','7','P','G','F','u','t','W','X','B','O','D','8','7','6','l','p','q','U','V','W','X','B','A','9','O','D','V','W','X','B','0','1','2','C','D','E','F','u','t','C','G','0','1','2','3','4','5','6','l','p','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','q','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','7','P','G','F','u','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','G','F','u','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','G','F','u','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','G','F','u','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','G','F','u','V','W','X','B','C','G','0','1','2','3','4','5','6','7','P','G','F','u','V','W','X','B']
theorem raw19_chunk_checked_3246 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode3246 raw19ChunkInput3246=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3246 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode3246 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3246 [] raw19_chunk_checked_3246
#print axioms raw19_chunk_evidence_3246

def raw19ChunkInput3353 : List Char := ['C','G','4','5','6','7','P','G','F','E','D','Y','Z','a','b','c','d','e','C','G','4','5','6','7','P','G','F','E','D','Y','Z','a','b','c','d','e','C','G','1','2','3','4','e','d','f','g','u','H','G','P','O','N','M','L','S','A','s','r','S','R','Q','J','I','H','u','t','S','8','t','s','R','Q','J','I','H','u','C','G','0','1','L','M','N','O','P','7','6','l','T','S','R','Q','J','K','C','G','0','1','2','C','D','E','F','G','H','u','t','s','V','W','X','B','C','G','0','1','2','3','4','5','6','l','p','U','T','S','R','Q','J','K','C','G','0','1','2','3','4','5','6','l','k','U','T','S','R','Q','J','K','S','8','t','s','R','Q','J','I','H','u','S','8','I','J','Q','R','s','t','u','H','S','6','u','t','Q','J','I','H','S','6','I','J','Q','t','u','H','S','6','u','t','Q','J','I','H','S','6','u','t','Q','J','I','H']
theorem raw19_chunk_checked_3353 :
    checkRefinementTree raw19ChunkLeaf raw19ChunkPrune raw19ChunkSupport2
      raw19ChunkPlan2 raw19ChunkNode3353 raw19ChunkInput3353=some [] := by
  decide +kernel
theorem raw19_chunk_evidence_3353 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode3353 :=
  refinementEvidence_checked _ _ _ _ _ _ raw19ChunkLeaf raw19_chunk_leaf_sound
    raw19ChunkInput3353 [] raw19_chunk_checked_3353
#print axioms raw19_chunk_evidence_3353

end FullTurnCertificate
