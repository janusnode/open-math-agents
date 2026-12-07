import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput5 : List Char := ['C','W','0','1','L','M','t','s','r','q','p','o','n','m','l','Q','R','S','T','G','F','E','D','C','2','3','4','5','6','7','8','9','A','B','C','G','1','2','3','4','h','g','f','e','d','p','q','r','s','t','M','L','C','G','1','2','3','4','h','g','f','e','d','c','q','r','s','t','M','L','C','G','1','2','C','D','b','c','d','e','f','p','q','r','s','t','M','L','C','G','1','2','C','D','b','c','d','e','f','g','q','r','s','t','M','L','C','G','4','5','6','7','P','O','N','M','L','Q','l','m','n','f','g','h','C','G','4','5','6','7','P','O','N','M','L','Q','l','m','n','f','g','h','C','G','1','2','C','D','b','c','d','e','f','g','q','r','s','t','M','L','O','D','m','l','Q','L','1','2','3','4','h','g','f','e','n','O','D','m','l','Q','L','1','2','3','4','h','g','f','e','n','C','G','1','2','3','4','h','g','f','e','d','c','q','r','s','t','M','L','C','G','4','5','6','7','P','O','N','M','t','s','r','q','e','f','g','h','C','W','0','1','2','3','4','h','g','f','e','d','n','m','l','Q','L','M','N','O','P','7','8','9','A','a','Z','Y','X','W','V','U','J','K','C','G','1','2','C','D','b','c','d','e','f','g','o','n','m','l','Q','L','C','G','1','2','C','D','b','c','d','e','f','g','o','n','m','l','Q','L','O','D','m','l','Q','L','1','2','3','4','h','g','f','o','n','C','G','4','5','6','7','P','O','N','M','t','s','r','d','e','f','g','h','C','G','D','E','F','G','T','S','R','Q','l','m','n','o','e','d','c','b','O','D','s','t','M','L','1','2','3','4','h','g','f','e','r','C','G','1','2','3','4','h','g','f','e','d','c','o','n','m','l','Q','L','C','G','1','2','3','4','h','g','f','e','d','c','o','n','m','l','Q','L','C','G','1','2','C','D','b','c','d','e','f','p','o','n','m','l','Q','L','C','G','1','2','3','4','h','g','f','e','d','p','o','n','m','l','Q','L']
theorem raw18_chunk_checked_5 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode5 raw18ChunkInput5=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_5 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode5 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput5 [] raw18_chunk_checked_5
#print axioms raw18_chunk_evidence_5

def raw18ChunkInput31 : List Char := ['C','G','0','1','L','M','t','s','r','q','p','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','O','D','U','J','K','0','1','2','3','4','h','g','f','W','V','C','G','0','1','2','3','4','h','g','f','e','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','W','X','Y','Z','a','A','B','O','D','s','t','M','L','1','2','3','4','h','g','f','e','r','C','G','0','1','2','3','4','h','g','f','e','d','c','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','c','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','p','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','d','p','W','V','U','J','K']
theorem raw18_chunk_checked_31 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode31 raw18ChunkInput31=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_31 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode31 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput31 [] raw18_chunk_checked_31
#print axioms raw18_chunk_evidence_31

def raw18ChunkInput45 : List Char := ['C','G','0','1','L','M','t','s','r','q','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','V','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','V','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_45 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode45 raw18ChunkInput45=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_45 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode45 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput45 [] raw18_chunk_checked_45
#print axioms raw18_chunk_evidence_45

def raw18ChunkInput51 : List Char := ['C','G','0','1','L','M','t','s','r','q','p','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','O','D','a','A','B','0','1','2','3','4','h','g','f','Y','Z','C','G','0','1','2','3','4','h','g','f','e','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','Y','X','W','V','U','J','K','O','D','s','t','M','L','1','2','3','4','h','g','f','e','r','C','G','0','1','2','3','4','h','g','f','e','d','c','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','d','c','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','p','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','p','Y','Z','a','A','B']
theorem raw18_chunk_checked_51 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode51 raw18ChunkInput51=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_51 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode51 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput51 [] raw18_chunk_checked_51
#print axioms raw18_chunk_evidence_51

end FullTurnCertificate
