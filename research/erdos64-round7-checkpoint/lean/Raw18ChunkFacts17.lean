import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput552 : List Char := ['C','G','0','1','L','Q','l','m','n','o','p','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','d','p','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','c','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','p','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','O','D','m','l','Q','L','1','2','3','4','h','g','f','e','n','O','D','U','J','K','0','1','2','3','4','h','g','f','W','V','C','G','0','1','2','3','4','h','g','f','e','d','c','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_552 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode552 raw18ChunkInput552=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_552 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode552 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput552 [] raw18_chunk_checked_552
#print axioms raw18_chunk_evidence_552

def raw18ChunkInput567 : List Char := ['N','2','0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F','G','H','I','J','K','L','M','N','O','P','Q','R','S','T','U','V','W','X','Y','Z','a','b','c','d','e','f','g','h','m','n','o','p','q','r','s','C','G','1','2','3','4','h','g','f','e','d','p','q','r','s','N','M','L','C','G','1','2','3','4','h','g','f','e','d','c','q','r','s','N','M','L','C','G','1','2','C','D','b','c','d','e','f','p','q','r','s','N','M','L','C','G','1','2','C','D','b','c','d','e','f','g','q','r','s','N','M','L','C','G','2','3','4','h','g','f','n','m','R','S','T','G','F','E','D','C','C','G','2','3','4','5','6','7','P','O','N','s','r','d','c','b','D','C','C','G','1','2','C','D','b','c','d','e','f','g','q','r','s','N','M','L','O','D','m','R','Q','L','1','2','3','4','h','g','f','e','n','O','D','m','R','Q','L','1','2','3','4','h','g','f','e','n','C','G','1','2','3','4','h','g','f','e','d','c','q','r','s','N','M','L','C','W','0','1','2','3','4','h','g','f','e','d','n','m','R','Q','L','M','N','O','P','7','8','9','A','a','Z','Y','X','W','V','U','J','K','C','W','0','1','2','3','4','h','g','f','e','d','n','m','R','Q','L','M','N','O','P','7','8','9','A','a','Z','Y','X','W','V','U','J','K','C','G','1','2','C','D','b','c','d','e','f','g','o','n','m','R','Q','L','C','G','1','2','C','D','b','c','d','e','f','g','o','n','m','R','Q','L','O','D','m','R','Q','L','1','2','3','4','h','g','f','o','n','C','G','2','3','4','5','6','7','P','O','N','s','r','d','c','b','D','C','C','W','0','1','2','3','4','h','g','f','e','o','n','m','R','Q','L','M','N','O','P','7','8','9','A','a','Z','Y','X','W','V','U','J','K','O','D','s','N','M','L','1','2','3','4','h','g','f','e','r','C','G','1','2','3','4','h','g','f','e','d','c','o','n','m','R','Q','L','C','G','1','2','3','4','h','g','f','e','d','c','o','n','m','R','Q','L','C','G','1','2','C','D','b','c','d','e','f','p','o','n','m','R','Q','L','C','G','1','2','3','4','h','g','f','e','d','p','o','n','m','R','Q','L']
theorem raw18_chunk_checked_567 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode567 raw18ChunkInput567=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_567 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode567 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput567 [] raw18_chunk_checked_567
#print axioms raw18_chunk_evidence_567

def raw18ChunkInput593 : List Char := ['C','G','0','1','L','M','N','s','r','q','p','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','O','D','U','J','K','0','1','2','3','4','h','g','f','W','V','C','G','0','1','2','3','4','h','g','f','e','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','W','X','Y','Z','a','A','B','O','D','s','N','M','L','1','2','3','4','h','g','f','e','r','C','G','0','1','2','3','4','h','g','f','e','d','c','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','c','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','p','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','d','p','W','V','U','J','K']
theorem raw18_chunk_checked_593 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode593 raw18ChunkInput593=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_593 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode593 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput593 [] raw18_chunk_checked_593
#print axioms raw18_chunk_evidence_593

def raw18ChunkInput607 : List Char := ['C','G','0','1','L','M','N','s','r','q','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','V','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','V','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_607 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode607 raw18ChunkInput607=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_607 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode607 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput607 [] raw18_chunk_checked_607
#print axioms raw18_chunk_evidence_607

end FullTurnCertificate
