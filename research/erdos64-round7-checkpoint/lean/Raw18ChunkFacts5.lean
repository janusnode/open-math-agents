import Raw18ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkInput157 : List Char := ['C','G','0','1','L','Q','l','m','n','o','V','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','V','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_157 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode157 raw18ChunkInput157=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_157 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode157 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput157 [] raw18_chunk_checked_157
#print axioms raw18_chunk_evidence_157

def raw18ChunkInput163 : List Char := ['C','G','0','1','L','Q','l','m','n','o','p','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','p','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','d','c','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','p','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','Y','X','W','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','Y','Z','a','A','B','O','D','m','l','Q','L','1','2','3','4','h','g','f','e','n','O','D','a','A','B','0','1','2','3','4','h','g','f','Y','Z','C','G','0','1','2','3','4','h','g','f','e','d','c','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','Y','X','W','V','U','J','K']
theorem raw18_chunk_checked_163 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode163 raw18ChunkInput163=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_163 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode163 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput163 [] raw18_chunk_checked_163
#print axioms raw18_chunk_evidence_163

def raw18ChunkInput177 : List Char := ['C','G','0','1','L','Q','l','m','n','o','p','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','h','g','f','e','d','p','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','d','c','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','p','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','W','X','Y','Z','a','A','B','C','G','0','1','2','C','D','b','c','d','e','f','g','W','V','U','J','K','O','D','m','l','Q','L','1','2','3','4','h','g','f','e','n','O','D','U','J','K','0','1','2','3','4','h','g','f','W','V','C','G','0','1','2','3','4','h','g','f','e','d','c','W','V','U','J','K','C','G','0','1','2','3','4','h','g','f','e','W','X','Y','Z','a','A','B']
theorem raw18_chunk_checked_177 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode177 raw18ChunkInput177=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_177 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode177 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput177 [] raw18_chunk_checked_177
#print axioms raw18_chunk_evidence_177

def raw18ChunkInput192 : List Char := ['C','W','0','1','L','Q','R','m','n','o','p','q','r','s','t','M','N','O','P','7','6','5','4','3','2','C','D','E','F','G','H','I','J','K','C','G','1','2','3','4','h','g','f','e','d','p','q','r','s','t','M','L','C','G','1','2','3','4','h','g','f','e','d','c','q','r','s','t','M','L','C','G','1','2','C','D','b','c','d','e','f','p','q','r','s','t','M','L','C','G','1','2','C','D','b','c','d','e','f','g','q','r','s','t','M','L','C','G','2','3','4','h','g','f','n','m','R','S','T','G','F','E','D','C','C','G','2','3','4','h','g','f','n','m','R','S','T','G','F','E','D','C','C','G','1','2','C','D','b','c','d','e','f','g','q','r','s','t','M','L','O','D','m','R','Q','L','1','2','3','4','h','g','f','e','n','O','D','m','R','Q','L','1','2','3','4','h','g','f','e','n','C','G','1','2','3','4','h','g','f','e','d','c','q','r','s','t','M','L','C','G','4','5','6','7','P','O','N','M','t','s','r','q','e','f','g','h','C','W','0','1','2','3','4','h','g','f','e','d','n','m','R','Q','L','M','N','O','P','7','8','9','A','a','Z','Y','X','W','V','U','J','K','C','G','1','2','C','D','b','c','d','e','f','g','o','n','m','R','Q','L','C','G','1','2','C','D','b','c','d','e','f','g','o','n','m','R','Q','L','O','D','m','R','Q','L','1','2','3','4','h','g','f','o','n','C','G','4','5','6','7','P','O','N','M','t','s','r','d','e','f','g','h','C','W','0','1','2','3','4','h','g','f','e','o','n','m','R','Q','L','M','N','O','P','7','8','9','A','a','Z','Y','X','W','V','U','J','K','O','D','s','t','M','L','1','2','3','4','h','g','f','e','r','C','G','1','2','3','4','h','g','f','e','d','c','o','n','m','R','Q','L','C','G','1','2','3','4','h','g','f','e','d','c','o','n','m','R','Q','L','C','G','1','2','C','D','b','c','d','e','f','p','o','n','m','R','Q','L','C','G','1','2','3','4','h','g','f','e','d','p','o','n','m','R','Q','L']
theorem raw18_chunk_checked_192 :
    checkRefinementTree raw18ChunkLeaf raw18ChunkPrune raw18ChunkSupport5
      raw18ChunkPlan5 raw18ChunkNode192 raw18ChunkInput192=some [] := by
  decide +kernel
theorem raw18_chunk_evidence_192 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18ChunkNode192 :=
  refinementEvidence_checked _ _ _ _ _ _ raw18ChunkLeaf raw18_chunk_leaf_sound
    raw18ChunkInput192 [] raw18_chunk_checked_192
#print axioms raw18_chunk_evidence_192

end FullTurnCertificate
