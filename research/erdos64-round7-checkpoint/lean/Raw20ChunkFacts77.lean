import Raw20ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkInput1329 : List Char := ['O','D','v','R','Q','J','K','0','1','L','M','N','O','P','w','O','D','v','R','Q','J','K','0','1','L','M','N','O','P','w','O','D','Q','s','r','Z','Y','X','D','C','2','1','0','K','J','O','F','s','r','b','a','Z','Y','X','D','C','2','1','0','K','J','Q','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','Z','Y','X','D','C','2','1','0','B','A','O','D','Q','s','r','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','s','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','s','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','s','a','Z','Y','X','D','C','2','1','0','K','J','O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','p','a','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','a','Z','Y','X','D','C','2','1','0','B','A','9','O','D','Q','s','a','Z','Y','X','D','C','2','1','0','K','J','O','D','Q','s','a','Z','Y','X','D','C','2','1','0','K','J','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','p','Y','X','D','C','2','1','0','B','A','O','D','9','8','l','k','Y','X','D','C','2','1','0','B','A','O','H','w','v','R','Q','a','Z','Y','X','D','C','2','1','L','M','N','O','P','O','H','w','v','R','Q','a','Z','Y','X','D','C','2','1','L','M','N','O','P','O','F','8','l','p','q','Z','Y','X','D','C','2','1','0','B','A','9','O','F','8','l','k','q','Z','Y','X','D','C','2','1','0','B','A','9','O','D','0','1','L','M','N','O','P','Z','a','R','Q','J','K','O','D','0','1','L','M','N','O','P','Z','a','R','Q','J','K']
theorem raw20_chunk_checked_1329 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport4
      raw20ChunkPlan4 raw20ChunkNode1329 raw20ChunkInput1329=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1329 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode1329 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1329 [] raw20_chunk_checked_1329
#print axioms raw20_chunk_evidence_1329

def raw20ChunkInput1377 : List Char := ['C','G','1','0','B','A','W','V','U','T','S','R','w','P','O','N','M','L','C','G','1','0','B','A','W','V','U','T','S','R','w','P','O','N','M','L']
theorem raw20_chunk_checked_1377 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1377 raw20ChunkInput1377=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1377 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1377 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1377 [] raw20_chunk_checked_1377
#print axioms raw20_chunk_evidence_1377

def raw20ChunkInput1380 : List Char := ['C','G','2','1','0','K','J','Q','R','S','t','s','r','Z','Y','X','D','C']
theorem raw20_chunk_checked_1380 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1380 raw20ChunkInput1380=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1380 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1380 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1380 [] raw20_chunk_checked_1380
#print axioms raw20_chunk_evidence_1380

def raw20ChunkInput1382 : List Char := ['C','G','2','1','0','B','A','W','V','U','T','S','t','s','Y','X','D','C']
theorem raw20_chunk_checked_1382 :
    checkRefinementTree raw20ChunkLeaf raw20ChunkPrune raw20ChunkSupport6
      raw20ChunkPlan6 raw20ChunkNode1382 raw20ChunkInput1382=some [] := by
  decide +kernel
theorem raw20_chunk_evidence_1382 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20ChunkNode1382 :=
  refinementEvidence_checked _ _ _ _ _ _ raw20ChunkLeaf raw20_chunk_leaf_sound
    raw20ChunkInput1382 [] raw20_chunk_checked_1382
#print axioms raw20_chunk_evidence_1382

end FullTurnCertificate
