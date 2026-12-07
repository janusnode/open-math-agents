import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput1215 : List Char := ['O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','l','k','Y','Z','O','D','a','A','B','0','1','2','3','4','h','l','m','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','F','A','a','Z','Y','X','n','m','l','z','-','5','6','7','8','9','O','D','P','O','N','o','n','m','l','y','z','-','5','6','7','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','P','O','N','o','n','m','l','y','z','-','5','6','7','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','F','9','8','7','6','5','-','z','l','k','j','X','Y','Z','a','A','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','P','O','N','o','n','m','l','k','z','-','5','6','7','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z']
theorem raw21_chunk_checked_1215 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode1215 raw21ChunkInput1215=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_1215 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode1215 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput1215 [] raw21_chunk_checked_1215
#print axioms raw21_chunk_evidence_1215

def raw21ChunkInput1243 : List Char := ['O','D','Z','Y','t','g','h','4','5','6','7','8','9','A','a','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','F','A','a','Z','Y','X','w','m','l','z','-','5','6','7','8','9','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','F','9','8','7','6','5','-','z','l','k','w','X','Y','Z','a','A','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','F','A','a','Z','Y','X','w','x','l','k','-','5','6','7','8','9','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z']
theorem raw21_chunk_checked_1243 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode1243 raw21ChunkInput1243=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_1243 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode1243 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput1243 [] raw21_chunk_checked_1243
#print axioms raw21_chunk_evidence_1243

def raw21ChunkInput1269 : List Char := ['O','D','Z','Y','t','s','h','4','5','6','7','8','9','A','a','O','D','a','A','B','0','1','2','3','4','h','l','k','Y','Z','O','D','a','A','B','0','1','2','3','4','h','l','m','Y','Z','O','F','A','a','Z','Y','X','W','m','l','z','-','5','6','7','8','9','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','F','1','L','M','N','o','n','m','l','k','W','V','U','J','K','0','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','F','1','L','M','N','o','n','m','l','x','W','V','U','J','K','0','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z']
theorem raw21_chunk_checked_1269 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode1269 raw21ChunkInput1269=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_1269 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode1269 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput1269 [] raw21_chunk_checked_1269
#print axioms raw21_chunk_evidence_1269

def raw21ChunkInput1294 : List Char := ['O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','l','k','Y','Z','O','D','a','A','B','0','1','2','3','4','h','l','m','Y','Z','O','D','P','O','N','o','n','m','l','y','z','-','5','6','7','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','P','O','N','o','n','m','l','y','z','-','5','6','7','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','P','O','N','o','n','m','l','k','z','-','5','6','7','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','s','t','Y','Z','O','D','Z','w','x','y','z','-','5','6','7','8','9','A','a','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','9','A','a','Z','w','m','l','z','-','5','6','7','8','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','8','7','6','5','-','z','l','k','w','Z','a','A','9','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z','O','D','9','A','a','Z','w','x','l','k','-','5','6','7','8','O','D','a','A','B','0','1','2','3','4','h','g','t','Y','Z']
theorem raw21_chunk_checked_1294 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode1294 raw21ChunkInput1294=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_1294 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode1294 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput1294 [] raw21_chunk_checked_1294
#print axioms raw21_chunk_evidence_1294

end FullTurnCertificate
