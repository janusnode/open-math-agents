import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput1485 : List Char := ['O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','l','k','W','V','O','D','U','J','K','0','1','2','3','4','h','l','m','W','V','O','D','P','O','N','o','n','m','l','y','z','-','5','6','7','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','P','O','N','o','n','m','l','y','z','-','5','6','7','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','P','O','N','o','n','m','l','k','z','-','5','6','7','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','F','U','V','w','x','y','z','-','5','4','3','2','1','0','K','J','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','1','L','M','N','o','n','m','w','V','U','J','K','0','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','F','1','L','M','N','o','n','m','l','k','w','V','U','J','K','0','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','F','1','L','M','N','o','n','m','l','x','w','V','U','J','K','0','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V']
theorem raw21_chunk_checked_1485 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode1485 raw21ChunkInput1485=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_1485 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode1485 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput1485 [] raw21_chunk_checked_1485
#print axioms raw21_chunk_evidence_1485

def raw21ChunkInput1524 : List Char := ['O','D','J','U','x','y','z','-','5','4','3','2','1','0','K','O','D','U','J','K','0','1','2','3','4','5','-','z','y','x','O','D','U','J','K','0','1','2','3','4','5','-','z','y','x','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','L','M','N','o','n','m','l','x','U','J','K','0','1','O','D','U','J','K','0','1','2','3','4','5','-','z','y','x','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','5','-','k','l','x']
theorem raw21_chunk_checked_1524 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode1524 raw21ChunkInput1524=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_1524 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode1524 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput1524 [] raw21_chunk_checked_1524
#print axioms raw21_chunk_evidence_1524

def raw21ChunkInput1540 : List Char := ['O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','l','k','W','V','O','D','U','J','K','0','1','2','3','4','h','l','m','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','F','A','a','Z','Y','X','n','m','l','z','-','5','6','7','8','9','O','D','P','O','N','o','n','m','l','y','z','-','5','6','7','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','P','O','N','o','n','m','l','y','z','-','5','6','7','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','F','9','8','7','6','5','-','z','l','k','j','X','Y','Z','a','A','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','P','O','N','o','n','m','l','k','z','-','5','6','7','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V','O','D','U','J','K','0','1','2','3','4','h','s','t','W','V']
theorem raw21_chunk_checked_1540 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode1540 raw21ChunkInput1540=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_1540 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode1540 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput1540 [] raw21_chunk_checked_1540
#print axioms raw21_chunk_evidence_1540

def raw21ChunkInput1568 : List Char := ['O','F','Y','X','w','x','y','z','-','5','6','7','8','9','A','a','Z','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','F','A','a','Z','Y','X','w','m','l','z','-','5','6','7','8','9','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','F','9','8','7','6','5','-','z','l','k','w','X','Y','Z','a','A','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V','O','F','A','a','Z','Y','X','w','x','l','k','-','5','6','7','8','9','O','D','U','J','K','0','1','2','3','4','h','g','t','W','V']
theorem raw21_chunk_checked_1568 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode1568 raw21ChunkInput1568=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_1568 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode1568 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput1568 [] raw21_chunk_checked_1568
#print axioms raw21_chunk_evidence_1568

end FullTurnCertificate
