import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput2502 : List Char := ['C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','k','l','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','k','j','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_2502 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode2502 raw21ChunkInput2502=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2502 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode2502 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2502 [] raw21_chunk_checked_2502
#print axioms raw21_chunk_evidence_2502

def raw21ChunkInput2531 : List Char := ['C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','D','o','N','M','L','1','2','3','4','h','s','t','m','n','O','D','o','N','M','L','1','2','3','4','h','s','t','m','n','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_2531 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode2531 raw21ChunkInput2531=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2531 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode2531 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2531 [] raw21_chunk_checked_2531
#print axioms raw21_chunk_evidence_2531

def raw21ChunkInput2559 : List Char := ['C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_2559 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode2559 raw21ChunkInput2559=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2559 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode2559 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2559 [] raw21_chunk_checked_2559
#print axioms raw21_chunk_evidence_2559

def raw21ChunkInput2586 : List Char := ['C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','O','D','o','N','M','L','1','2','3','4','h','s','t','m','n','O','D','o','N','M','L','1','2','3','4','h','s','t','m','n','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','l','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','j','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_2586 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode2586 raw21ChunkInput2586=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2586 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode2586 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2586 [] raw21_chunk_checked_2586
#print axioms raw21_chunk_evidence_2586

end FullTurnCertificate
