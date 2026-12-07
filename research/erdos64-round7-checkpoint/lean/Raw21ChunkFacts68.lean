import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput334 : List Char := ['C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_334 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode334 raw21ChunkInput334=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_334 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode334 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput334 [] raw21_chunk_checked_334
#print axioms raw21_chunk_evidence_334

def raw21ChunkInput335 : List Char := ['C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_335 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode335 raw21ChunkInput335=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_335 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode335 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput335 [] raw21_chunk_checked_335
#print axioms raw21_chunk_evidence_335

def raw21ChunkInput336 : List Char := ['C','G','0','1','2','3','4','5','-','z','y','x','w','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','x','l','m','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','k','l','m','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','x','n','m','Z','a','A','B','O','F','j','i','R','Q','L','1','2','3','4','h','X','Y','Z','l','k','O','D','i','R','Q','L','1','2','3','4','5','-','z','y','j','O','F','j','i','R','Q','L','1','2','3','4','h','X','Y','Z','l','k','C','G','0','1','2','3','4','5','-','z','y','x','j','k','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','i','j','k','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','x','l','k','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','m','l','k','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','m','n','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','l','m','n','v','Z','a','A','B','O','F','j','i','R','Q','L','1','2','3','4','5','-','z','y','l','k','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','2','3','4','5','-','z','y','k','l','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','j','k','l','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','m','l','v','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','-','z','y','j','O','F','j','i','R','Q','L','1','2','3','4','h','X','Y','Z','v','k','C','G','0','1','2','3','4','5','-','z','y','i','j','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','k','j','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','l','k','j','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','l','m','w','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','k','l','m','w','v','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','2','3','4','5','-','z','j','k','w','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','l','k','w','v','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','2','3','4','5','-','z','j','i','w','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','k','j','i','w','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','k','l','x','w','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','k','j','x','w','v','Z','a','A','B']
theorem raw21_chunk_checked_336 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode336 raw21ChunkInput336=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_336 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode336 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput336 [] raw21_chunk_checked_336
#print axioms raw21_chunk_evidence_336

def raw21ChunkInput376 : List Char := ['C','G','5','6','7','8','9','A','a','Z','Y','X','v','w','x','y','z','-','C','G','0','B','A','9','8','7','P','O','N','o','X','W','V','U','J','K','C','G','0','B','A','9','8','7','P','O','N','o','X','W','V','U','J','K','O','D','o','N','M','L','1','2','3','4','h','s','Y','X','n','O','D','o','N','M','L','1','2','3','4','h','s','Y','X','n','C','G','0','1','L','Q','R','i','j','k','l','m','X','W','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','l','m','X','W','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','l','m','X','W','V','U','J','K','O','F','j','i','R','Q','L','1','2','3','4','h','s','Y','X','l','k','O','D','i','R','Q','L','1','2','3','4','5','-','z','y','j','O','F','j','i','R','Q','L','1','2','3','4','h','s','Y','X','l','k','C','G','0','1','L','M','N','o','n','m','l','k','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','k','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','k','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','k','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','-','z','y','x','O','D','i','R','Q','L','1','2','3','4','h','s','Y','X','j','O','D','i','R','Q','L','1','2','3','4','h','s','Y','X','j','C','G','0','B','A','a','Z','Y','X','i','R','S','T','G','H','I','J','K','C','G','0','B','A','a','Z','Y','X','i','R','S','T','G','H','I','J','K','C','G','1','2','3','4','5','-','z','y','m','l','k','j','i','R','Q','L','C','G','5','6','7','8','9','A','a','Z','Y','X','v','n','m','l','z','-','O','D','P','O','N','o','n','m','l','y','z','-','5','6','7','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','L','M','N','o','n','m','l','v','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','v','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','v','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','-','z','y','j','O','D','P','O','N','o','n','m','l','y','z','-','5','6','7','C','G','0','1','L','Q','R','i','y','z','-','5','6','7','8','9','A','B','C','G','1','2','3','4','5','-','z','y','k','l','m','n','o','N','M','L','C','G','5','6','7','8','9','A','a','Z','Y','X','v','j','k','l','z','-','O','D','i','R','Q','L','1','2','3','4','h','s','Y','X','v','O','D','i','R','Q','L','1','2','3','4','h','s','Y','X','v','C','G','0','1','L','M','N','o','n','m','w','v','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','w','v','X','W','V','U','J','K','O','D','P','O','N','o','n','m','l','k','z','-','5','6','7','C','G','0','1','L','Q','R','i','j','k','w','v','X','W','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','w','v','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','L','Q','R','i','j','z','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B','C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B']
theorem raw21_chunk_checked_376 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode376 raw21ChunkInput376=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_376 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode376 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput376 [] raw21_chunk_checked_376
#print axioms raw21_chunk_evidence_376

end FullTurnCertificate
