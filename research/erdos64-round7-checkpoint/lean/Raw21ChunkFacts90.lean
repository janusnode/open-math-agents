import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3272 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','v','w','W','V','U','J','K','C','G','0','1','2','3','4','h','l','k','u','v','w','W','V','U','J','K','C','G','0','1','2','3','4','h','l','k','j','v','w','W','V','U','J','K','C','G','0','1','2','3','4','h','l','m','u','v','w','W','V','U','J','K','C','G','0','1','2','3','4','h','l','m','n','v','w','W','V','U','J','K','C','G','0','1','2','3','4','h','s','m','l','v','w','W','V','U','J','K','C','G','0','1','2','3','4','h','s','m','l','k','w','W','V','U','J','K','C','G','0','1','2','3','4','h','s','m','n','v','w','W','V','U','J','K','C','G','0','1','2','3','4','h','s','m','n','o','w','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','3','4','h','s','k','j','v','w','W','V','U','J','K','C','G','0','1','2','3','4','h','s','k','j','i','w','W','V','U','J','K','C','G','0','1','2','3','4','h','s','k','l','v','w','W','V','U','J','K','C','G','0','1','2','3','4','h','s','k','l','m','w','W','V','U','J','K','C','G','0','1','2','3','4','h','s','t','n','m','w','W','V','U','J','K','C','G','0','1','2','3','4','h','s','t','n','m','l','W','V','U','J','K','C','G','0','1','2','3','4','h','s','t','n','o','w','W','V','U','J','K','O','D','7','P','O','N','o','n','m','t','s','h','4','5','6','O','D','o','N','M','L','1','2','3','4','h','s','t','m','n','O','D','o','N','M','L','1','2','3','4','h','s','t','m','n','C','G','0','1','2','3','4','h','s','t','l','k','w','W','V','U','J','K','C','G','0','1','2','3','4','h','s','t','l','k','j','W','V','U','J','K','C','G','0','1','2','3','4','h','s','t','l','m','w','W','V','U','J','K','C','G','0','1','2','3','4','h','s','t','l','m','n','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j','O','F','7','P','O','N','o','n','m','l','w','W','X','z','-','5','6','O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j','C','G','0','1','2','3','4','h','s','t','j','i','w','W','V','U','J','K','C','G','0','1','2','3','4','h','s','t','j','k','w','W','V','U','J','K','C','G','0','1','2','3','4','h','s','t','j','k','l','W','V','U','J','K','C','G','0','1','2','3','4','h','s','t','u','o','n','W','V','U','J','K','O','D','o','N','M','L','1','2','3','4','h','s','t','u','n','C','G','0','1','2','3','4','h','s','t','u','m','l','W','V','U','J','K','C','G','0','1','2','3','4','h','s','t','u','m','n','W','V','U','J','K','O','F','7','P','O','N','o','n','m','l','u','t','s','h','4','5','6','O','D','6','5','-','z','X','W','m','n','o','N','O','P','7','C','G','0','1','2','3','4','h','s','t','u','k','j','W','V','U','J','K','C','G','0','1','2','3','4','h','s','t','u','k','l','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','s','t','u','j','C','G','0','1','2','3','4','h','s','t','u','i','j','W','V','U','J','K']
theorem raw21_chunk_checked_3272 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode3272 raw21ChunkInput3272=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3272 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3272 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3272 [] raw21_chunk_checked_3272
#print axioms raw21_chunk_evidence_3272

def raw21ChunkInput3316 : List Char := ['C','G','0','1','2','3','4','h','g','t','u','v','w','W','V','U','J','K','C','G','0','1','2','3','4','h','g','m','l','v','w','W','V','U','J','K','C','G','0','1','2','3','4','h','g','m','l','k','w','W','V','U','J','K','C','G','0','1','2','3','4','h','g','m','n','v','w','W','V','U','J','K','C','G','0','1','2','3','4','h','g','m','n','o','w','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','3','4','h','g','k','j','v','w','W','V','U','J','K','C','G','0','1','2','3','4','h','g','k','j','i','w','W','V','U','J','K','C','G','0','1','2','3','4','h','g','k','l','v','w','W','V','U','J','K','C','G','0','1','2','3','4','h','g','k','l','m','w','W','V','U','J','K','C','G','0','1','2','3','4','h','g','t','n','m','w','W','V','U','J','K','C','G','0','1','2','3','4','h','g','t','n','m','l','W','V','U','J','K','C','G','0','1','2','3','4','h','g','t','n','o','w','W','V','U','J','K','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','C','G','0','1','2','3','4','h','g','t','l','k','w','W','V','U','J','K','C','G','0','1','2','3','4','h','g','t','l','k','j','W','V','U','J','K','C','G','0','1','2','3','4','h','g','t','l','m','w','W','V','U','J','K','C','G','0','1','2','3','4','h','g','t','l','m','n','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','C','G','0','1','2','3','4','h','g','t','j','i','w','W','V','U','J','K','C','G','0','1','2','3','4','h','g','t','j','k','w','W','V','U','J','K','C','G','0','1','2','3','4','h','g','t','j','k','l','W','V','U','J','K','C','G','0','1','2','3','4','h','g','t','u','o','n','W','V','U','J','K','O','D','o','N','M','L','1','2','3','4','h','g','t','u','n','C','G','0','1','2','3','4','h','g','t','u','m','l','W','V','U','J','K','C','G','0','1','2','3','4','h','g','t','u','m','n','W','V','U','J','K','O','F','j','i','R','Q','L','1','2','3','4','h','g','t','u','l','k','O','F','j','i','R','Q','L','1','2','3','4','h','g','t','u','l','k','C','G','0','1','2','3','4','h','g','t','u','k','j','W','V','U','J','K','C','G','0','1','2','3','4','h','g','t','u','k','l','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','g','t','u','j','C','G','0','1','2','3','4','h','g','t','u','i','j','W','V','U','J','K']
theorem raw21_chunk_checked_3316 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode3316 raw21ChunkInput3316=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3316 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3316 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3316 [] raw21_chunk_checked_3316
#print axioms raw21_chunk_evidence_3316

def raw21ChunkInput3356 : List Char := ['C','G','0','1','2','3','4','h','g','f','e','d','c','W','V','U','J','K']
theorem raw21_chunk_checked_3356 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode3356 raw21ChunkInput3356=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3356 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3356 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3356 [] raw21_chunk_checked_3356
#print axioms raw21_chunk_evidence_3356

def raw21ChunkInput3361 : List Char := ['O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','7','P','O','N','o','n','m','t','s','h','4','5','6','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','F','7','P','O','N','o','n','m','l','w','V','W','z','-','5','6','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','F','7','P','O','N','o','n','m','l','u','t','s','h','4','5','6','O','D','7','P','O','N','o','n','m','V','W','z','-','5','6','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V']
theorem raw21_chunk_checked_3361 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode3361 raw21ChunkInput3361=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3361 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3361 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3361 [] raw21_chunk_checked_3361
#print axioms raw21_chunk_evidence_3361

end FullTurnCertificate
