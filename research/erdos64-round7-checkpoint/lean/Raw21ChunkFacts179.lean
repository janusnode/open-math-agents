import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput5454 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','k','X','W','V','U','J','K','C','G','0','1','2','3','4','5','6','z','j','i','X','W','V','U','J','K']
theorem raw21_chunk_checked_5454 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5454 raw21ChunkInput5454=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5454 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5454 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5454 [] raw21_chunk_checked_5454
#print axioms raw21_chunk_evidence_5454

def raw21ChunkInput5481 : List Char := ['O','D','U','J','K','0','1','2','3','4','5','6','z','y','x','O','D','U','J','K','0','1','2','3','4','5','6','z','y','x','O','D','U','J','K','0','1','2','3','4','5','6','z','y','x','O','D','U','J','K','0','1','2','3','4','5','6','z','y','x','O','D','U','J','K','0','1','2','3','4','5','6','z','y','x','O','D','U','J','K','0','1','2','3','4','5','6','z','y','x','O','D','U','J','K','0','1','2','3','4','5','6','z','y','x','O','D','U','J','K','0','1','2','3','4','5','6','z','y','x','O','D','U','J','K','0','1','2','3','4','5','6','z','y','x','O','D','U','J','K','0','1','2','3','4','5','6','z','y','x','O','D','U','J','K','0','1','2','3','4','5','6','z','y','x','O','D','U','J','K','0','1','2','3','4','5','6','z','y','x']
theorem raw21_chunk_checked_5481 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5481 raw21ChunkInput5481=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5481 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5481 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5481 [] raw21_chunk_checked_5481
#print axioms raw21_chunk_evidence_5481

def raw21ChunkInput5498 : List Char := ['O','D','U','J','K','0','1','2','3','4','h','s','t','u','V','O','D','U','J','K','0','1','2','3','4','h','l','k','u','V','O','D','U','J','K','0','1','2','3','4','h','l','m','u','V','O','D','U','J','K','0','1','2','3','4','h','s','m','l','V','O','D','U','J','K','0','1','2','3','4','h','s','l','k','V','O','D','U','J','K','0','1','2','3','4','h','s','l','m','V','O','D','U','J','K','0','1','2','3','4','h','s','k','l','V','O','D','U','J','K','0','1','2','3','4','h','s','t','u','V','O','D','U','J','K','0','1','2','3','4','h','g','t','u','V','O','D','U','J','K','0','1','2','3','4','h','g','m','l','V','O','D','U','J','K','0','1','2','3','4','h','g','l','k','V','O','D','U','J','K','0','1','2','3','4','h','g','l','m','V','O','D','U','J','K','0','1','2','3','4','h','g','k','l','V','O','D','U','J','K','0','1','2','3','4','h','g','t','u','V']
theorem raw21_chunk_checked_5498 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5498 raw21ChunkInput5498=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5498 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5498 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5498 [] raw21_chunk_checked_5498
#print axioms raw21_chunk_evidence_5498

def raw21ChunkInput5517 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','z','y','x','V','U','J','K','C','G','0','1','L','M','N','O','P','7','6','z','y','x','V','U','J','K','C','G','0','1','L','M','N','O','P','7','6','z','y','x','V','U','J','K','C','G','0','1','L','M','N','O','P','7','6','z','y','x','V','U','J','K','C','G','0','1','L','M','N','O','P','7','6','z','y','x','V','U','J','K','C','G','0','1','L','M','N','O','P','7','6','z','j','k','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','m','l','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','k','l','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','U','J','K']
theorem raw21_chunk_checked_5517 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5517 raw21ChunkInput5517=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5517 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5517 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5517 [] raw21_chunk_checked_5517
#print axioms raw21_chunk_evidence_5517

end FullTurnCertificate
