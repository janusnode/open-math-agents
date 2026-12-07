import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput2224 : List Char := ['O','D','Z','Y','X','y','z','-','5','6','7','8','9','A','a','O','D','U','J','K','0','1','2','3','4','h','l','k','u','V','O','D','U','J','K','0','1','2','3','4','h','l','m','u','V','O','D','U','J','K','0','1','2','3','4','h','s','m','l','V','O','D','U','J','K','0','1','2','3','4','h','s','l','k','V','O','D','U','J','K','0','1','2','3','4','h','s','l','m','V','O','D','U','J','K','0','1','2','3','4','h','s','k','l','V','O','D','U','J','K','0','1','2','3','4','h','s','t','u','V','O','D','U','J','K','0','1','2','3','4','h','s','t','u','V','O','D','U','J','K','0','1','2','3','4','h','g','t','u','V','O','D','U','J','K','0','1','2','3','4','h','g','m','l','V','O','D','U','J','K','0','1','2','3','4','h','g','l','k','V','O','D','U','J','K','0','1','2','3','4','h','g','l','m','V','O','D','U','J','K','0','1','2','3','4','h','g','k','l','V','O','D','U','J','K','0','1','2','3','4','h','g','t','u','V','O','D','U','J','K','0','1','2','3','4','h','g','t','u','V']
theorem raw21_chunk_checked_2224 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode2224 raw21ChunkInput2224=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2224 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2224 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2224 [] raw21_chunk_checked_2224
#print axioms raw21_chunk_evidence_2224

def raw21ChunkInput2245 : List Char := ['C','G','0','B','A','9','8','7','6','5','4','h','s','t','u','U','J','K','C','G','0','B','A','9','8','7','6','5','4','h','l','k','u','U','J','K','C','G','0','B','A','9','8','7','6','5','4','h','l','m','u','U','J','K','C','G','0','B','A','9','8','7','6','5','4','h','s','m','l','U','J','K','C','G','0','B','A','9','8','7','6','5','4','h','s','k','l','U','J','K','C','G','0','1','L','M','N','o','n','m','V','W','X','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','L','Q','R','i','j','k','V','W','X','Y','Z','a','A','B','C','G','0','1','L','Q','R','i','j','k','V','W','X','Y','Z','a','A','B','C','G','0','1','L','Q','R','i','j','k','-','5','6','7','8','9','A','B','C','G','0','1','L','M','N','o','n','m','l','k','j','x','V','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','m','l','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','k','l','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','U','J','K','C','G','0','1','2','C','D','b','c','d','e','f','g','t','u','U','J','K']
theorem raw21_chunk_checked_2245 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode2245 raw21ChunkInput2245=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2245 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2245 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2245 [] raw21_chunk_checked_2245
#print axioms raw21_chunk_evidence_2245

def raw21ChunkInput2272 : List Char := ['C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','k','l','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','k','j','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','k','l','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','k','j','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_2272 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode2272 raw21ChunkInput2272=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2272 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2272 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2272 [] raw21_chunk_checked_2272
#print axioms raw21_chunk_evidence_2272

def raw21ChunkInput2289 : List Char := ['C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','O','D','o','N','M','L','1','2','3','4','h','s','t','m','n','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','l','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','j','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','l','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','j','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_2289 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode2289 raw21ChunkInput2289=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2289 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2289 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2289 [] raw21_chunk_checked_2289
#print axioms raw21_chunk_evidence_2289

end FullTurnCertificate
