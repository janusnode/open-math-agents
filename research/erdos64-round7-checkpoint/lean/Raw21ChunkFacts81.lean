import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput2100 : List Char := ['C','G','0','1','2','3','4','5','-','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','x','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','3','4','5','-','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','l','m','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','l','m','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','2','3','4','5','-','z','j','k','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','l','k','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','2','3','4','5','-','z','j','i','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','j','i','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','l','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','j','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','x','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','3','4','5','-','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','l','m','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','l','m','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','2','3','4','5','-','z','j','k','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','l','k','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','5','-','z','k','j','C','G','0','1','2','3','4','5','-','z','j','i','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','j','i','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','l','x','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','j','x','X','W','V','U','J','K']
theorem raw21_chunk_checked_2100 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode2100 raw21ChunkInput2100=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2100 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2100 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2100 [] raw21_chunk_checked_2100
#print axioms raw21_chunk_evidence_2100

def raw21ChunkInput2143 : List Char := ['C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','l','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','j','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','z','y','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','l','Y','X','W','V','U','J','K','C','G','0','1','2','3','4','5','-','k','j','Y','X','W','V','U','J','K']
theorem raw21_chunk_checked_2143 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode2143 raw21ChunkInput2143=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2143 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2143 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2143 [] raw21_chunk_checked_2143
#print axioms raw21_chunk_evidence_2143

def raw21ChunkInput2170 : List Char := ['O','D','U','J','K','0','1','2','3','4','5','-','z','y','x','O','D','U','J','K','0','1','2','3','4','5','-','z','y','x','O','D','U','J','K','0','1','2','3','4','5','-','z','y','x','O','D','U','J','K','0','1','2','3','4','5','-','z','y','x','O','D','U','J','K','0','1','2','3','4','5','-','z','y','x','O','D','U','J','K','0','1','2','3','4','5','-','z','y','x','O','D','U','J','K','0','1','2','3','4','5','-','z','y','x','O','D','U','J','K','0','1','2','3','4','h','s','t','u','V','O','D','U','J','K','0','1','2','3','4','5','-','k','l','x','O','D','J','U','x','y','z','-','5','4','3','2','1','0','K','O','D','U','J','K','0','1','2','3','4','5','-','z','y','x','O','D','U','J','K','0','1','2','3','4','5','-','z','y','x','O','D','U','J','K','0','1','2','3','4','5','-','z','y','x','O','D','U','J','K','0','1','2','3','4','5','-','z','y','x','O','D','U','J','K','0','1','2','3','4','h','g','t','u','V','O','D','L','M','N','o','n','m','l','x','U','J','K','0','1']
theorem raw21_chunk_checked_2170 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode2170 raw21ChunkInput2170=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2170 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2170 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2170 [] raw21_chunk_checked_2170
#print axioms raw21_chunk_evidence_2170

def raw21ChunkInput2191 : List Char := ['O','D','U','J','K','0','1','2','3','4','h','s','t','u','V','O','D','U','J','K','0','1','2','3','4','h','l','k','u','V','O','D','U','J','K','0','1','2','3','4','h','l','m','u','V','O','D','U','J','K','0','1','2','3','4','h','s','m','l','V','O','D','U','J','K','0','1','2','3','4','h','s','l','k','V','O','D','U','J','K','0','1','2','3','4','h','s','l','m','V','O','D','U','J','K','0','1','2','3','4','h','s','k','l','V','O','D','U','J','K','0','1','2','3','4','h','s','t','u','V','O','D','U','J','K','0','1','2','3','4','h','s','t','u','V','O','D','U','J','K','0','1','2','3','4','h','s','t','u','V','O','D','U','J','K','0','1','2','3','4','h','s','t','u','V','O','D','U','J','K','0','1','2','3','4','h','s','t','u','V','O','D','U','J','K','0','1','2','3','4','h','s','t','u','V','O','D','U','J','K','0','1','2','3','4','h','s','t','u','V','O','D','U','J','K','0','1','2','3','4','h','s','t','u','V','O','F','Y','X','W','x','y','z','-','5','6','7','8','9','A','a','Z','O','D','U','J','K','0','1','2','3','4','h','g','m','l','V','O','D','U','J','K','0','1','2','3','4','h','g','l','k','V','O','D','U','J','K','0','1','2','3','4','h','g','l','m','V','O','D','U','J','K','0','1','2','3','4','h','g','k','l','V','O','F','A','a','Z','Y','X','W','m','l','z','-','5','6','7','8','9','O','D','U','J','K','0','1','2','3','4','h','g','t','u','V','O','D','U','J','K','0','1','2','3','4','h','g','t','u','V','O','D','U','J','K','0','1','2','3','4','h','g','t','u','V','O','F','1','L','M','N','o','n','m','l','k','W','V','U','J','K','0','O','D','U','J','K','0','1','2','3','4','h','g','t','u','V','O','F','1','L','M','N','o','n','m','l','x','W','V','U','J','K','0','O','D','U','J','K','0','1','2','3','4','h','g','t','u','V']
theorem raw21_chunk_checked_2191 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode2191 raw21ChunkInput2191=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2191 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2191 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2191 [] raw21_chunk_checked_2191
#print axioms raw21_chunk_evidence_2191

end FullTurnCertificate
