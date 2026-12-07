import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput5828 : List Char := ['C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','S','A','N','O','P','7','6','z','V','W','w','o','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','S','A','N','O','P','7','6','z','V','W','w','o','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','O','F','j','i','R','Q','L','1','2','3','4','h','g','t','u','l','k','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','t','u','j','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_5828 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode5828 raw21ChunkInput5828=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5828 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode5828 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5828 [] raw21_chunk_checked_5828
#print axioms raw21_chunk_evidence_5828

def raw21ChunkInput5860 : List Char := ['C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_5860 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode5860 raw21ChunkInput5860=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5860 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode5860 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5860 [] raw21_chunk_checked_5860
#print axioms raw21_chunk_evidence_5860

def raw21ChunkInput5862 : List Char := ['C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','O','D','P','O','N','o','n','m','l','w','U','V','z','6','7','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','O','D','P','O','N','o','n','m','l','w','U','V','z','6','7','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_5862 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5862 raw21ChunkInput5862=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5862 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5862 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5862 [] raw21_chunk_checked_5862
#print axioms raw21_chunk_evidence_5862

def raw21ChunkInput5909 : List Char := ['C','G','0','1','L','Q','R','S','w','x','y','z','6','7','8','9','A','B','S','4','R','S','w','i','C','G','0','1','L','Q','R','S','w','x','y','z','6','7','8','9','A','B','S','4','w','S','R','i']
theorem raw21_chunk_checked_5909 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport4
      raw21ChunkPlan4 raw21ChunkNode5909 raw21ChunkInput5909=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5909 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode5909 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5909 [] raw21_chunk_checked_5909
#print axioms raw21_chunk_evidence_5909

end FullTurnCertificate
