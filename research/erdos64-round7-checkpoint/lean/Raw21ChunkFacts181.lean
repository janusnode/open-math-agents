import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput5690 : List Char := ['C','G','2','3','4','5','6','z','y','U','J','I','H','G','F','E','D','C','C','G','0','1','L','M','N','o','n','m','l','k','u','v','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','k','j','v','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','l','m','u','v','V','U','J','K','C','G','0','1','L','M','N','o','n','v','V','W','X','Y','Z','a','A','B','C','G','2','3','4','5','6','z','y','U','J','I','H','G','F','E','D','C','C','G','0','1','L','Q','R','i','j','k','V','W','X','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','v','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','L','M','N','o','n','m','l','k','j','v','V','U','J','K','C','G','2','3','4','5','6','z','y','U','J','I','H','G','F','E','D','C','C','G','0','1','L','M','N','o','n','m','V','W','X','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','V','W','X','Y','Z','a','A','B','O','D','o','N','M','L','1','2','3','4','h','s','t','m','n','C','G','0','1','L','Q','R','i','j','k','V','W','X','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j','C','G','0','1','L','Q','R','i','j','k','V','W','X','Y','Z','a','A','B','C','G','2','3','4','5','6','z','y','U','J','I','H','G','F','E','D','C','C','G','1','2','C','D','b','c','d','e','f','g','m','n','o','N','M','L','C','G','0','1','L','Q','R','i','j','k','V','W','X','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','v','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','L','M','N','o','n','m','l','k','j','v','V','U','J','K','C','G','1','2','C','D','b','c','d','e','f','g','k','j','i','R','Q','L','C','G','0','1','L','M','N','o','n','m','V','W','X','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','V','W','X','Y','Z','a','A','B','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','C','G','0','1','L','Q','R','i','j','k','V','W','X','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','C','G','0','1','L','Q','R','i','j','k','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_5690 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5690 raw21ChunkInput5690=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5690 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5690 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5690 [] raw21_chunk_checked_5690
#print axioms raw21_chunk_evidence_5690

def raw21ChunkInput5729 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','O','D','o','N','M','L','1','2','3','4','h','s','t','m','n','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','C','G','0','1','2','3','4','5','6','z','y','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_5729 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5729 raw21ChunkInput5729=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5729 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5729 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5729 [] raw21_chunk_checked_5729
#print axioms raw21_chunk_evidence_5729

def raw21ChunkInput5768 : List Char := ['O','D','U','J','K','0','1','2','3','4','h','s','t','u','v','O','D','U','J','K','0','1','2','3','4','h','l','k','u','v','O','D','U','J','K','0','1','2','3','4','h','l','m','u','v','O','D','U','J','K','0','1','2','3','4','h','s','m','l','v','O','D','U','J','K','0','1','2','3','4','h','s','l','k','v','O','D','U','J','K','0','1','2','3','4','h','s','l','m','v','O','D','U','J','K','0','1','2','3','4','h','s','k','l','v','O','D','U','J','K','0','1','2','3','4','5','6','z','y','V','O','D','U','J','K','0','1','2','3','4','5','6','z','y','V','O','D','U','J','K','0','1','2','3','4','h','g','t','u','v','O','D','U','J','K','0','1','2','3','4','h','g','m','l','v','O','D','U','J','K','0','1','2','3','4','h','g','l','k','v','O','D','U','J','K','0','1','2','3','4','h','g','l','m','v','O','D','U','J','K','0','1','2','3','4','h','g','k','l','v','O','D','U','J','K','0','1','2','3','4','5','6','z','y','V','O','D','U','J','K','0','1','2','3','4','5','6','z','y','V']
theorem raw21_chunk_checked_5768 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode5768 raw21ChunkInput5768=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5768 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5768 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5768 [] raw21_chunk_checked_5768
#print axioms raw21_chunk_evidence_5768

def raw21ChunkInput5792 : List Char := ['C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','S','A','N','O','P','7','6','z','V','W','w','o','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','S','A','N','O','P','7','6','z','V','W','w','o','O','D','P','O','N','o','n','m','l','w','W','V','z','6','7','O','D','o','N','M','L','1','2','3','4','h','s','t','m','n','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j','O','D','P','O','N','o','n','m','l','w','W','V','z','6','7','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','O','D','P','O','N','o','n','m','l','k','W','V','z','6','7','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','t','u','j','C','G','0','1','2','3','4','5','6','z','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_5792 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode5792 raw21ChunkInput5792=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5792 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode5792 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5792 [] raw21_chunk_checked_5792
#print axioms raw21_chunk_evidence_5792

end FullTurnCertificate
