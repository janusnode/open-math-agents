import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput2783 : List Char := ['C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','O','D','o','N','M','L','1','2','3','4','h','s','t','m','n','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','k','l','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','k','j','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','C','G','0','1','2','3','4','5','-','z','y','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','k','l','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','k','j','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_2783 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode2783 raw21ChunkInput2783=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2783 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2783 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2783 [] raw21_chunk_checked_2783
#print axioms raw21_chunk_evidence_2783

def raw21ChunkInput2826 : List Char := ['C','G','0','B','A','9','8','7','6','5','-','z','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','k','u','v','V','U','J','K','C','G','0','1','L','M','N','o','n','m','l','k','j','v','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','l','m','u','v','V','U','J','K','C','G','0','1','L','M','N','o','n','v','V','W','X','Y','Z','a','A','B','C','G','0','B','A','9','8','7','6','5','-','z','X','W','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','V','W','X','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','v','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','L','M','N','o','n','m','l','k','j','v','V','U','J','K','C','G','0','B','A','9','8','7','6','5','-','z','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','V','W','X','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','V','W','X','Y','Z','a','A','B','O','D','o','N','M','L','1','2','3','4','h','s','t','m','n','C','G','0','1','L','Q','R','i','j','k','V','W','X','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j','C','G','0','1','L','Q','R','i','j','k','V','W','X','Y','Z','a','A','B','C','G','0','B','A','9','8','7','6','5','-','z','X','W','V','U','J','K','C','G','0','B','A','9','8','7','6','5','-','z','X','W','V','U','J','K','C','G','0','1','L','Q','R','i','j','k','V','W','X','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','v','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','L','M','N','o','n','m','l','k','j','v','V','U','J','K','C','G','0','B','A','9','8','7','6','5','-','z','X','W','V','U','J','K','C','G','0','1','L','M','N','o','n','m','V','W','X','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','V','W','X','Y','Z','a','A','B','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','C','G','0','1','L','Q','R','i','j','k','V','W','X','Y','Z','a','A','B','C','G','0','1','L','M','N','o','n','m','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','C','G','0','1','L','Q','R','i','j','k','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_2826 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode2826 raw21ChunkInput2826=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2826 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2826 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2826 [] raw21_chunk_checked_2826
#print axioms raw21_chunk_evidence_2826

def raw21ChunkInput2865 : List Char := ['O','D','U','J','K','0','1','2','3','4','h','s','t','u','v','O','D','U','J','K','0','1','2','3','4','h','l','k','u','v','O','D','U','J','K','0','1','2','3','4','h','l','m','u','v','O','D','U','J','K','0','1','2','3','4','h','s','m','l','v','O','D','U','J','K','0','1','2','3','4','h','s','l','k','v','O','D','U','J','K','0','1','2','3','4','h','s','l','m','v','O','D','U','J','K','0','1','2','3','4','h','s','k','l','v','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','h','s','t','u','v','O','D','J','U','V','y','z','-','5','4','3','2','1','0','K','O','D','U','J','K','0','1','2','3','4','h','g','m','l','v','O','D','U','J','K','0','1','2','3','4','h','g','l','k','v','O','D','U','J','K','0','1','2','3','4','h','g','l','m','v','O','D','U','J','K','0','1','2','3','4','h','g','k','l','v','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','5','-','z','y','V','O','D','U','J','K','0','1','2','3','4','h','g','t','u','v']
theorem raw21_chunk_checked_2865 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode2865 raw21ChunkInput2865=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2865 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2865 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2865 [] raw21_chunk_checked_2865
#print axioms raw21_chunk_evidence_2865

def raw21ChunkInput2888 : List Char := ['O','D','Z','Y','X','W','z','-','5','6','7','8','9','A','a','O','D','U','J','K','0','1','2','3','4','h','l','k','u','v','O','D','U','J','K','0','1','2','3','4','h','l','m','u','v','O','D','U','J','K','0','1','2','3','4','h','s','m','l','v','O','D','U','J','K','0','1','2','3','4','h','s','l','k','v','O','D','U','J','K','0','1','2','3','4','h','s','l','m','v','O','D','U','J','K','0','1','2','3','4','h','s','k','l','v','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','h','g','t','u','v','O','D','U','J','K','0','1','2','3','4','h','g','m','l','v','O','D','U','J','K','0','1','2','3','4','h','g','l','k','v','O','D','U','J','K','0','1','2','3','4','h','g','l','m','v','O','D','U','J','K','0','1','2','3','4','h','g','k','l','v','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V','O','D','U','J','K','0','1','2','3','4','5','-','z','W','V']
theorem raw21_chunk_checked_2888 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport5
      raw21ChunkPlan5 raw21ChunkNode2888 raw21ChunkInput2888=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_2888 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2888 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput2888 [] raw21_chunk_checked_2888
#print axioms raw21_chunk_evidence_2888

end FullTurnCertificate
