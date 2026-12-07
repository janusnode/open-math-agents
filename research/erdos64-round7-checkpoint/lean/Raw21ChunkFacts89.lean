import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput3178 : List Char := ['O','D','U','J','K','0','1','2','3','4','5','-','z','W','V']
theorem raw21_chunk_checked_3178 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode3178 raw21ChunkInput3178=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3178 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3178 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3178 [] raw21_chunk_checked_3178
#print axioms raw21_chunk_evidence_3178

def raw21ChunkInput3183 : List Char := ['C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','D','7','P','O','N','o','n','m','t','s','h','4','5','6','O','D','o','N','M','L','1','2','3','4','h','s','t','m','n','O','D','o','N','M','L','1','2','3','4','h','s','t','m','n','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j','O','F','7','P','O','N','o','n','m','l','w','W','V','z','-','5','6','O','D','i','R','Q','L','1','2','3','4','h','s','t','k','j','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','D','o','N','M','L','1','2','3','4','h','s','t','u','n','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','F','7','P','O','N','o','n','m','l','u','t','s','h','4','5','6','O','D','6','5','-','z','V','W','m','n','o','N','O','P','7','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','s','t','u','j','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_3183 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode3183 raw21ChunkInput3183=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3183 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3183 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3183 [] raw21_chunk_checked_3183
#print axioms raw21_chunk_evidence_3183

def raw21ChunkInput3227 : List Char := ['C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','O','D','o','N','M','L','1','2','3','4','h','g','t','m','n','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','O','D','i','R','Q','L','1','2','3','4','h','g','t','k','j','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','D','o','N','M','L','1','2','3','4','h','g','t','u','n','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','F','j','i','R','Q','L','1','2','3','4','h','g','t','u','l','k','O','F','j','i','R','Q','L','1','2','3','4','h','g','t','u','l','k','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B','O','D','i','R','Q','L','1','2','3','4','h','g','t','u','j','C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_3227 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode3227 raw21ChunkInput3227=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3227 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3227 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3227 [] raw21_chunk_checked_3227
#print axioms raw21_chunk_evidence_3227

def raw21ChunkInput3267 : List Char := ['C','G','0','1','2','3','4','5','-','z','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_3267 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport8
      raw21ChunkPlan8 raw21ChunkNode3267 raw21ChunkInput3267=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_3267 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3267 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput3267 [] raw21_chunk_checked_3267
#print axioms raw21_chunk_evidence_3267

end FullTurnCertificate
