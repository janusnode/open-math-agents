import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput106 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','k','j','i','R','Q','L']
theorem raw21_chunk_checked_106 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode106 raw21ChunkInput106=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_106 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode106 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput106 [] raw21_chunk_checked_106
#print axioms raw21_chunk_evidence_106

def raw21ChunkInput107 : List Char := ['C','G','5','6','7','P','O','N','M','L','Q','R','i','j','x','y','z','-']
theorem raw21_chunk_checked_107 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode107 raw21ChunkInput107=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_107 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode107 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput107 [] raw21_chunk_checked_107
#print axioms raw21_chunk_evidence_107

def raw21ChunkInput108 : List Char := ['C','G','1','2','3','4','5','-','z','y','x','w','m','n','o','N','M','L']
theorem raw21_chunk_checked_108 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode108 raw21ChunkInput108=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_108 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode108 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput108 [] raw21_chunk_checked_108
#print axioms raw21_chunk_evidence_108

def raw21ChunkInput109 : List Char := ['C','W','0','1','2','3','4','5','-','z','y','x','n','m','l','k','j','i','R','S','T','G','H','I','J','U','V','W','X','Y','Z','a','A','B']
theorem raw21_chunk_checked_109 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode109 raw21ChunkInput109=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_109 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode109 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput109 [] raw21_chunk_checked_109
#print axioms raw21_chunk_evidence_109

end FullTurnCertificate
