import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4419 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','v','T','G','H','I','J','K','C','G','0','1','2','3','4','h','g','t','u','v','T','G','H','I','J','K','C','G','0','1','2','3','4','h','X','Y','u','v','T','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','H','G','T','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','H','G','T','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','H','G','T','v','Z','a','A','B']
theorem raw21_chunk_checked_4419 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4419 raw21ChunkInput4419=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4419 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4419 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4419 [] raw21_chunk_checked_4419
#print axioms raw21_chunk_evidence_4419

def raw21ChunkInput4455 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','O','D','i','R','Q','L','1','2','3','4','h','s','l','k','j','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','O','D','i','R','Q','L','1','2','3','4','h','g','l','k','j','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','H','I','J','K','S','8','u','v','w','I','J','U','V','W','S','8','W','V','U','J','I','w','m','n','S','8','W','V','U','J','I','w','m','l','S','6','v','w','I','J','U','V','S','6','v','w','I','J','U','V','S','6','v','w','I','J','U','V','S','4','w','I','J','U','S','4','w','I','J','U','S','4','w','I','J','U','S','4','w','I','J','U','S','4','w','I','J','U','S','4','w','I','J','U']
theorem raw21_chunk_checked_4455 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4455 raw21ChunkInput4455=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4455 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4455 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4455 [] raw21_chunk_checked_4455
#print axioms raw21_chunk_evidence_4455

def raw21ChunkInput4525 : List Char := ['C','W','0','1','L','M','N','O','P','7','6','z','y','x','w','v','u','t','s','h','g','f','e','d','c','b','D','E','F','G','H','I','J','K']
theorem raw21_chunk_checked_4525 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4525 raw21ChunkInput4525=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4525 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4525 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4525 [] raw21_chunk_checked_4525
#print axioms raw21_chunk_evidence_4525

def raw21ChunkInput4526 : List Char := ['C','G','2','3','4','h','l','k','j','i','R','S','T','G','F','E','D','C']
theorem raw21_chunk_checked_4526 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport9
      raw21ChunkPlan9 raw21ChunkNode4526 raw21ChunkInput4526=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4526 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport9 raw21ChunkPlan9 raw21ChunkNode4526 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4526 [] raw21_chunk_checked_4526
#print axioms raw21_chunk_evidence_4526

end FullTurnCertificate
