import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput4250 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','l','m','u','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','l','m','n','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','s','m','n','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','g','t','u','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','g','m','n','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','X','Y','u','v','F','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','T','G','F','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','T','G','F','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','T','G','F','v','Z','a','A','B']
theorem raw21_chunk_checked_4250 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4250 raw21ChunkInput4250=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4250 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4250 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4250 [] raw21_chunk_checked_4250
#print axioms raw21_chunk_evidence_4250

def raw21ChunkInput4281 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','l','m','u','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','l','m','n','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','s','m','n','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','g','t','u','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','g','m','n','v','F','G','H','I','J','K','C','G','0','1','2','3','4','h','X','Y','u','v','F','G','H','I','J','K','C','G','0','1','2','3','4','5','-','z','H','G','F','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','H','G','F','v','Z','a','A','B','C','G','0','1','2','3','4','5','-','z','H','G','F','v','Z','a','A','B']
theorem raw21_chunk_checked_4281 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4281 raw21ChunkInput4281=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4281 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4281 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4281 [] raw21_chunk_checked_4281
#print axioms raw21_chunk_evidence_4281

def raw21ChunkInput4312 : List Char := ['O','D','F','G','H','y','z','-','5','4','3','2','C','D','E','O','D','I','J','K','0','1','2','3','4','5','-','z','y','H']
theorem raw21_chunk_checked_4312 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4312 raw21ChunkInput4312=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4312 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4312 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4312 [] raw21_chunk_checked_4312
#print axioms raw21_chunk_evidence_4312

def raw21ChunkInput4325 : List Char := ['C','G','0','1','L','M','N','O','P','7','6','5','-','z','y','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','y','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','y','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','y','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','y','I','J','K','C','G','0','1','L','M','N','O','P','7','6','5','-','z','y','I','J','K']
theorem raw21_chunk_checked_4325 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport2
      raw21ChunkPlan2 raw21ChunkNode4325 raw21ChunkInput4325=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_4325 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4325 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput4325 [] raw21_chunk_checked_4325
#print axioms raw21_chunk_evidence_4325

end FullTurnCertificate
