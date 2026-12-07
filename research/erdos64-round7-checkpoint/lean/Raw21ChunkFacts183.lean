import Raw21ChunkBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkInput5919 : List Char := ['C','G','2','3','4','5','6','z','y','i','R','S','T','G','F','E','D','C','C','G','1','2','3','4','5','6','z','j','k','l','m','n','o','N','M','L','C','G','1','2','C','D','b','c','d','e','f','g','t','T','S','R','Q','L','C','G','1','2','3','4','5','6','z','j','k','l','m','n','o','N','M','L']
theorem raw21_chunk_checked_5919 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport4
      raw21ChunkPlan4 raw21ChunkNode5919 raw21ChunkInput5919=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5919 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode5919 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5919 [] raw21_chunk_checked_5919
#print axioms raw21_chunk_evidence_5919

def raw21ChunkInput5929 : List Char := ['C','G','0','1','2','3','4','5','6','z','y','x','T','G','H','I','J','K','C','G','0','1','2','3','4','5','6','z','y','x','T','G','H','I','J','K','C','G','0','1','2','3','4','5','6','z','y','x','T','G','H','I','J','K']
theorem raw21_chunk_checked_5929 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport4
      raw21ChunkPlan4 raw21ChunkNode5929 raw21ChunkInput5929=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5929 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode5929 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5929 [] raw21_chunk_checked_5929
#print axioms raw21_chunk_evidence_5929

def raw21ChunkInput5942 : List Char := ['C','G','0','1','2','3','4','h','s','t','u','S','T','G','H','I','J','K','C','G','0','1','2','3','4','h','s','t','u','S','T','G','H','I','J','K','C','G','0','1','2','3','4','h','g','t','u','S','T','G','H','I','J','K','C','G','0','1','2','3','4','h','g','t','u','S','T','G','H','I','J','K','C','G','0','1','2','3','4','h','X','Y','u','S','T','G','H','I','J','K','C','G','0','1','2','3','4','h','X','Y','u','S','T','G','H','I','J','K']
theorem raw21_chunk_checked_5942 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport4
      raw21ChunkPlan4 raw21ChunkNode5942 raw21ChunkInput5942=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5942 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode5942 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5942 [] raw21_chunk_checked_5942
#print axioms raw21_chunk_evidence_5942

def raw21ChunkInput5958 : List Char := ['O','D','S','R','Q','L','1','2','3','4','h','s','t','u','T','O','D','S','R','Q','L','1','2','3','4','5','6','z','y','x']
theorem raw21_chunk_checked_5958 :
    checkRefinementTree raw21ChunkLeaf raw21ChunkPrune raw21ChunkSupport4
      raw21ChunkPlan4 raw21ChunkNode5958 raw21ChunkInput5958=some [] := by
  decide +kernel
theorem raw21_chunk_evidence_5958 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode5958 :=
  refinementEvidence_checked _ _ _ _ _ _ raw21ChunkLeaf raw21_chunk_leaf_sound
    raw21ChunkInput5958 [] raw21_chunk_checked_5958
#print axioms raw21_chunk_evidence_5958

end FullTurnCertificate
