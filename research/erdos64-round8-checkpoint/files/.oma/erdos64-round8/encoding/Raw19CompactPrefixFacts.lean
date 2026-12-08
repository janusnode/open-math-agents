import Raw19CompactBindings

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem raw19_chunk_children_0 :
    checkRefinementChildren raw19ChunkPrune raw19ChunkSupport0 raw19ChunkNode0.assignment
      raw19ChunkRefFace0 (candidatePatterns raw19ChunkRefFace0.face raw19ChunkNode0.assignment)
      raw19ChunkNode0.children=true := by decide +kernel

theorem raw19_chunk_children_1 :
    checkRefinementChildren raw19ChunkPrune raw19ChunkSupport1 raw19ChunkNode1.assignment
      raw19ChunkRefFace1 (candidatePatterns raw19ChunkRefFace1.face raw19ChunkNode1.assignment)
      raw19ChunkNode1.children=true := by decide +kernel

theorem raw19_chunk_children_2 :
    checkRefinementChildren raw19ChunkPrune raw19ChunkSupport2 raw19ChunkNode2.assignment
      raw19ChunkRefFace2 (candidatePatterns raw19ChunkRefFace2.face raw19ChunkNode2.assignment)
      raw19ChunkNode2.children=true := by decide +kernel

theorem raw19_chunk_children_3 :
    checkRefinementChildren raw19ChunkPrune raw19ChunkSupport3 raw19ChunkNode3.assignment
      raw19ChunkRefFace3 (candidatePatterns raw19ChunkRefFace3.face raw19ChunkNode3.assignment)
      raw19ChunkNode3.children=true := by decide +kernel

theorem raw19_chunk_children_3397 :
    checkRefinementChildren raw19ChunkPrune raw19ChunkSupport1 raw19ChunkNode3397.assignment
      raw19ChunkRefFace1 (candidatePatterns raw19ChunkRefFace1.face raw19ChunkNode3397.assignment)
      raw19ChunkNode3397.children=true := by decide +kernel

theorem raw19_chunk_children_3398 :
    checkRefinementChildren raw19ChunkPrune raw19ChunkSupport2 raw19ChunkNode3398.assignment
      raw19ChunkRefFace2 (candidatePatterns raw19ChunkRefFace2.face raw19ChunkNode3398.assignment)
      raw19ChunkNode3398.children=true := by decide +kernel

theorem raw19_chunk_children_3399 :
    checkRefinementChildren raw19ChunkPrune raw19ChunkSupport3 raw19ChunkNode3399.assignment
      raw19ChunkRefFace3 (candidatePatterns raw19ChunkRefFace3.face raw19ChunkNode3399.assignment)
      raw19ChunkNode3399.children=true := by decide +kernel

end FullTurnCertificate
