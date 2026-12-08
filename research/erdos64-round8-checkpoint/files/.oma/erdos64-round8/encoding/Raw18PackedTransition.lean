import Raw18PackedPrefixFacts
import Raw18PackedFacts
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw18_chunk_evidence_566 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport4 raw18ChunkPlan4 raw18ChunkNode566 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace4 raw18ChunkPlan5
    raw18ChunkNode566 raw18_chunk_children_566
  exact (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_20) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_21) (patternJobs_evidence raw18_pattern_checked_22))) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_23) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_24) (patternJobs_evidence raw18_pattern_checked_25))))
theorem raw18_chunk_evidence_379 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport4 raw18ChunkPlan4 raw18ChunkNode379 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace4 raw18ChunkPlan5
    raw18ChunkNode379 raw18_chunk_children_379
  exact (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_14) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_15) (patternJobs_evidence raw18_pattern_checked_16))) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_17) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_18) (patternJobs_evidence raw18_pattern_checked_19))))
theorem raw18_chunk_evidence_378 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport3 raw18ChunkPlan3 raw18ChunkNode378 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace3 raw18ChunkPlan4
    raw18ChunkNode378 raw18_chunk_children_378
  exact (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_379) (refinementEvidence_singleton raw18_chunk_evidence_566))
theorem raw18_chunk_evidence_191 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport4 raw18ChunkPlan4 raw18ChunkNode191 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace4 raw18ChunkPlan5
    raw18ChunkNode191 raw18_chunk_children_191
  exact (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_8) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_9) (patternJobs_evidence raw18_pattern_checked_10))) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_11) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_12) (patternJobs_evidence raw18_pattern_checked_13))))
theorem raw18_chunk_evidence_4 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport4 raw18ChunkPlan4 raw18ChunkNode4 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace4 raw18ChunkPlan5
    raw18ChunkNode4 raw18_chunk_children_4
  exact (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_2) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_3) (patternJobs_evidence raw18_pattern_checked_4))) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_5) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_6) (patternJobs_evidence raw18_pattern_checked_7))))
theorem raw18_chunk_evidence_3 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport3 raw18ChunkPlan3 raw18ChunkNode3 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace3 raw18ChunkPlan4
    raw18ChunkNode3 raw18_chunk_children_3
  exact (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_4) (refinementEvidence_singleton raw18_chunk_evidence_191))
theorem raw18_chunk_evidence_2 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport2 raw18ChunkPlan2 raw18ChunkNode2 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace2 raw18ChunkPlan3
    raw18ChunkNode2 raw18_chunk_children_2
  exact (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_3) (refinementEvidence_singleton raw18_chunk_evidence_378))
theorem raw18_chunk_evidence_1 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport1 raw18ChunkPlan1 raw18ChunkNode1 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace1 raw18ChunkPlan2
    raw18ChunkNode1 raw18_chunk_children_1
  exact (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_2) (patternJobs_evidence raw18_pattern_checked_1))
theorem raw18_chunk_evidence_0 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport0 raw18ChunkPlan0 raw18ChunkNode0 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace0 raw18ChunkPlan1
    raw18ChunkNode0 raw18_chunk_children_0
  exact (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_1) (patternJobs_evidence raw18_pattern_checked_0))
theorem raw18_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch18.target.vertexCount rawPatch18.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw18ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert := raw18_chunk_evidence_0
  rw [←raw18_edge_values] at hcert
  exact rawPatch_transition_of_lengthEvidence avoid cover rawPatch18 rawPatch18_positive
    raw18FastNeighbors raw18FastOracle raw18CompactLengthOracle
    raw18_fast_neighbors_valid raw18_fast_oracle_valid raw18_compact_length_summary
    raw18ChunkTargets raw18ChunkSupport0 raw18ChunkPlan0 raw18ChunkNode0
    raw18_chunk_root_support raw18_chunk_root_eq raw18_chunk_plan_valid raw18_chunk_plan_faces hcert f

#print axioms raw18_chunked_transition
end FullTurnCertificate
