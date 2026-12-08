import Raw14PackedPrefixFacts
import Raw14PackedFacts
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw14_chunk_evidence_1052 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1052 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace3 raw14ChunkPlan4
    raw14ChunkNode1052 raw14_chunk_children_1052
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_30) (patternJobs_evidence raw14_pattern_checked_31)) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_32) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_33) (patternJobs_evidence raw14_pattern_checked_34)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_35) (patternJobs_evidence raw14_pattern_checked_36)) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_37) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_38) (patternJobs_evidence raw14_pattern_checked_39)))))
theorem raw14_chunk_evidence_1051 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14ChunkNode1051 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace2 raw14ChunkPlan3
    raw14ChunkNode1051 raw14_chunk_children_1051
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1052) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_24) (patternJobs_evidence raw14_pattern_checked_25))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_26) (patternJobs_evidence raw14_pattern_checked_27)) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_28) (patternJobs_evidence raw14_pattern_checked_29))))
theorem raw14_chunk_evidence_1050 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport1 raw14ChunkPlan1 raw14ChunkNode1050 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace1 raw14ChunkPlan2
    raw14ChunkNode1050 raw14_chunk_children_1050
  exact (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1051) (patternJobs_evidence raw14_pattern_checked_23))
theorem raw14_chunk_evidence_3 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode3 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace3 raw14ChunkPlan4
    raw14ChunkNode3 raw14_chunk_children_3
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_8) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_9) (patternJobs_evidence raw14_pattern_checked_10))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_11) (patternJobs_evidence raw14_pattern_checked_12)) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_13) (patternJobs_evidence raw14_pattern_checked_14)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_15) (patternJobs_evidence raw14_pattern_checked_16)) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_17) (patternJobs_evidence raw14_pattern_checked_18))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_19) (patternJobs_evidence raw14_pattern_checked_20)) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_21) (patternJobs_evidence raw14_pattern_checked_22)))))
theorem raw14_chunk_evidence_2 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14ChunkNode2 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace2 raw14ChunkPlan3
    raw14ChunkNode2 raw14_chunk_children_2
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_3) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_2) (patternJobs_evidence raw14_pattern_checked_3))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_4) (patternJobs_evidence raw14_pattern_checked_5)) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_6) (patternJobs_evidence raw14_pattern_checked_7))))
theorem raw14_chunk_evidence_1 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport1 raw14ChunkPlan1 raw14ChunkNode1 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace1 raw14ChunkPlan2
    raw14ChunkNode1 raw14_chunk_children_1
  exact (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_2) (patternJobs_evidence raw14_pattern_checked_1))
theorem raw14_chunk_evidence_0 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport0 raw14ChunkPlan0 raw14ChunkNode0 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace0 raw14ChunkPlan1
    raw14ChunkNode0 raw14_chunk_children_0
  exact (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1050) (patternJobs_evidence raw14_pattern_checked_0)))
theorem raw14_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch14.target.vertexCount rawPatch14.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw14ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert := raw14_chunk_evidence_0
  rw [←raw14_edge_values] at hcert
  exact rawPatch_transition_of_lengthEvidence avoid cover rawPatch14 rawPatch14_positive
    raw14FastNeighbors raw14FastOracle raw14CompactLengthOracle
    raw14_fast_neighbors_valid raw14_fast_oracle_valid raw14_compact_length_summary
    raw14ChunkTargets raw14ChunkSupport0 raw14ChunkPlan0 raw14ChunkNode0
    raw14_chunk_root_support raw14_chunk_root_eq raw14_chunk_plan_valid raw14_chunk_plan_faces hcert f

#print axioms raw14_chunked_transition
end FullTurnCertificate
