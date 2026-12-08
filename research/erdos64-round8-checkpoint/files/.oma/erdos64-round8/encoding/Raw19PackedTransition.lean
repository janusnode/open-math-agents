import Raw19PackedPrefixFacts
import Raw19PackedFacts
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw19_chunk_evidence_3399 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport3 raw19ChunkPlan3 raw19ChunkNode3399 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace3 raw19ChunkPlan4
    raw19ChunkNode3399 raw19_chunk_children_3399
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_58) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_59) (patternJobs_evidence raw19_pattern_checked_60))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_61) (patternJobs_evidence raw19_pattern_checked_62)) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_63) (patternJobs_evidence raw19_pattern_checked_64)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_65) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_66) (patternJobs_evidence raw19_pattern_checked_67))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_68) (patternJobs_evidence raw19_pattern_checked_69)) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_70) (patternJobs_evidence raw19_pattern_checked_71)))))
theorem raw19_chunk_evidence_3398 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode3398 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace2 raw19ChunkPlan3
    raw19ChunkNode3398 raw19_chunk_children_3398
  exact (refinementEvidence_singleton raw19_chunk_evidence_3399)
theorem raw19_chunk_evidence_3397 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport1 raw19ChunkPlan1 raw19ChunkNode3397 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace1 raw19ChunkPlan2
    raw19ChunkNode3397 raw19_chunk_children_3397
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3398) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_45) (patternJobs_evidence raw19_pattern_checked_46))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_47) (patternJobs_evidence raw19_pattern_checked_48)) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_49) (patternJobs_evidence raw19_pattern_checked_50)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_51) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_52) (patternJobs_evidence raw19_pattern_checked_53))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_54) (patternJobs_evidence raw19_pattern_checked_55)) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_56) (patternJobs_evidence raw19_pattern_checked_57)))))
theorem raw19_chunk_evidence_3 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport3 raw19ChunkPlan3 raw19ChunkNode3 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace3 raw19ChunkPlan4
    raw19ChunkNode3 raw19_chunk_children_3
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_22) (patternJobs_evidence raw19_pattern_checked_23)) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_24) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_25) (patternJobs_evidence raw19_pattern_checked_26)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_27) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_28) (patternJobs_evidence raw19_pattern_checked_29))) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_30) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_31) (patternJobs_evidence raw19_pattern_checked_32))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_33) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_34) (patternJobs_evidence raw19_pattern_checked_35))) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_36) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_37) (patternJobs_evidence raw19_pattern_checked_38)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_39) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_40) (patternJobs_evidence raw19_pattern_checked_41))) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_42) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_43) (patternJobs_evidence raw19_pattern_checked_44))))))
theorem raw19_chunk_evidence_2 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace2 raw19ChunkPlan3
    raw19ChunkNode2 raw19_chunk_children_2
  exact (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3) (patternJobs_evidence raw19_pattern_checked_21))
theorem raw19_chunk_evidence_1 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport1 raw19ChunkPlan1 raw19ChunkNode1 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace1 raw19ChunkPlan2
    raw19ChunkNode1 raw19_chunk_children_1
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_2) (patternJobs_evidence raw19_pattern_checked_1)) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_2) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_3) (patternJobs_evidence raw19_pattern_checked_4)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_5) (patternJobs_evidence raw19_pattern_checked_6)) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_7) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_8) (patternJobs_evidence raw19_pattern_checked_9))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_10) (patternJobs_evidence raw19_pattern_checked_11)) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_12) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_13) (patternJobs_evidence raw19_pattern_checked_14)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_15) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_16) (patternJobs_evidence raw19_pattern_checked_17))) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_18) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_19) (patternJobs_evidence raw19_pattern_checked_20))))))
theorem raw19_chunk_evidence_0 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport0 raw19ChunkPlan0 raw19ChunkNode0 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace0 raw19ChunkPlan1
    raw19ChunkNode0 raw19_chunk_children_0
  exact (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3397) (patternJobs_evidence raw19_pattern_checked_0)))
theorem raw19_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch19.target.vertexCount rawPatch19.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw19ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert := raw19_chunk_evidence_0
  rw [←raw19_edge_values] at hcert
  exact rawPatch_transition_of_lengthEvidence avoid cover rawPatch19 rawPatch19_positive
    raw19FastNeighbors raw19FastOracle raw19CompactLengthOracle
    raw19_fast_neighbors_valid raw19_fast_oracle_valid raw19_compact_length_summary
    raw19ChunkTargets raw19ChunkSupport0 raw19ChunkPlan0 raw19ChunkNode0
    raw19_chunk_root_support raw19_chunk_root_eq raw19_chunk_plan_valid raw19_chunk_plan_faces hcert f

#print axioms raw19_chunked_transition
end FullTurnCertificate
