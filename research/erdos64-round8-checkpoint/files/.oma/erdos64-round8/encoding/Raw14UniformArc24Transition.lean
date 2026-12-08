import Raw14UniformArc24PrefixFacts
import Raw14UniformArc24Facts
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw14_chunk_evidence_1052 : raw14UniformArc24Context1052.E raw14ChunkNode1052 :=
  PatternContext.step (ctx:=raw14UniformArc24Context1052) raw14_chunk_children_1052 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_six_checked_36) (PatternContext.evidence raw14_six_checked_37)) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_38) (PatternContext.evidence raw14_six_checked_39)))
theorem raw14_chunk_evidence_1051 : raw14UniformArc24Context1051.E raw14ChunkNode1051 :=
  PatternContext.step (ctx:=raw14UniformArc24Context1051) raw14_chunk_children_1051 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1052) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_30) (PatternContext.evidence raw14_six_checked_31))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_six_checked_32) (PatternContext.evidence raw14_six_checked_33)) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_34) (PatternContext.evidence raw14_six_checked_35))))
theorem raw14_chunk_evidence_1050 : raw14UniformArc24Context1050.E raw14ChunkNode1050 :=
  PatternContext.step (ctx:=raw14UniformArc24Context1050) raw14_chunk_children_1050 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1051) (PatternContext.evidence raw14_six_checked_29))
theorem raw14_chunk_evidence_905 : raw14UniformArc24Context905.E raw14ChunkNode905 :=
  PatternContext.step (ctx:=raw14UniformArc24Context905) raw14_chunk_children_905 (refinementEvidence_append (PatternContext.evidence raw14_six_checked_27) (PatternContext.evidence raw14_six_checked_28))
theorem raw14_chunk_evidence_479 : raw14UniformArc24Context479.E raw14ChunkNode479 :=
  PatternContext.step (ctx:=raw14UniformArc24Context479) raw14_chunk_children_479 (refinementEvidence_append (PatternContext.evidence raw14_six_checked_25) (PatternContext.evidence raw14_six_checked_26))
theorem raw14_chunk_evidence_3 : raw14UniformArc24Context3.E raw14ChunkNode3 :=
  PatternContext.step (ctx:=raw14UniformArc24Context3) raw14_chunk_children_3 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_six_checked_13) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_14) (PatternContext.evidence raw14_six_checked_15))) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_16) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_17) (PatternContext.evidence raw14_six_checked_18)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_six_checked_19) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_20) (PatternContext.evidence raw14_six_checked_21))) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_22) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_23) (PatternContext.evidence raw14_six_checked_24)))))
theorem raw14_chunk_evidence_2 : raw14UniformArc24Context2.E raw14ChunkNode2 :=
  PatternContext.step (ctx:=raw14UniformArc24Context2) raw14_chunk_children_2 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_3) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_2) (refinementEvidence_singleton raw14_chunk_evidence_479))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_six_checked_3) (PatternContext.evidence raw14_six_checked_4)) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_5) (PatternContext.evidence raw14_six_checked_6)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_six_checked_7) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_8) (PatternContext.evidence raw14_six_checked_9))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_six_checked_10) (PatternContext.evidence raw14_six_checked_11)) (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_905) (PatternContext.evidence raw14_six_checked_12)))))
theorem raw14_chunk_evidence_1 : raw14UniformArc24Context1.E raw14ChunkNode1 :=
  PatternContext.step (ctx:=raw14UniformArc24Context1) raw14_chunk_children_1 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_2) (PatternContext.evidence raw14_six_checked_1))
theorem raw14_chunk_evidence_0 : raw14UniformArc24Context0.E raw14ChunkNode0 :=
  PatternContext.step (ctx:=raw14UniformArc24Context0) raw14_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1050) (PatternContext.evidence raw14_six_checked_0)))
theorem raw14_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch14.target.vertexCount rawPatch14.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw14ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune raw14ChunkSupport0 raw14ChunkPlan0 raw14ChunkNode0 := raw14_chunk_evidence_0
  rw [←raw14_edge_values] at hcert
  exact rawPatch_transition_of_lengthEvidence avoid cover rawPatch14 rawPatch14_positive
    raw14FastNeighbors raw14FastOracle raw14CompactLengthOracle
    raw14_fast_neighbors_valid raw14_fast_oracle_valid raw14_compact_length_summary
    raw14ChunkTargets raw14ChunkSupport0 raw14ChunkPlan0 raw14ChunkNode0
    raw14_chunk_root_support raw14_chunk_root_eq raw14_chunk_plan_valid raw14_chunk_plan_faces hcert f

#print axioms raw14_chunked_transition
end FullTurnCertificate
