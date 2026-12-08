import Raw14Word24PrefixFacts
import Raw14Word24Facts
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw14_chunk_evidence_1052 : raw14Word24Context1052.E raw14ChunkNode1052 :=
  PatternContext.step (ctx:=raw14Word24Context1052) raw14_chunk_children_1052 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_word_checked_34) (PatternContext.evidence raw14_word_checked_35)) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_36) (PatternContext.evidence raw14_word_checked_37)))
theorem raw14_chunk_evidence_1051 : raw14Word24Context1051.E raw14ChunkNode1051 :=
  PatternContext.step (ctx:=raw14Word24Context1051) raw14_chunk_children_1051 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1052) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_28) (PatternContext.evidence raw14_word_checked_29))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_word_checked_30) (PatternContext.evidence raw14_word_checked_31)) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_32) (PatternContext.evidence raw14_word_checked_33))))
theorem raw14_chunk_evidence_1050 : raw14Word24Context1050.E raw14ChunkNode1050 :=
  PatternContext.step (ctx:=raw14Word24Context1050) raw14_chunk_children_1050 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1051) (PatternContext.evidence raw14_word_checked_27))
theorem raw14_chunk_evidence_3 : raw14Word24Context3.E raw14ChunkNode3 :=
  PatternContext.step (ctx:=raw14Word24Context3) raw14_chunk_children_3 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_word_checked_15) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_16) (PatternContext.evidence raw14_word_checked_17))) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_18) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_19) (PatternContext.evidence raw14_word_checked_20)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_word_checked_21) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_22) (PatternContext.evidence raw14_word_checked_23))) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_24) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_25) (PatternContext.evidence raw14_word_checked_26)))))
theorem raw14_chunk_evidence_2 : raw14Word24Context2.E raw14ChunkNode2 :=
  PatternContext.step (ctx:=raw14Word24Context2) raw14_chunk_children_2 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_3) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_2) (PatternContext.evidence raw14_word_checked_3))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_word_checked_4) (PatternContext.evidence raw14_word_checked_5)) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_6) (PatternContext.evidence raw14_word_checked_7)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_word_checked_8) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_9) (PatternContext.evidence raw14_word_checked_10))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_word_checked_11) (PatternContext.evidence raw14_word_checked_12)) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_13) (PatternContext.evidence raw14_word_checked_14)))))
theorem raw14_chunk_evidence_1 : raw14Word24Context1.E raw14ChunkNode1 :=
  PatternContext.step (ctx:=raw14Word24Context1) raw14_chunk_children_1 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_2) (PatternContext.evidence raw14_word_checked_1))
theorem raw14_chunk_evidence_0 : raw14Word24Context0.E raw14ChunkNode0 :=
  PatternContext.step (ctx:=raw14Word24Context0) raw14_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1050) (PatternContext.evidence raw14_word_checked_0)))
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
