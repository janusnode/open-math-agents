import Raw19SixPrefixFacts
import Raw19SixFacts
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw19_chunk_evidence_3399 : raw19SixContext3399.E raw19ChunkNode3399 :=
  PatternContext.step (ctx:=raw19SixContext3399) raw19_chunk_children_3399 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_23) (PatternContext.evidence raw19_six_checked_24)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_25) (PatternContext.evidence raw19_six_checked_26))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_27) (PatternContext.evidence raw19_six_checked_28)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_29) (PatternContext.evidence raw19_six_checked_30))))
theorem raw19_chunk_evidence_3398 : raw19SixContext3398.E raw19ChunkNode3398 :=
  PatternContext.step (ctx:=raw19SixContext3398) raw19_chunk_children_3398 (refinementEvidence_singleton raw19_chunk_evidence_3399)
theorem raw19_chunk_evidence_3397 : raw19SixContext3397.E raw19ChunkNode3397 :=
  PatternContext.step (ctx:=raw19SixContext3397) raw19_chunk_children_3397 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3398) (PatternContext.evidence raw19_six_checked_20)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_21) (PatternContext.evidence raw19_six_checked_22)))
theorem raw19_chunk_evidence_3 : raw19SixContext3.E raw19ChunkNode3 :=
  PatternContext.step (ctx:=raw19SixContext3) raw19_chunk_children_3 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_8) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_9) (PatternContext.evidence raw19_six_checked_10))) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_11) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_12) (PatternContext.evidence raw19_six_checked_13)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_14) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_15) (PatternContext.evidence raw19_six_checked_16))) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_17) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_18) (PatternContext.evidence raw19_six_checked_19)))))
theorem raw19_chunk_evidence_2 : raw19SixContext2.E raw19ChunkNode2 :=
  PatternContext.step (ctx:=raw19SixContext2) raw19_chunk_children_2 (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3) (PatternContext.evidence raw19_six_checked_7))
theorem raw19_chunk_evidence_1 : raw19SixContext1.E raw19ChunkNode1 :=
  PatternContext.step (ctx:=raw19SixContext1) raw19_chunk_children_1 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_2) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_1) (PatternContext.evidence raw19_six_checked_2))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_3) (PatternContext.evidence raw19_six_checked_4)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_5) (PatternContext.evidence raw19_six_checked_6))))
theorem raw19_chunk_evidence_0 : raw19SixContext0.E raw19ChunkNode0 :=
  PatternContext.step (ctx:=raw19SixContext0) raw19_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3397) (PatternContext.evidence raw19_six_checked_0)))
theorem raw19_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch19.target.vertexCount rawPatch19.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw19ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune raw19ChunkSupport0 raw19ChunkPlan0 raw19ChunkNode0 := raw19_chunk_evidence_0
  rw [←raw19_edge_values] at hcert
  exact rawPatch_transition_of_lengthEvidence avoid cover rawPatch19 rawPatch19_positive
    raw19FastNeighbors raw19FastOracle raw19CompactLengthOracle
    raw19_fast_neighbors_valid raw19_fast_oracle_valid raw19_compact_length_summary
    raw19ChunkTargets raw19ChunkSupport0 raw19ChunkPlan0 raw19ChunkNode0
    raw19_chunk_root_support raw19_chunk_root_eq raw19_chunk_plan_valid raw19_chunk_plan_faces hcert f

#print axioms raw19_chunked_transition
end FullTurnCertificate
