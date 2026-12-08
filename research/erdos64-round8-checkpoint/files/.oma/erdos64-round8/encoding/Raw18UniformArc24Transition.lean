import Raw18UniformArc24PrefixFacts
import Raw18UniformArc24Facts
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw18_chunk_evidence_566 : raw18UniformArc24Context566.E raw18ChunkNode566 :=
  PatternContext.step (ctx:=raw18UniformArc24Context566) raw18_chunk_children_566 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw18_six_checked_20) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_21) (PatternContext.evidence raw18_six_checked_22))) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_23) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_24) (PatternContext.evidence raw18_six_checked_25))))
theorem raw18_chunk_evidence_379 : raw18UniformArc24Context379.E raw18ChunkNode379 :=
  PatternContext.step (ctx:=raw18UniformArc24Context379) raw18_chunk_children_379 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw18_six_checked_14) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_15) (PatternContext.evidence raw18_six_checked_16))) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_17) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_18) (PatternContext.evidence raw18_six_checked_19))))
theorem raw18_chunk_evidence_378 : raw18UniformArc24Context378.E raw18ChunkNode378 :=
  PatternContext.step (ctx:=raw18UniformArc24Context378) raw18_chunk_children_378 (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_379) (refinementEvidence_singleton raw18_chunk_evidence_566))
theorem raw18_chunk_evidence_191 : raw18UniformArc24Context191.E raw18ChunkNode191 :=
  PatternContext.step (ctx:=raw18UniformArc24Context191) raw18_chunk_children_191 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw18_six_checked_8) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_9) (PatternContext.evidence raw18_six_checked_10))) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_11) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_12) (PatternContext.evidence raw18_six_checked_13))))
theorem raw18_chunk_evidence_4 : raw18UniformArc24Context4.E raw18ChunkNode4 :=
  PatternContext.step (ctx:=raw18UniformArc24Context4) raw18_chunk_children_4 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw18_six_checked_2) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_3) (PatternContext.evidence raw18_six_checked_4))) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_5) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_6) (PatternContext.evidence raw18_six_checked_7))))
theorem raw18_chunk_evidence_3 : raw18UniformArc24Context3.E raw18ChunkNode3 :=
  PatternContext.step (ctx:=raw18UniformArc24Context3) raw18_chunk_children_3 (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_4) (refinementEvidence_singleton raw18_chunk_evidence_191))
theorem raw18_chunk_evidence_2 : raw18UniformArc24Context2.E raw18ChunkNode2 :=
  PatternContext.step (ctx:=raw18UniformArc24Context2) raw18_chunk_children_2 (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_3) (refinementEvidence_singleton raw18_chunk_evidence_378))
theorem raw18_chunk_evidence_1 : raw18UniformArc24Context1.E raw18ChunkNode1 :=
  PatternContext.step (ctx:=raw18UniformArc24Context1) raw18_chunk_children_1 (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_2) (PatternContext.evidence raw18_six_checked_1))
theorem raw18_chunk_evidence_0 : raw18UniformArc24Context0.E raw18ChunkNode0 :=
  PatternContext.step (ctx:=raw18UniformArc24Context0) raw18_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_1) (PatternContext.evidence raw18_six_checked_0))
theorem raw18_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch18.target.vertexCount rawPatch18.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw18ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune raw18ChunkSupport0 raw18ChunkPlan0 raw18ChunkNode0 := raw18_chunk_evidence_0
  rw [←raw18_edge_values] at hcert
  exact rawPatch_transition_of_lengthEvidence avoid cover rawPatch18 rawPatch18_positive
    raw18FastNeighbors raw18FastOracle raw18CompactLengthOracle
    raw18_fast_neighbors_valid raw18_fast_oracle_valid raw18_compact_length_summary
    raw18ChunkTargets raw18ChunkSupport0 raw18ChunkPlan0 raw18ChunkNode0
    raw18_chunk_root_support raw18_chunk_root_eq raw18_chunk_plan_valid raw18_chunk_plan_faces hcert f

#print axioms raw18_chunked_transition
end FullTurnCertificate
