import Raw20SixPrefixFacts
import Raw20SixFacts
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw20_chunk_evidence_4074 : raw20SixContext4074.E raw20ChunkNode4074 :=
  PatternContext.step (ctx:=raw20SixContext4074) raw20_chunk_children_4074 (PatternContext.evidence raw20_six_checked_39)
theorem raw20_chunk_evidence_4073 : raw20SixContext4073.E raw20ChunkNode4073 :=
  PatternContext.step (ctx:=raw20SixContext4073) raw20_chunk_children_4073 (refinementEvidence_singleton raw20_chunk_evidence_4074)
theorem raw20_chunk_evidence_3936 : raw20SixContext3936.E raw20ChunkNode3936 :=
  PatternContext.step (ctx:=raw20SixContext3936) raw20_chunk_children_3936 (PatternContext.evidence raw20_six_checked_38)
theorem raw20_chunk_evidence_3935 : raw20SixContext3935.E raw20ChunkNode3935 :=
  PatternContext.step (ctx:=raw20SixContext3935) raw20_chunk_children_3935 (refinementEvidence_singleton raw20_chunk_evidence_3936)
theorem raw20_chunk_evidence_3642 : raw20SixContext3642.E raw20ChunkNode3642 :=
  PatternContext.step (ctx:=raw20SixContext3642) raw20_chunk_children_3642 (PatternContext.evidence raw20_six_checked_37)
theorem raw20_chunk_evidence_3641 : raw20SixContext3641.E raw20ChunkNode3641 :=
  PatternContext.step (ctx:=raw20SixContext3641) raw20_chunk_children_3641 (refinementEvidence_singleton raw20_chunk_evidence_3642)
theorem raw20_chunk_evidence_3537 : raw20SixContext3537.E raw20ChunkNode3537 :=
  PatternContext.step (ctx:=raw20SixContext3537) raw20_chunk_children_3537 (PatternContext.evidence raw20_six_checked_36)
theorem raw20_chunk_evidence_3536 : raw20SixContext3536.E raw20ChunkNode3536 :=
  PatternContext.step (ctx:=raw20SixContext3536) raw20_chunk_children_3536 (refinementEvidence_singleton raw20_chunk_evidence_3537)
theorem raw20_chunk_evidence_3432 : raw20SixContext3432.E raw20ChunkNode3432 :=
  PatternContext.step (ctx:=raw20SixContext3432) raw20_chunk_children_3432 (PatternContext.evidence raw20_six_checked_35)
theorem raw20_chunk_evidence_3431 : raw20SixContext3431.E raw20ChunkNode3431 :=
  PatternContext.step (ctx:=raw20SixContext3431) raw20_chunk_children_3431 (refinementEvidence_singleton raw20_chunk_evidence_3432)
theorem raw20_chunk_evidence_2970 : raw20SixContext2970.E raw20ChunkNode2970 :=
  PatternContext.step (ctx:=raw20SixContext2970) raw20_chunk_children_2970 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_33) (PatternContext.evidence raw20_six_checked_34))
theorem raw20_chunk_evidence_2969 : raw20SixContext2969.E raw20ChunkNode2969 :=
  PatternContext.step (ctx:=raw20SixContext2969) raw20_chunk_children_2969 (refinementEvidence_singleton raw20_chunk_evidence_2970)
theorem raw20_chunk_evidence_2968 : raw20SixContext2968.E raw20ChunkNode2968 :=
  PatternContext.step (ctx:=raw20SixContext2968) raw20_chunk_children_2968 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2969) (PatternContext.evidence raw20_six_checked_29)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_30) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3431) (refinementEvidence_singleton raw20_chunk_evidence_3536)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3641) (PatternContext.evidence raw20_six_checked_31)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_32) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3935) (refinementEvidence_singleton raw20_chunk_evidence_4073)))))
theorem raw20_chunk_evidence_2967 : raw20SixContext2967.E raw20ChunkNode2967 :=
  PatternContext.step (ctx:=raw20SixContext2967) raw20_chunk_children_2967 (refinementEvidence_singleton raw20_chunk_evidence_2968)
theorem raw20_chunk_evidence_2966 : raw20SixContext2966.E raw20ChunkNode2966 :=
  PatternContext.step (ctx:=raw20SixContext2966) raw20_chunk_children_2966 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2967) (PatternContext.evidence raw20_six_checked_26)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_27) (PatternContext.evidence raw20_six_checked_28)))
theorem raw20_chunk_evidence_1538 : raw20SixContext1538.E raw20ChunkNode1538 :=
  PatternContext.step (ctx:=raw20SixContext1538) raw20_chunk_children_1538 (PatternContext.evidence raw20_six_checked_25)
theorem raw20_chunk_evidence_1537 : raw20SixContext1537.E raw20ChunkNode1537 :=
  PatternContext.step (ctx:=raw20SixContext1537) raw20_chunk_children_1537 (refinementEvidence_singleton raw20_chunk_evidence_1538)
theorem raw20_chunk_evidence_1376 : raw20SixContext1376.E raw20ChunkNode1376 :=
  PatternContext.step (ctx:=raw20SixContext1376) raw20_chunk_children_1376 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_23) (PatternContext.evidence raw20_six_checked_24))
theorem raw20_chunk_evidence_1375 : raw20SixContext1375.E raw20ChunkNode1375 :=
  PatternContext.step (ctx:=raw20SixContext1375) raw20_chunk_children_1375 (refinementEvidence_singleton raw20_chunk_evidence_1376)
theorem raw20_chunk_evidence_1245 : raw20SixContext1245.E raw20ChunkNode1245 :=
  PatternContext.step (ctx:=raw20SixContext1245) raw20_chunk_children_1245 (PatternContext.evidence raw20_six_checked_22)
theorem raw20_chunk_evidence_1244 : raw20SixContext1244.E raw20ChunkNode1244 :=
  PatternContext.step (ctx:=raw20SixContext1244) raw20_chunk_children_1244 (refinementEvidence_singleton raw20_chunk_evidence_1245)
theorem raw20_chunk_evidence_1163 : raw20SixContext1163.E raw20ChunkNode1163 :=
  PatternContext.step (ctx:=raw20SixContext1163) raw20_chunk_children_1163 (PatternContext.evidence raw20_six_checked_21)
theorem raw20_chunk_evidence_1162 : raw20SixContext1162.E raw20ChunkNode1162 :=
  PatternContext.step (ctx:=raw20SixContext1162) raw20_chunk_children_1162 (refinementEvidence_singleton raw20_chunk_evidence_1163)
theorem raw20_chunk_evidence_1061 : raw20SixContext1061.E raw20ChunkNode1061 :=
  PatternContext.step (ctx:=raw20SixContext1061) raw20_chunk_children_1061 (PatternContext.evidence raw20_six_checked_20)
theorem raw20_chunk_evidence_1060 : raw20SixContext1060.E raw20ChunkNode1060 :=
  PatternContext.step (ctx:=raw20SixContext1060) raw20_chunk_children_1060 (refinementEvidence_singleton raw20_chunk_evidence_1061)
theorem raw20_chunk_evidence_950 : raw20SixContext950.E raw20ChunkNode950 :=
  PatternContext.step (ctx:=raw20SixContext950) raw20_chunk_children_950 (PatternContext.evidence raw20_six_checked_19)
theorem raw20_chunk_evidence_949 : raw20SixContext949.E raw20ChunkNode949 :=
  PatternContext.step (ctx:=raw20SixContext949) raw20_chunk_children_949 (refinementEvidence_singleton raw20_chunk_evidence_950)
theorem raw20_chunk_evidence_833 : raw20SixContext833.E raw20ChunkNode833 :=
  PatternContext.step (ctx:=raw20SixContext833) raw20_chunk_children_833 (PatternContext.evidence raw20_six_checked_18)
theorem raw20_chunk_evidence_832 : raw20SixContext832.E raw20ChunkNode832 :=
  PatternContext.step (ctx:=raw20SixContext832) raw20_chunk_children_832 (refinementEvidence_singleton raw20_chunk_evidence_833)
theorem raw20_chunk_evidence_343 : raw20SixContext343.E raw20ChunkNode343 :=
  PatternContext.step (ctx:=raw20SixContext343) raw20_chunk_children_343 (PatternContext.evidence raw20_six_checked_17)
theorem raw20_chunk_evidence_342 : raw20SixContext342.E raw20ChunkNode342 :=
  PatternContext.step (ctx:=raw20SixContext342) raw20_chunk_children_342 (refinementEvidence_singleton raw20_chunk_evidence_343)
theorem raw20_chunk_evidence_25 : raw20SixContext25.E raw20ChunkNode25 :=
  PatternContext.step (ctx:=raw20SixContext25) raw20_chunk_children_25 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_15) (PatternContext.evidence raw20_six_checked_16))
theorem raw20_chunk_evidence_24 : raw20SixContext24.E raw20ChunkNode24 :=
  PatternContext.step (ctx:=raw20SixContext24) raw20_chunk_children_24 (refinementEvidence_singleton raw20_chunk_evidence_25)
theorem raw20_chunk_evidence_23 : raw20SixContext23.E raw20ChunkNode23 :=
  PatternContext.step (ctx:=raw20SixContext23) raw20_chunk_children_23 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_24) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_9) (refinementEvidence_singleton raw20_chunk_evidence_342))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_six_checked_10) (PatternContext.evidence raw20_six_checked_11)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_12) (PatternContext.evidence raw20_six_checked_13)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_832) (refinementEvidence_singleton raw20_chunk_evidence_949)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1060) (refinementEvidence_singleton raw20_chunk_evidence_1162))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1244) (PatternContext.evidence raw20_six_checked_14)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1375) (refinementEvidence_singleton raw20_chunk_evidence_1537)))))
theorem raw20_chunk_evidence_2 : raw20SixContext2.E raw20ChunkNode2 :=
  PatternContext.step (ctx:=raw20SixContext2) raw20_chunk_children_2 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_7) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_23) (PatternContext.evidence raw20_six_checked_8)))
theorem raw20_chunk_evidence_1 : raw20SixContext1.E raw20ChunkNode1 :=
  PatternContext.step (ctx:=raw20SixContext1) raw20_chunk_children_1 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_1) (PatternContext.evidence raw20_six_checked_2))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_six_checked_3) (PatternContext.evidence raw20_six_checked_4)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_5) (PatternContext.evidence raw20_six_checked_6))))
theorem raw20_chunk_evidence_0 : raw20SixContext0.E raw20ChunkNode0 :=
  PatternContext.step (ctx:=raw20SixContext0) raw20_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2966) (PatternContext.evidence raw20_six_checked_0)))
theorem raw20_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch20.target.vertexCount rawPatch20.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw20ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune raw20ChunkSupport0 raw20ChunkPlan0 raw20ChunkNode0 := raw20_chunk_evidence_0
  rw [←raw20_edge_values] at hcert
  exact rawPatch_transition_of_lengthEvidence avoid cover rawPatch20 rawPatch20_positive
    raw20FastNeighbors raw20FastOracle raw20CompactLengthOracle
    raw20_fast_neighbors_valid raw20_fast_oracle_valid raw20_compact_length_summary
    raw20ChunkTargets raw20ChunkSupport0 raw20ChunkPlan0 raw20ChunkNode0
    raw20_chunk_root_support raw20_chunk_root_eq raw20_chunk_plan_valid raw20_chunk_plan_faces hcert f

#print axioms raw20_chunked_transition
end FullTurnCertificate
