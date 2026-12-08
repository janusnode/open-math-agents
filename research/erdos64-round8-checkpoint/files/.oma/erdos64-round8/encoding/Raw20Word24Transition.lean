import Raw20Word24PrefixFacts
import Raw20Word24Facts
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw20_chunk_evidence_4074 : raw20Word24Context4074.E raw20ChunkNode4074 :=
  PatternContext.step (ctx:=raw20Word24Context4074) raw20_chunk_children_4074 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_109) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_110) (PatternContext.evidence raw20_word_checked_111)))
theorem raw20_chunk_evidence_4073 : raw20Word24Context4073.E raw20ChunkNode4073 :=
  PatternContext.step (ctx:=raw20Word24Context4073) raw20_chunk_children_4073 (refinementEvidence_singleton raw20_chunk_evidence_4074)
theorem raw20_chunk_evidence_3936 : raw20Word24Context3936.E raw20ChunkNode3936 :=
  PatternContext.step (ctx:=raw20Word24Context3936) raw20_chunk_children_3936 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_105) (PatternContext.evidence raw20_word_checked_106)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_107) (PatternContext.evidence raw20_word_checked_108)))
theorem raw20_chunk_evidence_3935 : raw20Word24Context3935.E raw20ChunkNode3935 :=
  PatternContext.step (ctx:=raw20Word24Context3935) raw20_chunk_children_3935 (refinementEvidence_singleton raw20_chunk_evidence_3936)
theorem raw20_chunk_evidence_3642 : raw20Word24Context3642.E raw20ChunkNode3642 :=
  PatternContext.step (ctx:=raw20Word24Context3642) raw20_chunk_children_3642 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_102) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_103) (PatternContext.evidence raw20_word_checked_104)))
theorem raw20_chunk_evidence_3641 : raw20Word24Context3641.E raw20ChunkNode3641 :=
  PatternContext.step (ctx:=raw20Word24Context3641) raw20_chunk_children_3641 (refinementEvidence_singleton raw20_chunk_evidence_3642)
theorem raw20_chunk_evidence_3537 : raw20Word24Context3537.E raw20ChunkNode3537 :=
  PatternContext.step (ctx:=raw20Word24Context3537) raw20_chunk_children_3537 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_99) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_100) (PatternContext.evidence raw20_word_checked_101)))
theorem raw20_chunk_evidence_3536 : raw20Word24Context3536.E raw20ChunkNode3536 :=
  PatternContext.step (ctx:=raw20Word24Context3536) raw20_chunk_children_3536 (refinementEvidence_singleton raw20_chunk_evidence_3537)
theorem raw20_chunk_evidence_3432 : raw20Word24Context3432.E raw20ChunkNode3432 :=
  PatternContext.step (ctx:=raw20Word24Context3432) raw20_chunk_children_3432 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_96) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_97) (PatternContext.evidence raw20_word_checked_98)))
theorem raw20_chunk_evidence_3431 : raw20Word24Context3431.E raw20ChunkNode3431 :=
  PatternContext.step (ctx:=raw20Word24Context3431) raw20_chunk_children_3431 (refinementEvidence_singleton raw20_chunk_evidence_3432)
theorem raw20_chunk_evidence_2970 : raw20Word24Context2970.E raw20ChunkNode2970 :=
  PatternContext.step (ctx:=raw20Word24Context2970) raw20_chunk_children_2970 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_91) (PatternContext.evidence raw20_word_checked_92)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_93) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_94) (PatternContext.evidence raw20_word_checked_95))))
theorem raw20_chunk_evidence_2969 : raw20Word24Context2969.E raw20ChunkNode2969 :=
  PatternContext.step (ctx:=raw20Word24Context2969) raw20_chunk_children_2969 (refinementEvidence_singleton raw20_chunk_evidence_2970)
theorem raw20_chunk_evidence_2968 : raw20Word24Context2968.E raw20ChunkNode2968 :=
  PatternContext.step (ctx:=raw20Word24Context2968) raw20_chunk_children_2968 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2969) (PatternContext.evidence raw20_word_checked_81)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_82) (PatternContext.evidence raw20_word_checked_83))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_84) (PatternContext.evidence raw20_word_checked_85)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_86) (PatternContext.evidence raw20_word_checked_87)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3431) (refinementEvidence_singleton raw20_chunk_evidence_3536)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3641) (PatternContext.evidence raw20_word_checked_88))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_89) (PatternContext.evidence raw20_word_checked_90)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3935) (refinementEvidence_singleton raw20_chunk_evidence_4073)))))
theorem raw20_chunk_evidence_2967 : raw20Word24Context2967.E raw20ChunkNode2967 :=
  PatternContext.step (ctx:=raw20Word24Context2967) raw20_chunk_children_2967 (refinementEvidence_singleton raw20_chunk_evidence_2968)
theorem raw20_chunk_evidence_2966 : raw20Word24Context2966.E raw20ChunkNode2966 :=
  PatternContext.step (ctx:=raw20Word24Context2966) raw20_chunk_children_2966 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2967) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_70) (PatternContext.evidence raw20_word_checked_71))) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_72) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_73) (PatternContext.evidence raw20_word_checked_74)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_75) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_76) (PatternContext.evidence raw20_word_checked_77))) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_78) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_79) (PatternContext.evidence raw20_word_checked_80)))))
theorem raw20_chunk_evidence_1538 : raw20Word24Context1538.E raw20ChunkNode1538 :=
  PatternContext.step (ctx:=raw20Word24Context1538) raw20_chunk_children_1538 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_67) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_68) (PatternContext.evidence raw20_word_checked_69)))
theorem raw20_chunk_evidence_1537 : raw20Word24Context1537.E raw20ChunkNode1537 :=
  PatternContext.step (ctx:=raw20Word24Context1537) raw20_chunk_children_1537 (refinementEvidence_singleton raw20_chunk_evidence_1538)
theorem raw20_chunk_evidence_1376 : raw20Word24Context1376.E raw20ChunkNode1376 :=
  PatternContext.step (ctx:=raw20Word24Context1376) raw20_chunk_children_1376 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_62) (PatternContext.evidence raw20_word_checked_63)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_64) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_65) (PatternContext.evidence raw20_word_checked_66))))
theorem raw20_chunk_evidence_1375 : raw20Word24Context1375.E raw20ChunkNode1375 :=
  PatternContext.step (ctx:=raw20Word24Context1375) raw20_chunk_children_1375 (refinementEvidence_singleton raw20_chunk_evidence_1376)
theorem raw20_chunk_evidence_1245 : raw20Word24Context1245.E raw20ChunkNode1245 :=
  PatternContext.step (ctx:=raw20Word24Context1245) raw20_chunk_children_1245 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_59) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_60) (PatternContext.evidence raw20_word_checked_61)))
theorem raw20_chunk_evidence_1244 : raw20Word24Context1244.E raw20ChunkNode1244 :=
  PatternContext.step (ctx:=raw20Word24Context1244) raw20_chunk_children_1244 (refinementEvidence_singleton raw20_chunk_evidence_1245)
theorem raw20_chunk_evidence_1163 : raw20Word24Context1163.E raw20ChunkNode1163 :=
  PatternContext.step (ctx:=raw20Word24Context1163) raw20_chunk_children_1163 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_56) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_57) (PatternContext.evidence raw20_word_checked_58)))
theorem raw20_chunk_evidence_1162 : raw20Word24Context1162.E raw20ChunkNode1162 :=
  PatternContext.step (ctx:=raw20Word24Context1162) raw20_chunk_children_1162 (refinementEvidence_singleton raw20_chunk_evidence_1163)
theorem raw20_chunk_evidence_1061 : raw20Word24Context1061.E raw20ChunkNode1061 :=
  PatternContext.step (ctx:=raw20Word24Context1061) raw20_chunk_children_1061 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_53) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_54) (PatternContext.evidence raw20_word_checked_55)))
theorem raw20_chunk_evidence_1060 : raw20Word24Context1060.E raw20ChunkNode1060 :=
  PatternContext.step (ctx:=raw20Word24Context1060) raw20_chunk_children_1060 (refinementEvidence_singleton raw20_chunk_evidence_1061)
theorem raw20_chunk_evidence_950 : raw20Word24Context950.E raw20ChunkNode950 :=
  PatternContext.step (ctx:=raw20Word24Context950) raw20_chunk_children_950 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_50) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_51) (PatternContext.evidence raw20_word_checked_52)))
theorem raw20_chunk_evidence_949 : raw20Word24Context949.E raw20ChunkNode949 :=
  PatternContext.step (ctx:=raw20Word24Context949) raw20_chunk_children_949 (refinementEvidence_singleton raw20_chunk_evidence_950)
theorem raw20_chunk_evidence_833 : raw20Word24Context833.E raw20ChunkNode833 :=
  PatternContext.step (ctx:=raw20Word24Context833) raw20_chunk_children_833 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_46) (PatternContext.evidence raw20_word_checked_47)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_48) (PatternContext.evidence raw20_word_checked_49)))
theorem raw20_chunk_evidence_832 : raw20Word24Context832.E raw20ChunkNode832 :=
  PatternContext.step (ctx:=raw20Word24Context832) raw20_chunk_children_832 (refinementEvidence_singleton raw20_chunk_evidence_833)
theorem raw20_chunk_evidence_343 : raw20Word24Context343.E raw20ChunkNode343 :=
  PatternContext.step (ctx:=raw20Word24Context343) raw20_chunk_children_343 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_43) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_44) (PatternContext.evidence raw20_word_checked_45)))
theorem raw20_chunk_evidence_342 : raw20Word24Context342.E raw20ChunkNode342 :=
  PatternContext.step (ctx:=raw20Word24Context342) raw20_chunk_children_342 (refinementEvidence_singleton raw20_chunk_evidence_343)
theorem raw20_chunk_evidence_25 : raw20Word24Context25.E raw20ChunkNode25 :=
  PatternContext.step (ctx:=raw20Word24Context25) raw20_chunk_children_25 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_35) (PatternContext.evidence raw20_word_checked_36)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_37) (PatternContext.evidence raw20_word_checked_38))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_39) (PatternContext.evidence raw20_word_checked_40)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_41) (PatternContext.evidence raw20_word_checked_42))))
theorem raw20_chunk_evidence_24 : raw20Word24Context24.E raw20ChunkNode24 :=
  PatternContext.step (ctx:=raw20Word24Context24) raw20_chunk_children_24 (refinementEvidence_singleton raw20_chunk_evidence_25)
theorem raw20_chunk_evidence_23 : raw20Word24Context23.E raw20ChunkNode23 :=
  PatternContext.step (ctx:=raw20Word24Context23) raw20_chunk_children_23 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_24) (PatternContext.evidence raw20_word_checked_25)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_342) (PatternContext.evidence raw20_word_checked_26))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_27) (PatternContext.evidence raw20_word_checked_28)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_29) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_30) (PatternContext.evidence raw20_word_checked_31))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_32) (PatternContext.evidence raw20_word_checked_33)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_832) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_949) (refinementEvidence_singleton raw20_chunk_evidence_1060)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1162) (refinementEvidence_singleton raw20_chunk_evidence_1244)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_34) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1375) (refinementEvidence_singleton raw20_chunk_evidence_1537))))))
theorem raw20_chunk_evidence_2 : raw20Word24Context2.E raw20ChunkNode2 :=
  PatternContext.step (ctx:=raw20Word24Context2) raw20_chunk_children_2 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_23) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_23) (PatternContext.evidence raw20_word_checked_24)))
theorem raw20_chunk_evidence_1 : raw20Word24Context1.E raw20ChunkNode1 :=
  PatternContext.step (ctx:=raw20Word24Context1) raw20_chunk_children_1 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2) (PatternContext.evidence raw20_word_checked_1)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_2) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_3) (PatternContext.evidence raw20_word_checked_4)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_5) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_6) (PatternContext.evidence raw20_word_checked_7))) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_8) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_9) (PatternContext.evidence raw20_word_checked_10))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_11) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_12) (PatternContext.evidence raw20_word_checked_13))) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_14) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_15) (PatternContext.evidence raw20_word_checked_16)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_17) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_18) (PatternContext.evidence raw20_word_checked_19))) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_20) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_21) (PatternContext.evidence raw20_word_checked_22))))))
theorem raw20_chunk_evidence_0 : raw20Word24Context0.E raw20ChunkNode0 :=
  PatternContext.step (ctx:=raw20Word24Context0) raw20_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2966) (PatternContext.evidence raw20_word_checked_0)))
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
