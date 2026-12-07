import Raw21ChunkAssembly1

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw21_chunk_evidence_6 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode6 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode6 raw21_chunk_children_6
  intro child hc
  change child∈[raw21ChunkNode7] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_7

theorem raw21_chunk_evidence_5 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode5 raw21_chunk_children_5
  intro child hc
  change child∈[raw21ChunkNode6] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_6

theorem raw21_chunk_evidence_4 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode4 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace4 raw21ChunkPlan5
    raw21ChunkNode4 raw21_chunk_children_4
  intro child hc
  change child∈[raw21ChunkNode5,raw21ChunkNode169,raw21ChunkNode234,raw21ChunkNode271,raw21ChunkNode336,raw21ChunkNode373,raw21ChunkNode466,raw21ChunkNode517,raw21ChunkNode588,raw21ChunkNode615,raw21ChunkNode700,raw21ChunkNode737,raw21ChunkNode822,raw21ChunkNode859,raw21ChunkNode930,raw21ChunkNode957,raw21ChunkNode1050,raw21ChunkNode1101,raw21ChunkNode1154,raw21ChunkNode1183,raw21ChunkNode1212,raw21ChunkNode1269,raw21ChunkNode1294,raw21ChunkNode1333,raw21ChunkNode1386,raw21ChunkNode1409,raw21ChunkNode1462,raw21ChunkNode1485,raw21ChunkNode1524,raw21ChunkNode1537,raw21ChunkNode1594,raw21ChunkNode1619,raw21ChunkNode1648,raw21ChunkNode1701,raw21ChunkNode1730,raw21ChunkNode1757,raw21ChunkNode1774,raw21ChunkNode1807,raw21ChunkNode1828,raw21ChunkNode1871,raw21ChunkNode1898,raw21ChunkNode1935,raw21ChunkNode1974,raw21ChunkNode1999,raw21ChunkNode2038,raw21ChunkNode2075,raw21ChunkNode2100,raw21ChunkNode2143,raw21ChunkNode2170,raw21ChunkNode2191,raw21ChunkNode2224,raw21ChunkNode2245,raw21ChunkNode2272,raw21ChunkNode2289,raw21ChunkNode2332,raw21ChunkNode2371,raw21ChunkNode2422,raw21ChunkNode2469,raw21ChunkNode2528,raw21ChunkNode2583,raw21ChunkNode2642,raw21ChunkNode2691,raw21ChunkNode2742,raw21ChunkNode2783,raw21ChunkNode2826,raw21ChunkNode2865,raw21ChunkNode2888,raw21ChunkNode2909,raw21ChunkNode2998,raw21ChunkNode3087,raw21ChunkNode3180,raw21ChunkNode3269,raw21ChunkNode3358,raw21ChunkNode3425,raw21ChunkNode3472,raw21ChunkNode3519,raw21ChunkNode3646] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_5
  · exact raw21_chunk_evidence_169
  · exact raw21_chunk_evidence_234
  · exact raw21_chunk_evidence_271
  · exact raw21_chunk_evidence_336
  · exact raw21_chunk_evidence_373
  · exact raw21_chunk_evidence_466
  · exact raw21_chunk_evidence_517
  · exact raw21_chunk_evidence_588
  · exact raw21_chunk_evidence_615
  · exact raw21_chunk_evidence_700
  · exact raw21_chunk_evidence_737
  · exact raw21_chunk_evidence_822
  · exact raw21_chunk_evidence_859
  · exact raw21_chunk_evidence_930
  · exact raw21_chunk_evidence_957
  · exact raw21_chunk_evidence_1050
  · exact raw21_chunk_evidence_1101
  · exact raw21_chunk_evidence_1154
  · exact raw21_chunk_evidence_1183
  · exact raw21_chunk_evidence_1212
  · exact raw21_chunk_evidence_1269
  · exact raw21_chunk_evidence_1294
  · exact raw21_chunk_evidence_1333
  · exact raw21_chunk_evidence_1386
  · exact raw21_chunk_evidence_1409
  · exact raw21_chunk_evidence_1462
  · exact raw21_chunk_evidence_1485
  · exact raw21_chunk_evidence_1524
  · exact raw21_chunk_evidence_1537
  · exact raw21_chunk_evidence_1594
  · exact raw21_chunk_evidence_1619
  · exact raw21_chunk_evidence_1648
  · exact raw21_chunk_evidence_1701
  · exact raw21_chunk_evidence_1730
  · exact raw21_chunk_evidence_1757
  · exact raw21_chunk_evidence_1774
  · exact raw21_chunk_evidence_1807
  · exact raw21_chunk_evidence_1828
  · exact raw21_chunk_evidence_1871
  · exact raw21_chunk_evidence_1898
  · exact raw21_chunk_evidence_1935
  · exact raw21_chunk_evidence_1974
  · exact raw21_chunk_evidence_1999
  · exact raw21_chunk_evidence_2038
  · exact raw21_chunk_evidence_2075
  · exact raw21_chunk_evidence_2100
  · exact raw21_chunk_evidence_2143
  · exact raw21_chunk_evidence_2170
  · exact raw21_chunk_evidence_2191
  · exact raw21_chunk_evidence_2224
  · exact raw21_chunk_evidence_2245
  · exact raw21_chunk_evidence_2272
  · exact raw21_chunk_evidence_2289
  · exact raw21_chunk_evidence_2332
  · exact raw21_chunk_evidence_2371
  · exact raw21_chunk_evidence_2422
  · exact raw21_chunk_evidence_2469
  · exact raw21_chunk_evidence_2528
  · exact raw21_chunk_evidence_2583
  · exact raw21_chunk_evidence_2642
  · exact raw21_chunk_evidence_2691
  · exact raw21_chunk_evidence_2742
  · exact raw21_chunk_evidence_2783
  · exact raw21_chunk_evidence_2826
  · exact raw21_chunk_evidence_2865
  · exact raw21_chunk_evidence_2888
  · exact raw21_chunk_evidence_2909
  · exact raw21_chunk_evidence_2998
  · exact raw21_chunk_evidence_3087
  · exact raw21_chunk_evidence_3180
  · exact raw21_chunk_evidence_3269
  · exact raw21_chunk_evidence_3358
  · exact raw21_chunk_evidence_3425
  · exact raw21_chunk_evidence_3472
  · exact raw21_chunk_evidence_3519
  · exact raw21_chunk_evidence_3646

theorem raw21_chunk_evidence_3 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport3 raw21ChunkPlan3 raw21ChunkNode3 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace3 raw21ChunkPlan4
    raw21ChunkNode3 raw21_chunk_children_3
  intro child hc
  change child∈[raw21ChunkNode4,raw21ChunkNode3759,raw21ChunkNode3794,raw21ChunkNode3811,raw21ChunkNode3824,raw21ChunkNode3847,raw21ChunkNode3855,raw21ChunkNode3891,raw21ChunkNode3927,raw21ChunkNode3947,raw21ChunkNode3972] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_4
  · exact raw21_chunk_evidence_3759
  · exact raw21_chunk_evidence_3794
  · exact raw21_chunk_evidence_3811
  · exact raw21_chunk_evidence_3824
  · exact raw21_chunk_evidence_3847
  · exact raw21_chunk_evidence_3855
  · exact raw21_chunk_evidence_3891
  · exact raw21_chunk_evidence_3927
  · exact raw21_chunk_evidence_3947
  · exact raw21_chunk_evidence_3972

theorem raw21_chunk_evidence_2 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode2 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace2 raw21ChunkPlan3
    raw21ChunkNode2 raw21_chunk_children_2
  intro child hc
  change child∈[raw21ChunkNode3,raw21ChunkNode4056,raw21ChunkNode4063,raw21ChunkNode4070] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_3
  · exact raw21_chunk_evidence_4056
  · exact raw21_chunk_evidence_4063
  · exact raw21_chunk_evidence_4070

theorem raw21_chunk_evidence_1 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport1 raw21ChunkPlan1 raw21ChunkNode1 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace1 raw21ChunkPlan2
    raw21ChunkNode1 raw21_chunk_children_1
  intro child hc
  change child∈[raw21ChunkNode2,raw21ChunkNode4083,raw21ChunkNode4120,raw21ChunkNode4139,raw21ChunkNode4152,raw21ChunkNode4162,raw21ChunkNode4175,raw21ChunkNode4180,raw21ChunkNode4190,raw21ChunkNode4200,raw21ChunkNode4213,raw21ChunkNode4234,raw21ChunkNode4245,raw21ChunkNode4250,raw21ChunkNode4281,raw21ChunkNode4312,raw21ChunkNode4325,raw21ChunkNode4339,raw21ChunkNode4356,raw21ChunkNode4369,raw21ChunkNode4394,raw21ChunkNode4419,raw21ChunkNode4455] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_2
  · exact raw21_chunk_evidence_4083
  · exact raw21_chunk_evidence_4120
  · exact raw21_chunk_evidence_4139
  · exact raw21_chunk_evidence_4152
  · exact raw21_chunk_evidence_4162
  · exact raw21_chunk_evidence_4175
  · exact raw21_chunk_evidence_4180
  · exact raw21_chunk_evidence_4190
  · exact raw21_chunk_evidence_4200
  · exact raw21_chunk_evidence_4213
  · exact raw21_chunk_evidence_4234
  · exact raw21_chunk_evidence_4245
  · exact raw21_chunk_evidence_4250
  · exact raw21_chunk_evidence_4281
  · exact raw21_chunk_evidence_4312
  · exact raw21_chunk_evidence_4325
  · exact raw21_chunk_evidence_4339
  · exact raw21_chunk_evidence_4356
  · exact raw21_chunk_evidence_4369
  · exact raw21_chunk_evidence_4394
  · exact raw21_chunk_evidence_4419
  · exact raw21_chunk_evidence_4455

theorem raw21_chunk_evidence_0 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport0 raw21ChunkPlan0 raw21ChunkNode0 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace0 raw21ChunkPlan1
    raw21ChunkNode0 raw21_chunk_children_0
  intro child hc
  change child∈[raw21ChunkNode1,raw21ChunkNode4517,raw21ChunkNode6604] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw21_chunk_evidence_1
  · exact raw21_chunk_evidence_4517
  · exact raw21_chunk_evidence_6604

theorem raw21_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch21.target.vertexCount rawPatch21.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw21ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert := raw21_chunk_evidence_0
  rw [←raw21_edge_values] at hcert
  exact rawPatch_transition_of_lengthEvidence avoid cover rawPatch21 rawPatch21_positive
    raw21FastNeighbors raw21FastOracle raw21CompactLengthOracle
    raw21_fast_neighbors_valid raw21_fast_oracle_valid raw21_compact_length_summary
    raw21ChunkTargets raw21ChunkSupport0 raw21ChunkPlan0 raw21ChunkNode0
    raw21_chunk_root_support raw21_chunk_root_eq raw21_chunk_plan_valid raw21_chunk_plan_faces hcert f

#print axioms raw21_chunked_transition
end FullTurnCertificate
