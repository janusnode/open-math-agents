import Raw14ChunkPrefixFacts
import Raw14ChunkFacts0
import Raw14ChunkFacts1
import Raw14ChunkFacts2
import Raw14ChunkFacts3
import Raw14ChunkFacts4
import Raw14ChunkFacts5
import Raw14ChunkFacts6
import Raw14ChunkFacts7
import Raw14ChunkFacts8
import Raw14ChunkFacts9
import Raw14ChunkFacts10
import Raw14ChunkFacts11
import Raw14ChunkFacts12
import Raw14ChunkFacts13
import Raw14ChunkFacts14
import Raw14ChunkFacts15
import Raw14ChunkFacts16
import Raw14ChunkFacts17
import Raw14ChunkFacts18
import Raw14ChunkFacts19
import Raw14ChunkFacts20
import Raw14ChunkFacts21
import Raw14ChunkFacts22
import Raw14ChunkFacts23
import Raw14ChunkFacts24
import Raw14ChunkFacts25
import Raw14ChunkFacts26
import Raw14ChunkFacts27
import Raw14ChunkFacts28
import Raw14ChunkFacts29
import Raw14ChunkFacts30
import Raw14ChunkFacts31
import Raw14ChunkFacts32
import Raw14ChunkFacts33
import Raw14ChunkFacts34
import Raw14ChunkFacts35
import Raw14ChunkFacts36
import Raw14ChunkFacts37

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem raw14_chunk_evidence_1052 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1052 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace3 raw14ChunkPlan4
    raw14ChunkNode1052 raw14_chunk_children_1052
  intro child hc
  change child∈[raw14ChunkNode1053,raw14ChunkNode1060,raw14ChunkNode1065,raw14ChunkNode1070,raw14ChunkNode1075,raw14ChunkNode1080,raw14ChunkNode1085,raw14ChunkNode1090,raw14ChunkNode1095,raw14ChunkNode1100,raw14ChunkNode1105,raw14ChunkNode1110,raw14ChunkNode1115,raw14ChunkNode1120,raw14ChunkNode1125,raw14ChunkNode1130,raw14ChunkNode1135,raw14ChunkNode1140,raw14ChunkNode1145,raw14ChunkNode1150,raw14ChunkNode1155,raw14ChunkNode1160,raw14ChunkNode1165,raw14ChunkNode1170,raw14ChunkNode1175,raw14ChunkNode1180,raw14ChunkNode1185,raw14ChunkNode1190,raw14ChunkNode1195,raw14ChunkNode1200,raw14ChunkNode1205,raw14ChunkNode1210,raw14ChunkNode1215,raw14ChunkNode1220,raw14ChunkNode1225,raw14ChunkNode1230,raw14ChunkNode1237] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw14_chunk_evidence_1053
  · exact raw14_chunk_evidence_1060
  · exact raw14_chunk_evidence_1065
  · exact raw14_chunk_evidence_1070
  · exact raw14_chunk_evidence_1075
  · exact raw14_chunk_evidence_1080
  · exact raw14_chunk_evidence_1085
  · exact raw14_chunk_evidence_1090
  · exact raw14_chunk_evidence_1095
  · exact raw14_chunk_evidence_1100
  · exact raw14_chunk_evidence_1105
  · exact raw14_chunk_evidence_1110
  · exact raw14_chunk_evidence_1115
  · exact raw14_chunk_evidence_1120
  · exact raw14_chunk_evidence_1125
  · exact raw14_chunk_evidence_1130
  · exact raw14_chunk_evidence_1135
  · exact raw14_chunk_evidence_1140
  · exact raw14_chunk_evidence_1145
  · exact raw14_chunk_evidence_1150
  · exact raw14_chunk_evidence_1155
  · exact raw14_chunk_evidence_1160
  · exact raw14_chunk_evidence_1165
  · exact raw14_chunk_evidence_1170
  · exact raw14_chunk_evidence_1175
  · exact raw14_chunk_evidence_1180
  · exact raw14_chunk_evidence_1185
  · exact raw14_chunk_evidence_1190
  · exact raw14_chunk_evidence_1195
  · exact raw14_chunk_evidence_1200
  · exact raw14_chunk_evidence_1205
  · exact raw14_chunk_evidence_1210
  · exact raw14_chunk_evidence_1215
  · exact raw14_chunk_evidence_1220
  · exact raw14_chunk_evidence_1225
  · exact raw14_chunk_evidence_1230
  · exact raw14_chunk_evidence_1237

theorem raw14_chunk_evidence_1051 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14ChunkNode1051 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace2 raw14ChunkPlan3
    raw14ChunkNode1051 raw14_chunk_children_1051
  intro child hc
  change child∈[raw14ChunkNode1052,raw14ChunkNode1242,raw14ChunkNode1248,raw14ChunkNode1254,raw14ChunkNode1280,raw14ChunkNode1291,raw14ChunkNode1302,raw14ChunkNode1313,raw14ChunkNode1329,raw14ChunkNode1335,raw14ChunkNode1341,raw14ChunkNode1347,raw14ChunkNode1353,raw14ChunkNode1359,raw14ChunkNode1385,raw14ChunkNode1411,raw14ChunkNode1427,raw14ChunkNode1438,raw14ChunkNode1449,raw14ChunkNode1455,raw14ChunkNode1461,raw14ChunkNode1467,raw14ChunkNode1523] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw14_chunk_evidence_1052
  · exact raw14_chunk_evidence_1242
  · exact raw14_chunk_evidence_1248
  · exact raw14_chunk_evidence_1254
  · exact raw14_chunk_evidence_1280
  · exact raw14_chunk_evidence_1291
  · exact raw14_chunk_evidence_1302
  · exact raw14_chunk_evidence_1313
  · exact raw14_chunk_evidence_1329
  · exact raw14_chunk_evidence_1335
  · exact raw14_chunk_evidence_1341
  · exact raw14_chunk_evidence_1347
  · exact raw14_chunk_evidence_1353
  · exact raw14_chunk_evidence_1359
  · exact raw14_chunk_evidence_1385
  · exact raw14_chunk_evidence_1411
  · exact raw14_chunk_evidence_1427
  · exact raw14_chunk_evidence_1438
  · exact raw14_chunk_evidence_1449
  · exact raw14_chunk_evidence_1455
  · exact raw14_chunk_evidence_1461
  · exact raw14_chunk_evidence_1467
  · exact raw14_chunk_evidence_1523

theorem raw14_chunk_evidence_1050 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport1 raw14ChunkPlan1 raw14ChunkNode1050 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace1 raw14ChunkPlan2
    raw14ChunkNode1050 raw14_chunk_children_1050
  intro child hc
  change child∈[raw14ChunkNode1051,raw14ChunkNode1534,raw14ChunkNode1541,raw14ChunkNode1554,raw14ChunkNode1567] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact raw14_chunk_evidence_1051
  · exact raw14_chunk_evidence_1534
  · exact raw14_chunk_evidence_1541
  · exact raw14_chunk_evidence_1554
  · exact raw14_chunk_evidence_1567

theorem raw14_chunk_evidence_3 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode3 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace3 raw14ChunkPlan4
    raw14ChunkNode3 raw14_chunk_children_3
  intro child hc
  change child∈[raw14ChunkNode4,raw14ChunkNode16,raw14ChunkNode25,raw14ChunkNode34,raw14ChunkNode43,raw14ChunkNode52,raw14ChunkNode61,raw14ChunkNode68,raw14ChunkNode77,raw14ChunkNode84,raw14ChunkNode93,raw14ChunkNode100,raw14ChunkNode109,raw14ChunkNode116,raw14ChunkNode125,raw14ChunkNode132,raw14ChunkNode141,raw14ChunkNode148,raw14ChunkNode155,raw14ChunkNode162,raw14ChunkNode169,raw14ChunkNode176,raw14ChunkNode183,raw14ChunkNode190,raw14ChunkNode197,raw14ChunkNode204,raw14ChunkNode211,raw14ChunkNode218,raw14ChunkNode225,raw14ChunkNode232,raw14ChunkNode239,raw14ChunkNode246,raw14ChunkNode253,raw14ChunkNode260,raw14ChunkNode267,raw14ChunkNode274,raw14ChunkNode281,raw14ChunkNode288,raw14ChunkNode295,raw14ChunkNode302,raw14ChunkNode309,raw14ChunkNode316,raw14ChunkNode323,raw14ChunkNode330,raw14ChunkNode337,raw14ChunkNode344,raw14ChunkNode351,raw14ChunkNode358,raw14ChunkNode365,raw14ChunkNode372,raw14ChunkNode379,raw14ChunkNode386,raw14ChunkNode393,raw14ChunkNode403,raw14ChunkNode413,raw14ChunkNode420,raw14ChunkNode427,raw14ChunkNode434,raw14ChunkNode444] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw14_chunk_evidence_4
  · exact raw14_chunk_evidence_16
  · exact raw14_chunk_evidence_25
  · exact raw14_chunk_evidence_34
  · exact raw14_chunk_evidence_43
  · exact raw14_chunk_evidence_52
  · exact raw14_chunk_evidence_61
  · exact raw14_chunk_evidence_68
  · exact raw14_chunk_evidence_77
  · exact raw14_chunk_evidence_84
  · exact raw14_chunk_evidence_93
  · exact raw14_chunk_evidence_100
  · exact raw14_chunk_evidence_109
  · exact raw14_chunk_evidence_116
  · exact raw14_chunk_evidence_125
  · exact raw14_chunk_evidence_132
  · exact raw14_chunk_evidence_141
  · exact raw14_chunk_evidence_148
  · exact raw14_chunk_evidence_155
  · exact raw14_chunk_evidence_162
  · exact raw14_chunk_evidence_169
  · exact raw14_chunk_evidence_176
  · exact raw14_chunk_evidence_183
  · exact raw14_chunk_evidence_190
  · exact raw14_chunk_evidence_197
  · exact raw14_chunk_evidence_204
  · exact raw14_chunk_evidence_211
  · exact raw14_chunk_evidence_218
  · exact raw14_chunk_evidence_225
  · exact raw14_chunk_evidence_232
  · exact raw14_chunk_evidence_239
  · exact raw14_chunk_evidence_246
  · exact raw14_chunk_evidence_253
  · exact raw14_chunk_evidence_260
  · exact raw14_chunk_evidence_267
  · exact raw14_chunk_evidence_274
  · exact raw14_chunk_evidence_281
  · exact raw14_chunk_evidence_288
  · exact raw14_chunk_evidence_295
  · exact raw14_chunk_evidence_302
  · exact raw14_chunk_evidence_309
  · exact raw14_chunk_evidence_316
  · exact raw14_chunk_evidence_323
  · exact raw14_chunk_evidence_330
  · exact raw14_chunk_evidence_337
  · exact raw14_chunk_evidence_344
  · exact raw14_chunk_evidence_351
  · exact raw14_chunk_evidence_358
  · exact raw14_chunk_evidence_365
  · exact raw14_chunk_evidence_372
  · exact raw14_chunk_evidence_379
  · exact raw14_chunk_evidence_386
  · exact raw14_chunk_evidence_393
  · exact raw14_chunk_evidence_403
  · exact raw14_chunk_evidence_413
  · exact raw14_chunk_evidence_420
  · exact raw14_chunk_evidence_427
  · exact raw14_chunk_evidence_434
  · exact raw14_chunk_evidence_444

theorem raw14_chunk_evidence_2 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14ChunkNode2 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace2 raw14ChunkPlan3
    raw14ChunkNode2 raw14_chunk_children_2
  intro child hc
  change child∈[raw14ChunkNode3,raw14ChunkNode454,raw14ChunkNode471,raw14ChunkNode479,raw14ChunkNode559,raw14ChunkNode595,raw14ChunkNode617,raw14ChunkNode632,raw14ChunkNode675,raw14ChunkNode683,raw14ChunkNode705,raw14ChunkNode713,raw14ChunkNode728,raw14ChunkNode743,raw14ChunkNode786,raw14ChunkNode822,raw14ChunkNode844,raw14ChunkNode859,raw14ChunkNode881,raw14ChunkNode889,raw14ChunkNode897,raw14ChunkNode905,raw14ChunkNode983] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw14_chunk_evidence_3
  · exact raw14_chunk_evidence_454
  · exact raw14_chunk_evidence_471
  · exact raw14_chunk_evidence_479
  · exact raw14_chunk_evidence_559
  · exact raw14_chunk_evidence_595
  · exact raw14_chunk_evidence_617
  · exact raw14_chunk_evidence_632
  · exact raw14_chunk_evidence_675
  · exact raw14_chunk_evidence_683
  · exact raw14_chunk_evidence_705
  · exact raw14_chunk_evidence_713
  · exact raw14_chunk_evidence_728
  · exact raw14_chunk_evidence_743
  · exact raw14_chunk_evidence_786
  · exact raw14_chunk_evidence_822
  · exact raw14_chunk_evidence_844
  · exact raw14_chunk_evidence_859
  · exact raw14_chunk_evidence_881
  · exact raw14_chunk_evidence_889
  · exact raw14_chunk_evidence_897
  · exact raw14_chunk_evidence_905
  · exact raw14_chunk_evidence_983

theorem raw14_chunk_evidence_1 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport1 raw14ChunkPlan1 raw14ChunkNode1 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace1 raw14ChunkPlan2
    raw14ChunkNode1 raw14_chunk_children_1
  intro child hc
  change child∈[raw14ChunkNode2,raw14ChunkNode998,raw14ChunkNode1007,raw14ChunkNode1024,raw14ChunkNode1041] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact raw14_chunk_evidence_2
  · exact raw14_chunk_evidence_998
  · exact raw14_chunk_evidence_1007
  · exact raw14_chunk_evidence_1024
  · exact raw14_chunk_evidence_1041

theorem raw14_chunk_evidence_0 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport0 raw14ChunkPlan0 raw14ChunkNode0 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace0 raw14ChunkPlan1
    raw14ChunkNode0 raw14_chunk_children_0
  intro child hc
  change child∈[raw14ChunkNode1,raw14ChunkNode1050,raw14ChunkNode1574] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw14_chunk_evidence_1
  · exact raw14_chunk_evidence_1050
  · exact raw14_chunk_evidence_1574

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
