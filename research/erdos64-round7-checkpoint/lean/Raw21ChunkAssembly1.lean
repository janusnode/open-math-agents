import Raw21ChunkAssembly0

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw21_chunk_evidence_2998 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2998 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode2998 raw21_chunk_children_2998
  intro child hc
  change child∈[raw21ChunkNode2999] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_2999

theorem raw21_chunk_evidence_2911 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode2911 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode2911 raw21_chunk_children_2911
  intro child hc
  change child∈[raw21ChunkNode2912,raw21ChunkNode2956,raw21ChunkNode2996] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw21_chunk_evidence_2912
  · exact raw21_chunk_evidence_2956
  · exact raw21_chunk_evidence_2996

theorem raw21_chunk_evidence_2910 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode2910 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode2910 raw21_chunk_children_2910
  intro child hc
  change child∈[raw21ChunkNode2911] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_2911

theorem raw21_chunk_evidence_2909 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2909 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode2909 raw21_chunk_children_2909
  intro child hc
  change child∈[raw21ChunkNode2910] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_2910

theorem raw21_chunk_evidence_2585 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode2585 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode2585 raw21_chunk_children_2585
  intro child hc
  change child∈[raw21ChunkNode2586,raw21ChunkNode2616] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw21_chunk_evidence_2586
  · exact raw21_chunk_evidence_2616

theorem raw21_chunk_evidence_2584 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode2584 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode2584 raw21_chunk_children_2584
  intro child hc
  change child∈[raw21ChunkNode2585] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_2585

theorem raw21_chunk_evidence_2583 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2583 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode2583 raw21_chunk_children_2583
  intro child hc
  change child∈[raw21ChunkNode2584] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_2584

theorem raw21_chunk_evidence_2530 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode2530 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode2530 raw21_chunk_children_2530
  intro child hc
  change child∈[raw21ChunkNode2531,raw21ChunkNode2559] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw21_chunk_evidence_2531
  · exact raw21_chunk_evidence_2559

theorem raw21_chunk_evidence_2529 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode2529 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode2529 raw21_chunk_children_2529
  intro child hc
  change child∈[raw21ChunkNode2530] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_2530

theorem raw21_chunk_evidence_2528 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2528 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode2528 raw21_chunk_children_2528
  intro child hc
  change child∈[raw21ChunkNode2529] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_2529

theorem raw21_chunk_evidence_2471 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode2471 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode2471 raw21_chunk_children_2471
  intro child hc
  change child∈[raw21ChunkNode2472,raw21ChunkNode2502] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw21_chunk_evidence_2472
  · exact raw21_chunk_evidence_2502

theorem raw21_chunk_evidence_2470 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode2470 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode2470 raw21_chunk_children_2470
  intro child hc
  change child∈[raw21ChunkNode2471] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_2471

theorem raw21_chunk_evidence_2469 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2469 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode2469 raw21_chunk_children_2469
  intro child hc
  change child∈[raw21ChunkNode2470] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_2470

theorem raw21_chunk_evidence_1539 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode1539 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode1539 raw21_chunk_children_1539
  intro child hc
  change child∈[raw21ChunkNode1540,raw21ChunkNode1568] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw21_chunk_evidence_1540
  · exact raw21_chunk_evidence_1568

theorem raw21_chunk_evidence_1538 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode1538 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode1538 raw21_chunk_children_1538
  intro child hc
  change child∈[raw21ChunkNode1539] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_1539

theorem raw21_chunk_evidence_1537 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode1537 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode1537 raw21_chunk_children_1537
  intro child hc
  change child∈[raw21ChunkNode1538] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_1538

theorem raw21_chunk_evidence_1214 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode1214 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode1214 raw21_chunk_children_1214
  intro child hc
  change child∈[raw21ChunkNode1215,raw21ChunkNode1243] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw21_chunk_evidence_1215
  · exact raw21_chunk_evidence_1243

theorem raw21_chunk_evidence_1213 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode1213 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode1213 raw21_chunk_children_1213
  intro child hc
  change child∈[raw21ChunkNode1214] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_1214

theorem raw21_chunk_evidence_1212 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode1212 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode1212 raw21_chunk_children_1212
  intro child hc
  change child∈[raw21ChunkNode1213] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_1213

theorem raw21_chunk_evidence_959 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode959 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode959 raw21_chunk_children_959
  intro child hc
  change child∈[raw21ChunkNode960,raw21ChunkNode1005] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw21_chunk_evidence_960
  · exact raw21_chunk_evidence_1005

theorem raw21_chunk_evidence_958 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode958 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode958 raw21_chunk_children_958
  intro child hc
  change child∈[raw21ChunkNode959] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_959

theorem raw21_chunk_evidence_957 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode957 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode957 raw21_chunk_children_957
  intro child hc
  change child∈[raw21ChunkNode958] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_958

theorem raw21_chunk_evidence_861 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode861 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode861 raw21_chunk_children_861
  intro child hc
  change child∈[raw21ChunkNode862,raw21ChunkNode896] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw21_chunk_evidence_862
  · exact raw21_chunk_evidence_896

theorem raw21_chunk_evidence_860 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode860 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode860 raw21_chunk_children_860
  intro child hc
  change child∈[raw21ChunkNode861] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_861

theorem raw21_chunk_evidence_859 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode859 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode859 raw21_chunk_children_859
  intro child hc
  change child∈[raw21ChunkNode860] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_860

theorem raw21_chunk_evidence_739 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode739 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode739 raw21_chunk_children_739
  intro child hc
  change child∈[raw21ChunkNode740,raw21ChunkNode781] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw21_chunk_evidence_740
  · exact raw21_chunk_evidence_781

theorem raw21_chunk_evidence_738 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode738 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode738 raw21_chunk_children_738
  intro child hc
  change child∈[raw21ChunkNode739] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_739

theorem raw21_chunk_evidence_737 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode737 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode737 raw21_chunk_children_737
  intro child hc
  change child∈[raw21ChunkNode738] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_738

theorem raw21_chunk_evidence_617 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode617 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode617 raw21_chunk_children_617
  intro child hc
  change child∈[raw21ChunkNode618,raw21ChunkNode659] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw21_chunk_evidence_618
  · exact raw21_chunk_evidence_659

theorem raw21_chunk_evidence_616 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode616 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode616 raw21_chunk_children_616
  intro child hc
  change child∈[raw21ChunkNode617] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_617

theorem raw21_chunk_evidence_615 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode615 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode615 raw21_chunk_children_615
  intro child hc
  change child∈[raw21ChunkNode616] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_616

theorem raw21_chunk_evidence_519 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode519 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode519 raw21_chunk_children_519
  intro child hc
  change child∈[raw21ChunkNode520,raw21ChunkNode554] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw21_chunk_evidence_520
  · exact raw21_chunk_evidence_554

theorem raw21_chunk_evidence_518 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode518 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode518 raw21_chunk_children_518
  intro child hc
  change child∈[raw21ChunkNode519] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_519

theorem raw21_chunk_evidence_517 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode517 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode517 raw21_chunk_children_517
  intro child hc
  change child∈[raw21ChunkNode518] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_518

theorem raw21_chunk_evidence_375 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode375 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode375 raw21_chunk_children_375
  intro child hc
  change child∈[raw21ChunkNode376,raw21ChunkNode421] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw21_chunk_evidence_376
  · exact raw21_chunk_evidence_421

theorem raw21_chunk_evidence_374 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode374 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode374 raw21_chunk_children_374
  intro child hc
  change child∈[raw21ChunkNode375] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_375

theorem raw21_chunk_evidence_373 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode373 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode373 raw21_chunk_children_373
  intro child hc
  change child∈[raw21ChunkNode374] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_374

theorem raw21_chunk_evidence_274 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode274 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode274 raw21_chunk_children_274
  intro child hc
  change child∈[raw21ChunkNode275,raw21ChunkNode276,raw21ChunkNode277,raw21ChunkNode278,raw21ChunkNode279,raw21ChunkNode280,raw21ChunkNode281,raw21ChunkNode282,raw21ChunkNode283,raw21ChunkNode284,raw21ChunkNode285,raw21ChunkNode286,raw21ChunkNode287,raw21ChunkNode288,raw21ChunkNode289,raw21ChunkNode290,raw21ChunkNode291,raw21ChunkNode292,raw21ChunkNode293,raw21ChunkNode294,raw21ChunkNode295,raw21ChunkNode296,raw21ChunkNode297,raw21ChunkNode298,raw21ChunkNode299,raw21ChunkNode300,raw21ChunkNode301,raw21ChunkNode302,raw21ChunkNode303,raw21ChunkNode304,raw21ChunkNode305,raw21ChunkNode306,raw21ChunkNode307,raw21ChunkNode308,raw21ChunkNode309,raw21ChunkNode310,raw21ChunkNode311,raw21ChunkNode312,raw21ChunkNode313,raw21ChunkNode314,raw21ChunkNode315,raw21ChunkNode316,raw21ChunkNode317,raw21ChunkNode318,raw21ChunkNode319,raw21ChunkNode320,raw21ChunkNode321,raw21ChunkNode322,raw21ChunkNode323,raw21ChunkNode324,raw21ChunkNode325,raw21ChunkNode326,raw21ChunkNode327,raw21ChunkNode328,raw21ChunkNode329,raw21ChunkNode330,raw21ChunkNode331,raw21ChunkNode332,raw21ChunkNode333,raw21ChunkNode334,raw21ChunkNode335] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_275
  · exact raw21_chunk_evidence_276
  · exact raw21_chunk_evidence_277
  · exact raw21_chunk_evidence_278
  · exact raw21_chunk_evidence_279
  · exact raw21_chunk_evidence_280
  · exact raw21_chunk_evidence_281
  · exact raw21_chunk_evidence_282
  · exact raw21_chunk_evidence_283
  · exact raw21_chunk_evidence_284
  · exact raw21_chunk_evidence_285
  · exact raw21_chunk_evidence_286
  · exact raw21_chunk_evidence_287
  · exact raw21_chunk_evidence_288
  · exact raw21_chunk_evidence_289
  · exact raw21_chunk_evidence_290
  · exact raw21_chunk_evidence_291
  · exact raw21_chunk_evidence_292
  · exact raw21_chunk_evidence_293
  · exact raw21_chunk_evidence_294
  · exact raw21_chunk_evidence_295
  · exact raw21_chunk_evidence_296
  · exact raw21_chunk_evidence_297
  · exact raw21_chunk_evidence_298
  · exact raw21_chunk_evidence_299
  · exact raw21_chunk_evidence_300
  · exact raw21_chunk_evidence_301
  · exact raw21_chunk_evidence_302
  · exact raw21_chunk_evidence_303
  · exact raw21_chunk_evidence_304
  · exact raw21_chunk_evidence_305
  · exact raw21_chunk_evidence_306
  · exact raw21_chunk_evidence_307
  · exact raw21_chunk_evidence_308
  · exact raw21_chunk_evidence_309
  · exact raw21_chunk_evidence_310
  · exact raw21_chunk_evidence_311
  · exact raw21_chunk_evidence_312
  · exact raw21_chunk_evidence_313
  · exact raw21_chunk_evidence_314
  · exact raw21_chunk_evidence_315
  · exact raw21_chunk_evidence_316
  · exact raw21_chunk_evidence_317
  · exact raw21_chunk_evidence_318
  · exact raw21_chunk_evidence_319
  · exact raw21_chunk_evidence_320
  · exact raw21_chunk_evidence_321
  · exact raw21_chunk_evidence_322
  · exact raw21_chunk_evidence_323
  · exact raw21_chunk_evidence_324
  · exact raw21_chunk_evidence_325
  · exact raw21_chunk_evidence_326
  · exact raw21_chunk_evidence_327
  · exact raw21_chunk_evidence_328
  · exact raw21_chunk_evidence_329
  · exact raw21_chunk_evidence_330
  · exact raw21_chunk_evidence_331
  · exact raw21_chunk_evidence_332
  · exact raw21_chunk_evidence_333
  · exact raw21_chunk_evidence_334
  · exact raw21_chunk_evidence_335

theorem raw21_chunk_evidence_273 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode273 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode273 raw21_chunk_children_273
  intro child hc
  change child∈[raw21ChunkNode274] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_274

theorem raw21_chunk_evidence_272 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode272 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode272 raw21_chunk_children_272
  intro child hc
  change child∈[raw21ChunkNode273] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_273

theorem raw21_chunk_evidence_271 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode271 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode271 raw21_chunk_children_271
  intro child hc
  change child∈[raw21ChunkNode272] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_272

theorem raw21_chunk_evidence_172 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode172 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode172 raw21_chunk_children_172
  intro child hc
  change child∈[raw21ChunkNode173,raw21ChunkNode174,raw21ChunkNode175,raw21ChunkNode176,raw21ChunkNode177,raw21ChunkNode178,raw21ChunkNode179,raw21ChunkNode180,raw21ChunkNode181,raw21ChunkNode182,raw21ChunkNode183,raw21ChunkNode184,raw21ChunkNode185,raw21ChunkNode186,raw21ChunkNode187,raw21ChunkNode188,raw21ChunkNode189,raw21ChunkNode190,raw21ChunkNode191,raw21ChunkNode192,raw21ChunkNode193,raw21ChunkNode194,raw21ChunkNode195,raw21ChunkNode196,raw21ChunkNode197,raw21ChunkNode198,raw21ChunkNode199,raw21ChunkNode200,raw21ChunkNode201,raw21ChunkNode202,raw21ChunkNode203,raw21ChunkNode204,raw21ChunkNode205,raw21ChunkNode206,raw21ChunkNode207,raw21ChunkNode208,raw21ChunkNode209,raw21ChunkNode210,raw21ChunkNode211,raw21ChunkNode212,raw21ChunkNode213,raw21ChunkNode214,raw21ChunkNode215,raw21ChunkNode216,raw21ChunkNode217,raw21ChunkNode218,raw21ChunkNode219,raw21ChunkNode220,raw21ChunkNode221,raw21ChunkNode222,raw21ChunkNode223,raw21ChunkNode224,raw21ChunkNode225,raw21ChunkNode226,raw21ChunkNode227,raw21ChunkNode228,raw21ChunkNode229,raw21ChunkNode230,raw21ChunkNode231,raw21ChunkNode232,raw21ChunkNode233] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_173
  · exact raw21_chunk_evidence_174
  · exact raw21_chunk_evidence_175
  · exact raw21_chunk_evidence_176
  · exact raw21_chunk_evidence_177
  · exact raw21_chunk_evidence_178
  · exact raw21_chunk_evidence_179
  · exact raw21_chunk_evidence_180
  · exact raw21_chunk_evidence_181
  · exact raw21_chunk_evidence_182
  · exact raw21_chunk_evidence_183
  · exact raw21_chunk_evidence_184
  · exact raw21_chunk_evidence_185
  · exact raw21_chunk_evidence_186
  · exact raw21_chunk_evidence_187
  · exact raw21_chunk_evidence_188
  · exact raw21_chunk_evidence_189
  · exact raw21_chunk_evidence_190
  · exact raw21_chunk_evidence_191
  · exact raw21_chunk_evidence_192
  · exact raw21_chunk_evidence_193
  · exact raw21_chunk_evidence_194
  · exact raw21_chunk_evidence_195
  · exact raw21_chunk_evidence_196
  · exact raw21_chunk_evidence_197
  · exact raw21_chunk_evidence_198
  · exact raw21_chunk_evidence_199
  · exact raw21_chunk_evidence_200
  · exact raw21_chunk_evidence_201
  · exact raw21_chunk_evidence_202
  · exact raw21_chunk_evidence_203
  · exact raw21_chunk_evidence_204
  · exact raw21_chunk_evidence_205
  · exact raw21_chunk_evidence_206
  · exact raw21_chunk_evidence_207
  · exact raw21_chunk_evidence_208
  · exact raw21_chunk_evidence_209
  · exact raw21_chunk_evidence_210
  · exact raw21_chunk_evidence_211
  · exact raw21_chunk_evidence_212
  · exact raw21_chunk_evidence_213
  · exact raw21_chunk_evidence_214
  · exact raw21_chunk_evidence_215
  · exact raw21_chunk_evidence_216
  · exact raw21_chunk_evidence_217
  · exact raw21_chunk_evidence_218
  · exact raw21_chunk_evidence_219
  · exact raw21_chunk_evidence_220
  · exact raw21_chunk_evidence_221
  · exact raw21_chunk_evidence_222
  · exact raw21_chunk_evidence_223
  · exact raw21_chunk_evidence_224
  · exact raw21_chunk_evidence_225
  · exact raw21_chunk_evidence_226
  · exact raw21_chunk_evidence_227
  · exact raw21_chunk_evidence_228
  · exact raw21_chunk_evidence_229
  · exact raw21_chunk_evidence_230
  · exact raw21_chunk_evidence_231
  · exact raw21_chunk_evidence_232
  · exact raw21_chunk_evidence_233

theorem raw21_chunk_evidence_171 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode171 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode171 raw21_chunk_children_171
  intro child hc
  change child∈[raw21ChunkNode172] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_172

theorem raw21_chunk_evidence_170 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode170 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode170 raw21_chunk_children_170
  intro child hc
  change child∈[raw21ChunkNode171] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_171

theorem raw21_chunk_evidence_169 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode169 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode169 raw21_chunk_children_169
  intro child hc
  change child∈[raw21ChunkNode170] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_170

theorem raw21_chunk_evidence_86 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode86 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode86 raw21_chunk_children_86
  intro child hc
  change child∈[raw21ChunkNode87,raw21ChunkNode88,raw21ChunkNode89,raw21ChunkNode90,raw21ChunkNode91,raw21ChunkNode92,raw21ChunkNode93,raw21ChunkNode94,raw21ChunkNode95,raw21ChunkNode96,raw21ChunkNode97,raw21ChunkNode98,raw21ChunkNode99,raw21ChunkNode100,raw21ChunkNode101,raw21ChunkNode102,raw21ChunkNode103,raw21ChunkNode104,raw21ChunkNode105,raw21ChunkNode106,raw21ChunkNode107,raw21ChunkNode108,raw21ChunkNode109,raw21ChunkNode110,raw21ChunkNode111,raw21ChunkNode112,raw21ChunkNode113,raw21ChunkNode114,raw21ChunkNode115,raw21ChunkNode116,raw21ChunkNode117,raw21ChunkNode118,raw21ChunkNode119,raw21ChunkNode120,raw21ChunkNode121,raw21ChunkNode122,raw21ChunkNode123,raw21ChunkNode124,raw21ChunkNode125,raw21ChunkNode126,raw21ChunkNode127,raw21ChunkNode128,raw21ChunkNode129,raw21ChunkNode130,raw21ChunkNode131,raw21ChunkNode132,raw21ChunkNode133,raw21ChunkNode134,raw21ChunkNode135,raw21ChunkNode136,raw21ChunkNode137,raw21ChunkNode138,raw21ChunkNode139,raw21ChunkNode140,raw21ChunkNode141,raw21ChunkNode142,raw21ChunkNode143,raw21ChunkNode144,raw21ChunkNode145,raw21ChunkNode146,raw21ChunkNode147,raw21ChunkNode148,raw21ChunkNode149,raw21ChunkNode150,raw21ChunkNode151,raw21ChunkNode152,raw21ChunkNode153,raw21ChunkNode154,raw21ChunkNode155,raw21ChunkNode156,raw21ChunkNode157,raw21ChunkNode158,raw21ChunkNode159] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_87
  · exact raw21_chunk_evidence_88
  · exact raw21_chunk_evidence_89
  · exact raw21_chunk_evidence_90
  · exact raw21_chunk_evidence_91
  · exact raw21_chunk_evidence_92
  · exact raw21_chunk_evidence_93
  · exact raw21_chunk_evidence_94
  · exact raw21_chunk_evidence_95
  · exact raw21_chunk_evidence_96
  · exact raw21_chunk_evidence_97
  · exact raw21_chunk_evidence_98
  · exact raw21_chunk_evidence_99
  · exact raw21_chunk_evidence_100
  · exact raw21_chunk_evidence_101
  · exact raw21_chunk_evidence_102
  · exact raw21_chunk_evidence_103
  · exact raw21_chunk_evidence_104
  · exact raw21_chunk_evidence_105
  · exact raw21_chunk_evidence_106
  · exact raw21_chunk_evidence_107
  · exact raw21_chunk_evidence_108
  · exact raw21_chunk_evidence_109
  · exact raw21_chunk_evidence_110
  · exact raw21_chunk_evidence_111
  · exact raw21_chunk_evidence_112
  · exact raw21_chunk_evidence_113
  · exact raw21_chunk_evidence_114
  · exact raw21_chunk_evidence_115
  · exact raw21_chunk_evidence_116
  · exact raw21_chunk_evidence_117
  · exact raw21_chunk_evidence_118
  · exact raw21_chunk_evidence_119
  · exact raw21_chunk_evidence_120
  · exact raw21_chunk_evidence_121
  · exact raw21_chunk_evidence_122
  · exact raw21_chunk_evidence_123
  · exact raw21_chunk_evidence_124
  · exact raw21_chunk_evidence_125
  · exact raw21_chunk_evidence_126
  · exact raw21_chunk_evidence_127
  · exact raw21_chunk_evidence_128
  · exact raw21_chunk_evidence_129
  · exact raw21_chunk_evidence_130
  · exact raw21_chunk_evidence_131
  · exact raw21_chunk_evidence_132
  · exact raw21_chunk_evidence_133
  · exact raw21_chunk_evidence_134
  · exact raw21_chunk_evidence_135
  · exact raw21_chunk_evidence_136
  · exact raw21_chunk_evidence_137
  · exact raw21_chunk_evidence_138
  · exact raw21_chunk_evidence_139
  · exact raw21_chunk_evidence_140
  · exact raw21_chunk_evidence_141
  · exact raw21_chunk_evidence_142
  · exact raw21_chunk_evidence_143
  · exact raw21_chunk_evidence_144
  · exact raw21_chunk_evidence_145
  · exact raw21_chunk_evidence_146
  · exact raw21_chunk_evidence_147
  · exact raw21_chunk_evidence_148
  · exact raw21_chunk_evidence_149
  · exact raw21_chunk_evidence_150
  · exact raw21_chunk_evidence_151
  · exact raw21_chunk_evidence_152
  · exact raw21_chunk_evidence_153
  · exact raw21_chunk_evidence_154
  · exact raw21_chunk_evidence_155
  · exact raw21_chunk_evidence_156
  · exact raw21_chunk_evidence_157
  · exact raw21_chunk_evidence_158
  · exact raw21_chunk_evidence_159

theorem raw21_chunk_evidence_8 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode8 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode8 raw21_chunk_children_8
  intro child hc
  change child∈[raw21ChunkNode9,raw21ChunkNode10,raw21ChunkNode11,raw21ChunkNode12,raw21ChunkNode13,raw21ChunkNode14,raw21ChunkNode15,raw21ChunkNode16,raw21ChunkNode17,raw21ChunkNode18,raw21ChunkNode19,raw21ChunkNode20,raw21ChunkNode21,raw21ChunkNode22,raw21ChunkNode23,raw21ChunkNode24,raw21ChunkNode25,raw21ChunkNode26,raw21ChunkNode27,raw21ChunkNode28,raw21ChunkNode29,raw21ChunkNode30,raw21ChunkNode31,raw21ChunkNode32,raw21ChunkNode33,raw21ChunkNode34,raw21ChunkNode35,raw21ChunkNode36,raw21ChunkNode37,raw21ChunkNode38,raw21ChunkNode39,raw21ChunkNode40,raw21ChunkNode41,raw21ChunkNode42,raw21ChunkNode43,raw21ChunkNode44,raw21ChunkNode45,raw21ChunkNode46,raw21ChunkNode47,raw21ChunkNode48,raw21ChunkNode49,raw21ChunkNode50,raw21ChunkNode51,raw21ChunkNode52,raw21ChunkNode53,raw21ChunkNode54,raw21ChunkNode55,raw21ChunkNode56,raw21ChunkNode57,raw21ChunkNode58,raw21ChunkNode59,raw21ChunkNode60,raw21ChunkNode61,raw21ChunkNode62,raw21ChunkNode63,raw21ChunkNode64,raw21ChunkNode65,raw21ChunkNode66,raw21ChunkNode67,raw21ChunkNode68,raw21ChunkNode69,raw21ChunkNode70,raw21ChunkNode71,raw21ChunkNode72,raw21ChunkNode73,raw21ChunkNode74,raw21ChunkNode75,raw21ChunkNode76,raw21ChunkNode77,raw21ChunkNode78,raw21ChunkNode79,raw21ChunkNode80,raw21ChunkNode81,raw21ChunkNode82,raw21ChunkNode83,raw21ChunkNode84,raw21ChunkNode85] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_9
  · exact raw21_chunk_evidence_10
  · exact raw21_chunk_evidence_11
  · exact raw21_chunk_evidence_12
  · exact raw21_chunk_evidence_13
  · exact raw21_chunk_evidence_14
  · exact raw21_chunk_evidence_15
  · exact raw21_chunk_evidence_16
  · exact raw21_chunk_evidence_17
  · exact raw21_chunk_evidence_18
  · exact raw21_chunk_evidence_19
  · exact raw21_chunk_evidence_20
  · exact raw21_chunk_evidence_21
  · exact raw21_chunk_evidence_22
  · exact raw21_chunk_evidence_23
  · exact raw21_chunk_evidence_24
  · exact raw21_chunk_evidence_25
  · exact raw21_chunk_evidence_26
  · exact raw21_chunk_evidence_27
  · exact raw21_chunk_evidence_28
  · exact raw21_chunk_evidence_29
  · exact raw21_chunk_evidence_30
  · exact raw21_chunk_evidence_31
  · exact raw21_chunk_evidence_32
  · exact raw21_chunk_evidence_33
  · exact raw21_chunk_evidence_34
  · exact raw21_chunk_evidence_35
  · exact raw21_chunk_evidence_36
  · exact raw21_chunk_evidence_37
  · exact raw21_chunk_evidence_38
  · exact raw21_chunk_evidence_39
  · exact raw21_chunk_evidence_40
  · exact raw21_chunk_evidence_41
  · exact raw21_chunk_evidence_42
  · exact raw21_chunk_evidence_43
  · exact raw21_chunk_evidence_44
  · exact raw21_chunk_evidence_45
  · exact raw21_chunk_evidence_46
  · exact raw21_chunk_evidence_47
  · exact raw21_chunk_evidence_48
  · exact raw21_chunk_evidence_49
  · exact raw21_chunk_evidence_50
  · exact raw21_chunk_evidence_51
  · exact raw21_chunk_evidence_52
  · exact raw21_chunk_evidence_53
  · exact raw21_chunk_evidence_54
  · exact raw21_chunk_evidence_55
  · exact raw21_chunk_evidence_56
  · exact raw21_chunk_evidence_57
  · exact raw21_chunk_evidence_58
  · exact raw21_chunk_evidence_59
  · exact raw21_chunk_evidence_60
  · exact raw21_chunk_evidence_61
  · exact raw21_chunk_evidence_62
  · exact raw21_chunk_evidence_63
  · exact raw21_chunk_evidence_64
  · exact raw21_chunk_evidence_65
  · exact raw21_chunk_evidence_66
  · exact raw21_chunk_evidence_67
  · exact raw21_chunk_evidence_68
  · exact raw21_chunk_evidence_69
  · exact raw21_chunk_evidence_70
  · exact raw21_chunk_evidence_71
  · exact raw21_chunk_evidence_72
  · exact raw21_chunk_evidence_73
  · exact raw21_chunk_evidence_74
  · exact raw21_chunk_evidence_75
  · exact raw21_chunk_evidence_76
  · exact raw21_chunk_evidence_77
  · exact raw21_chunk_evidence_78
  · exact raw21_chunk_evidence_79
  · exact raw21_chunk_evidence_80
  · exact raw21_chunk_evidence_81
  · exact raw21_chunk_evidence_82
  · exact raw21_chunk_evidence_83
  · exact raw21_chunk_evidence_84
  · exact raw21_chunk_evidence_85

theorem raw21_chunk_evidence_7 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode7 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode7 raw21_chunk_children_7
  intro child hc
  change child∈[raw21ChunkNode8,raw21ChunkNode86,raw21ChunkNode160] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw21_chunk_evidence_8
  · exact raw21_chunk_evidence_86
  · exact raw21_chunk_evidence_160


end FullTurnCertificate
