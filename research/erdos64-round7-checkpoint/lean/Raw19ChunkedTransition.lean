import Raw19ChunkPrefixFacts
import Raw19ChunkFacts0
import Raw19ChunkFacts1
import Raw19ChunkFacts2
import Raw19ChunkFacts3
import Raw19ChunkFacts4
import Raw19ChunkFacts5
import Raw19ChunkFacts6
import Raw19ChunkFacts7
import Raw19ChunkFacts8
import Raw19ChunkFacts9
import Raw19ChunkFacts10
import Raw19ChunkFacts11
import Raw19ChunkFacts12
import Raw19ChunkFacts13
import Raw19ChunkFacts14
import Raw19ChunkFacts15
import Raw19ChunkFacts16
import Raw19ChunkFacts17
import Raw19ChunkFacts18
import Raw19ChunkFacts19
import Raw19ChunkFacts20
import Raw19ChunkFacts21
import Raw19ChunkFacts22
import Raw19ChunkFacts23
import Raw19ChunkFacts24
import Raw19ChunkFacts25
import Raw19ChunkFacts26
import Raw19ChunkFacts27
import Raw19ChunkFacts28
import Raw19ChunkFacts29
import Raw19ChunkFacts30
import Raw19ChunkFacts31
import Raw19ChunkFacts32
import Raw19ChunkFacts33
import Raw19ChunkFacts34
import Raw19ChunkFacts35
import Raw19ChunkFacts36
import Raw19ChunkFacts37
import Raw19ChunkFacts38
import Raw19ChunkFacts39
import Raw19ChunkFacts40
import Raw19ChunkFacts41
import Raw19ChunkFacts42
import Raw19ChunkFacts43
import Raw19ChunkFacts44
import Raw19ChunkFacts45
import Raw19ChunkFacts46
import Raw19ChunkFacts47
import Raw19ChunkFacts48
import Raw19ChunkFacts49
import Raw19ChunkFacts50
import Raw19ChunkFacts51
import Raw19ChunkFacts52
import Raw19ChunkFacts53
import Raw19ChunkFacts54
import Raw19ChunkFacts55
import Raw19ChunkFacts56
import Raw19ChunkFacts57
import Raw19ChunkFacts58
import Raw19ChunkFacts59
import Raw19ChunkFacts60
import Raw19ChunkFacts61
import Raw19ChunkFacts62
import Raw19ChunkFacts63
import Raw19ChunkFacts64
import Raw19ChunkFacts65
import Raw19ChunkFacts66
import Raw19ChunkFacts67
import Raw19ChunkFacts68
import Raw19ChunkFacts69

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem raw19_chunk_evidence_3399 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport3 raw19ChunkPlan3 raw19ChunkNode3399 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace3 raw19ChunkPlan4
    raw19ChunkNode3399 raw19_chunk_children_3399
  intro child hc
  change child∈[raw19ChunkNode3400,raw19ChunkNode3460,raw19ChunkNode3500,raw19ChunkNode3524,raw19ChunkNode3564,raw19ChunkNode3588,raw19ChunkNode3618,raw19ChunkNode3630,raw19ChunkNode3670,raw19ChunkNode3700,raw19ChunkNode3724,raw19ChunkNode3764,raw19ChunkNode3798,raw19ChunkNode3848,raw19ChunkNode3874,raw19ChunkNode3909,raw19ChunkNode3923,raw19ChunkNode3967,raw19ChunkNode3984,raw19ChunkNode4028,raw19ChunkNode4063,raw19ChunkNode4077,raw19ChunkNode4127,raw19ChunkNode4153,raw19ChunkNode4170,raw19ChunkNode4214,raw19ChunkNode4243,raw19ChunkNode4278,raw19ChunkNode4304,raw19ChunkNode4330,raw19ChunkNode4341,raw19ChunkNode4355,raw19ChunkNode4360,raw19ChunkNode4389,raw19ChunkNode4397,raw19ChunkNode4423,raw19ChunkNode4431,raw19ChunkNode4457,raw19ChunkNode4474,raw19ChunkNode4503,raw19ChunkNode4517,raw19ChunkNode4543,raw19ChunkNode4554,raw19ChunkNode4571,raw19ChunkNode4579,raw19ChunkNode4584,raw19ChunkNode4595,raw19ChunkNode4600,raw19ChunkNode4608,raw19ChunkNode4616,raw19ChunkNode4627,raw19ChunkNode4635,raw19ChunkNode4643,raw19ChunkNode4648,raw19ChunkNode4659] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw19_chunk_evidence_3400
  · exact raw19_chunk_evidence_3460
  · exact raw19_chunk_evidence_3500
  · exact raw19_chunk_evidence_3524
  · exact raw19_chunk_evidence_3564
  · exact raw19_chunk_evidence_3588
  · exact raw19_chunk_evidence_3618
  · exact raw19_chunk_evidence_3630
  · exact raw19_chunk_evidence_3670
  · exact raw19_chunk_evidence_3700
  · exact raw19_chunk_evidence_3724
  · exact raw19_chunk_evidence_3764
  · exact raw19_chunk_evidence_3798
  · exact raw19_chunk_evidence_3848
  · exact raw19_chunk_evidence_3874
  · exact raw19_chunk_evidence_3909
  · exact raw19_chunk_evidence_3923
  · exact raw19_chunk_evidence_3967
  · exact raw19_chunk_evidence_3984
  · exact raw19_chunk_evidence_4028
  · exact raw19_chunk_evidence_4063
  · exact raw19_chunk_evidence_4077
  · exact raw19_chunk_evidence_4127
  · exact raw19_chunk_evidence_4153
  · exact raw19_chunk_evidence_4170
  · exact raw19_chunk_evidence_4214
  · exact raw19_chunk_evidence_4243
  · exact raw19_chunk_evidence_4278
  · exact raw19_chunk_evidence_4304
  · exact raw19_chunk_evidence_4330
  · exact raw19_chunk_evidence_4341
  · exact raw19_chunk_evidence_4355
  · exact raw19_chunk_evidence_4360
  · exact raw19_chunk_evidence_4389
  · exact raw19_chunk_evidence_4397
  · exact raw19_chunk_evidence_4423
  · exact raw19_chunk_evidence_4431
  · exact raw19_chunk_evidence_4457
  · exact raw19_chunk_evidence_4474
  · exact raw19_chunk_evidence_4503
  · exact raw19_chunk_evidence_4517
  · exact raw19_chunk_evidence_4543
  · exact raw19_chunk_evidence_4554
  · exact raw19_chunk_evidence_4571
  · exact raw19_chunk_evidence_4579
  · exact raw19_chunk_evidence_4584
  · exact raw19_chunk_evidence_4595
  · exact raw19_chunk_evidence_4600
  · exact raw19_chunk_evidence_4608
  · exact raw19_chunk_evidence_4616
  · exact raw19_chunk_evidence_4627
  · exact raw19_chunk_evidence_4635
  · exact raw19_chunk_evidence_4643
  · exact raw19_chunk_evidence_4648
  · exact raw19_chunk_evidence_4659

theorem raw19_chunk_evidence_3398 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode3398 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace2 raw19ChunkPlan3
    raw19ChunkNode3398 raw19_chunk_children_3398
  intro child hc
  change child∈[raw19ChunkNode3399] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw19_chunk_evidence_3399

theorem raw19_chunk_evidence_3397 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport1 raw19ChunkPlan1 raw19ChunkNode3397 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace1 raw19ChunkPlan2
    raw19ChunkNode3397 raw19_chunk_children_3397
  intro child hc
  change child∈[raw19ChunkNode3398,raw19ChunkNode4667,raw19ChunkNode4693,raw19ChunkNode4711,raw19ChunkNode4719,raw19ChunkNode4727,raw19ChunkNode4734,raw19ChunkNode4741,raw19ChunkNode4751,raw19ChunkNode4761,raw19ChunkNode4768,raw19ChunkNode4775,raw19ChunkNode4782,raw19ChunkNode4806,raw19ChunkNode4813,raw19ChunkNode4820,raw19ChunkNode4827,raw19ChunkNode4834,raw19ChunkNode4841,raw19ChunkNode4851,raw19ChunkNode4861,raw19ChunkNode4868,raw19ChunkNode4875,raw19ChunkNode4882,raw19ChunkNode4889,raw19ChunkNode4896,raw19ChunkNode4903,raw19ChunkNode4910,raw19ChunkNode4917,raw19ChunkNode4929,raw19ChunkNode4940,raw19ChunkNode4951,raw19ChunkNode4962,raw19ChunkNode4973,raw19ChunkNode4989,raw19ChunkNode4996,raw19ChunkNode5003,raw19ChunkNode5010,raw19ChunkNode5017,raw19ChunkNode5024,raw19ChunkNode5031,raw19ChunkNode5038,raw19ChunkNode5049,raw19ChunkNode5060,raw19ChunkNode5108,raw19ChunkNode5156,raw19ChunkNode5180,raw19ChunkNode5200,raw19ChunkNode5220,raw19ChunkNode5227,raw19ChunkNode5238,raw19ChunkNode5249,raw19ChunkNode5330] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw19_chunk_evidence_3398
  · exact raw19_chunk_evidence_4667
  · exact raw19_chunk_evidence_4693
  · exact raw19_chunk_evidence_4711
  · exact raw19_chunk_evidence_4719
  · exact raw19_chunk_evidence_4727
  · exact raw19_chunk_evidence_4734
  · exact raw19_chunk_evidence_4741
  · exact raw19_chunk_evidence_4751
  · exact raw19_chunk_evidence_4761
  · exact raw19_chunk_evidence_4768
  · exact raw19_chunk_evidence_4775
  · exact raw19_chunk_evidence_4782
  · exact raw19_chunk_evidence_4806
  · exact raw19_chunk_evidence_4813
  · exact raw19_chunk_evidence_4820
  · exact raw19_chunk_evidence_4827
  · exact raw19_chunk_evidence_4834
  · exact raw19_chunk_evidence_4841
  · exact raw19_chunk_evidence_4851
  · exact raw19_chunk_evidence_4861
  · exact raw19_chunk_evidence_4868
  · exact raw19_chunk_evidence_4875
  · exact raw19_chunk_evidence_4882
  · exact raw19_chunk_evidence_4889
  · exact raw19_chunk_evidence_4896
  · exact raw19_chunk_evidence_4903
  · exact raw19_chunk_evidence_4910
  · exact raw19_chunk_evidence_4917
  · exact raw19_chunk_evidence_4929
  · exact raw19_chunk_evidence_4940
  · exact raw19_chunk_evidence_4951
  · exact raw19_chunk_evidence_4962
  · exact raw19_chunk_evidence_4973
  · exact raw19_chunk_evidence_4989
  · exact raw19_chunk_evidence_4996
  · exact raw19_chunk_evidence_5003
  · exact raw19_chunk_evidence_5010
  · exact raw19_chunk_evidence_5017
  · exact raw19_chunk_evidence_5024
  · exact raw19_chunk_evidence_5031
  · exact raw19_chunk_evidence_5038
  · exact raw19_chunk_evidence_5049
  · exact raw19_chunk_evidence_5060
  · exact raw19_chunk_evidence_5108
  · exact raw19_chunk_evidence_5156
  · exact raw19_chunk_evidence_5180
  · exact raw19_chunk_evidence_5200
  · exact raw19_chunk_evidence_5220
  · exact raw19_chunk_evidence_5227
  · exact raw19_chunk_evidence_5238
  · exact raw19_chunk_evidence_5249
  · exact raw19_chunk_evidence_5330

theorem raw19_chunk_evidence_3 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport3 raw19ChunkPlan3 raw19ChunkNode3 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace3 raw19ChunkPlan4
    raw19ChunkNode3 raw19_chunk_children_3
  intro child hc
  change child∈[raw19ChunkNode4,raw19ChunkNode64,raw19ChunkNode104,raw19ChunkNode128,raw19ChunkNode168,raw19ChunkNode192,raw19ChunkNode222,raw19ChunkNode234,raw19ChunkNode274,raw19ChunkNode304,raw19ChunkNode328,raw19ChunkNode368,raw19ChunkNode402,raw19ChunkNode452,raw19ChunkNode478,raw19ChunkNode513,raw19ChunkNode527,raw19ChunkNode571,raw19ChunkNode588,raw19ChunkNode632,raw19ChunkNode649,raw19ChunkNode684,raw19ChunkNode698,raw19ChunkNode748,raw19ChunkNode774,raw19ChunkNode791,raw19ChunkNode835,raw19ChunkNode864,raw19ChunkNode899,raw19ChunkNode925,raw19ChunkNode951,raw19ChunkNode962,raw19ChunkNode976,raw19ChunkNode1005,raw19ChunkNode1013,raw19ChunkNode1030,raw19ChunkNode1056,raw19ChunkNode1064,raw19ChunkNode1090,raw19ChunkNode1098,raw19ChunkNode1115,raw19ChunkNode1120,raw19ChunkNode1149,raw19ChunkNode1157,raw19ChunkNode1171,raw19ChunkNode1197,raw19ChunkNode1208,raw19ChunkNode1225,raw19ChunkNode1233,raw19ChunkNode1241,raw19ChunkNode1246,raw19ChunkNode1254,raw19ChunkNode1259,raw19ChunkNode1270,raw19ChunkNode1275,raw19ChunkNode1283,raw19ChunkNode1291,raw19ChunkNode1296,raw19ChunkNode1304,raw19ChunkNode1312,raw19ChunkNode1317,raw19ChunkNode1328,raw19ChunkNode1333,raw19ChunkNode1338,raw19ChunkNode1346,raw19ChunkNode1351,raw19ChunkNode1359,raw19ChunkNode1364,raw19ChunkNode1372,raw19ChunkNode1380,raw19ChunkNode1388,raw19ChunkNode1396,raw19ChunkNode1407,raw19ChunkNode1418,raw19ChunkNode1429,raw19ChunkNode1437,raw19ChunkNode1445,raw19ChunkNode1453,raw19ChunkNode1461,raw19ChunkNode1469,raw19ChunkNode1474,raw19ChunkNode1479,raw19ChunkNode1506,raw19ChunkNode1533,raw19ChunkNode1563,raw19ChunkNode1590,raw19ChunkNode1617,raw19ChunkNode1635,raw19ChunkNode1650,raw19ChunkNode1665,raw19ChunkNode1716] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw19_chunk_evidence_4
  · exact raw19_chunk_evidence_64
  · exact raw19_chunk_evidence_104
  · exact raw19_chunk_evidence_128
  · exact raw19_chunk_evidence_168
  · exact raw19_chunk_evidence_192
  · exact raw19_chunk_evidence_222
  · exact raw19_chunk_evidence_234
  · exact raw19_chunk_evidence_274
  · exact raw19_chunk_evidence_304
  · exact raw19_chunk_evidence_328
  · exact raw19_chunk_evidence_368
  · exact raw19_chunk_evidence_402
  · exact raw19_chunk_evidence_452
  · exact raw19_chunk_evidence_478
  · exact raw19_chunk_evidence_513
  · exact raw19_chunk_evidence_527
  · exact raw19_chunk_evidence_571
  · exact raw19_chunk_evidence_588
  · exact raw19_chunk_evidence_632
  · exact raw19_chunk_evidence_649
  · exact raw19_chunk_evidence_684
  · exact raw19_chunk_evidence_698
  · exact raw19_chunk_evidence_748
  · exact raw19_chunk_evidence_774
  · exact raw19_chunk_evidence_791
  · exact raw19_chunk_evidence_835
  · exact raw19_chunk_evidence_864
  · exact raw19_chunk_evidence_899
  · exact raw19_chunk_evidence_925
  · exact raw19_chunk_evidence_951
  · exact raw19_chunk_evidence_962
  · exact raw19_chunk_evidence_976
  · exact raw19_chunk_evidence_1005
  · exact raw19_chunk_evidence_1013
  · exact raw19_chunk_evidence_1030
  · exact raw19_chunk_evidence_1056
  · exact raw19_chunk_evidence_1064
  · exact raw19_chunk_evidence_1090
  · exact raw19_chunk_evidence_1098
  · exact raw19_chunk_evidence_1115
  · exact raw19_chunk_evidence_1120
  · exact raw19_chunk_evidence_1149
  · exact raw19_chunk_evidence_1157
  · exact raw19_chunk_evidence_1171
  · exact raw19_chunk_evidence_1197
  · exact raw19_chunk_evidence_1208
  · exact raw19_chunk_evidence_1225
  · exact raw19_chunk_evidence_1233
  · exact raw19_chunk_evidence_1241
  · exact raw19_chunk_evidence_1246
  · exact raw19_chunk_evidence_1254
  · exact raw19_chunk_evidence_1259
  · exact raw19_chunk_evidence_1270
  · exact raw19_chunk_evidence_1275
  · exact raw19_chunk_evidence_1283
  · exact raw19_chunk_evidence_1291
  · exact raw19_chunk_evidence_1296
  · exact raw19_chunk_evidence_1304
  · exact raw19_chunk_evidence_1312
  · exact raw19_chunk_evidence_1317
  · exact raw19_chunk_evidence_1328
  · exact raw19_chunk_evidence_1333
  · exact raw19_chunk_evidence_1338
  · exact raw19_chunk_evidence_1346
  · exact raw19_chunk_evidence_1351
  · exact raw19_chunk_evidence_1359
  · exact raw19_chunk_evidence_1364
  · exact raw19_chunk_evidence_1372
  · exact raw19_chunk_evidence_1380
  · exact raw19_chunk_evidence_1388
  · exact raw19_chunk_evidence_1396
  · exact raw19_chunk_evidence_1407
  · exact raw19_chunk_evidence_1418
  · exact raw19_chunk_evidence_1429
  · exact raw19_chunk_evidence_1437
  · exact raw19_chunk_evidence_1445
  · exact raw19_chunk_evidence_1453
  · exact raw19_chunk_evidence_1461
  · exact raw19_chunk_evidence_1469
  · exact raw19_chunk_evidence_1474
  · exact raw19_chunk_evidence_1479
  · exact raw19_chunk_evidence_1506
  · exact raw19_chunk_evidence_1533
  · exact raw19_chunk_evidence_1563
  · exact raw19_chunk_evidence_1590
  · exact raw19_chunk_evidence_1617
  · exact raw19_chunk_evidence_1635
  · exact raw19_chunk_evidence_1650
  · exact raw19_chunk_evidence_1665
  · exact raw19_chunk_evidence_1716

theorem raw19_chunk_evidence_2 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace2 raw19ChunkPlan3
    raw19ChunkNode2 raw19_chunk_children_2
  intro child hc
  change child∈[raw19ChunkNode3,raw19ChunkNode1752] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw19_chunk_evidence_3
  · exact raw19_chunk_evidence_1752

theorem raw19_chunk_evidence_1 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport1 raw19ChunkPlan1 raw19ChunkNode1 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace1 raw19ChunkPlan2
    raw19ChunkNode1 raw19_chunk_children_1
  intro child hc
  change child∈[raw19ChunkNode2,raw19ChunkNode1826,raw19ChunkNode1867,raw19ChunkNode1888,raw19ChunkNode1921,raw19ChunkNode1954,raw19ChunkNode1978,raw19ChunkNode2002,raw19ChunkNode2042,raw19ChunkNode2070,raw19ChunkNode2094,raw19ChunkNode2106,raw19ChunkNode2115,raw19ChunkNode2124,raw19ChunkNode2151,raw19ChunkNode2158,raw19ChunkNode2167,raw19ChunkNode2176,raw19ChunkNode2185,raw19ChunkNode2194,raw19ChunkNode2222,raw19ChunkNode2237,raw19ChunkNode2246,raw19ChunkNode2253,raw19ChunkNode2262,raw19ChunkNode2269,raw19ChunkNode2293,raw19ChunkNode2305,raw19ChunkNode2314,raw19ChunkNode2323,raw19ChunkNode2335,raw19ChunkNode2344,raw19ChunkNode2353,raw19ChunkNode2365,raw19ChunkNode2379,raw19ChunkNode2393,raw19ChunkNode2407,raw19ChunkNode2421,raw19ChunkNode2442,raw19ChunkNode2451,raw19ChunkNode2458,raw19ChunkNode2465,raw19ChunkNode2474,raw19ChunkNode2481,raw19ChunkNode2490,raw19ChunkNode2497,raw19ChunkNode2504,raw19ChunkNode2513,raw19ChunkNode2520,raw19ChunkNode2532,raw19ChunkNode2546,raw19ChunkNode2560,raw19ChunkNode2572,raw19ChunkNode2584,raw19ChunkNode2596,raw19ChunkNode2603,raw19ChunkNode2651,raw19ChunkNode2699,raw19ChunkNode2723,raw19ChunkNode2747,raw19ChunkNode2772,raw19ChunkNode2792,raw19ChunkNode2812,raw19ChunkNode2819,raw19ChunkNode2826,raw19ChunkNode2833,raw19ChunkNode2847,raw19ChunkNode2858,raw19ChunkNode2878,raw19ChunkNode2898,raw19ChunkNode2910,raw19ChunkNode2922,raw19ChunkNode3003,raw19ChunkNode3074,raw19ChunkNode3117,raw19ChunkNode3138,raw19ChunkNode3163,raw19ChunkNode3184,raw19ChunkNode3215,raw19ChunkNode3246,raw19ChunkNode3353] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw19_chunk_evidence_2
  · exact raw19_chunk_evidence_1826
  · exact raw19_chunk_evidence_1867
  · exact raw19_chunk_evidence_1888
  · exact raw19_chunk_evidence_1921
  · exact raw19_chunk_evidence_1954
  · exact raw19_chunk_evidence_1978
  · exact raw19_chunk_evidence_2002
  · exact raw19_chunk_evidence_2042
  · exact raw19_chunk_evidence_2070
  · exact raw19_chunk_evidence_2094
  · exact raw19_chunk_evidence_2106
  · exact raw19_chunk_evidence_2115
  · exact raw19_chunk_evidence_2124
  · exact raw19_chunk_evidence_2151
  · exact raw19_chunk_evidence_2158
  · exact raw19_chunk_evidence_2167
  · exact raw19_chunk_evidence_2176
  · exact raw19_chunk_evidence_2185
  · exact raw19_chunk_evidence_2194
  · exact raw19_chunk_evidence_2222
  · exact raw19_chunk_evidence_2237
  · exact raw19_chunk_evidence_2246
  · exact raw19_chunk_evidence_2253
  · exact raw19_chunk_evidence_2262
  · exact raw19_chunk_evidence_2269
  · exact raw19_chunk_evidence_2293
  · exact raw19_chunk_evidence_2305
  · exact raw19_chunk_evidence_2314
  · exact raw19_chunk_evidence_2323
  · exact raw19_chunk_evidence_2335
  · exact raw19_chunk_evidence_2344
  · exact raw19_chunk_evidence_2353
  · exact raw19_chunk_evidence_2365
  · exact raw19_chunk_evidence_2379
  · exact raw19_chunk_evidence_2393
  · exact raw19_chunk_evidence_2407
  · exact raw19_chunk_evidence_2421
  · exact raw19_chunk_evidence_2442
  · exact raw19_chunk_evidence_2451
  · exact raw19_chunk_evidence_2458
  · exact raw19_chunk_evidence_2465
  · exact raw19_chunk_evidence_2474
  · exact raw19_chunk_evidence_2481
  · exact raw19_chunk_evidence_2490
  · exact raw19_chunk_evidence_2497
  · exact raw19_chunk_evidence_2504
  · exact raw19_chunk_evidence_2513
  · exact raw19_chunk_evidence_2520
  · exact raw19_chunk_evidence_2532
  · exact raw19_chunk_evidence_2546
  · exact raw19_chunk_evidence_2560
  · exact raw19_chunk_evidence_2572
  · exact raw19_chunk_evidence_2584
  · exact raw19_chunk_evidence_2596
  · exact raw19_chunk_evidence_2603
  · exact raw19_chunk_evidence_2651
  · exact raw19_chunk_evidence_2699
  · exact raw19_chunk_evidence_2723
  · exact raw19_chunk_evidence_2747
  · exact raw19_chunk_evidence_2772
  · exact raw19_chunk_evidence_2792
  · exact raw19_chunk_evidence_2812
  · exact raw19_chunk_evidence_2819
  · exact raw19_chunk_evidence_2826
  · exact raw19_chunk_evidence_2833
  · exact raw19_chunk_evidence_2847
  · exact raw19_chunk_evidence_2858
  · exact raw19_chunk_evidence_2878
  · exact raw19_chunk_evidence_2898
  · exact raw19_chunk_evidence_2910
  · exact raw19_chunk_evidence_2922
  · exact raw19_chunk_evidence_3003
  · exact raw19_chunk_evidence_3074
  · exact raw19_chunk_evidence_3117
  · exact raw19_chunk_evidence_3138
  · exact raw19_chunk_evidence_3163
  · exact raw19_chunk_evidence_3184
  · exact raw19_chunk_evidence_3215
  · exact raw19_chunk_evidence_3246
  · exact raw19_chunk_evidence_3353

theorem raw19_chunk_evidence_0 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport0 raw19ChunkPlan0 raw19ChunkNode0 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace0 raw19ChunkPlan1
    raw19ChunkNode0 raw19_chunk_children_0
  intro child hc
  change child∈[raw19ChunkNode1,raw19ChunkNode3397,raw19ChunkNode5355] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw19_chunk_evidence_1
  · exact raw19_chunk_evidence_3397
  · exact raw19_chunk_evidence_5355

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
