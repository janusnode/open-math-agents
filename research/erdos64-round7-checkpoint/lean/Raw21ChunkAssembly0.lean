import Raw21ChunkPrefixFacts
import Raw21ChunkFacts0
import Raw21ChunkFacts1
import Raw21ChunkFacts2
import Raw21ChunkFacts3
import Raw21ChunkFacts4
import Raw21ChunkFacts5
import Raw21ChunkFacts6
import Raw21ChunkFacts7
import Raw21ChunkFacts8
import Raw21ChunkFacts9
import Raw21ChunkFacts10
import Raw21ChunkFacts11
import Raw21ChunkFacts12
import Raw21ChunkFacts13
import Raw21ChunkFacts14
import Raw21ChunkFacts15
import Raw21ChunkFacts16
import Raw21ChunkFacts17
import Raw21ChunkFacts18
import Raw21ChunkFacts19
import Raw21ChunkFacts20
import Raw21ChunkFacts21
import Raw21ChunkFacts22
import Raw21ChunkFacts23
import Raw21ChunkFacts24
import Raw21ChunkFacts25
import Raw21ChunkFacts26
import Raw21ChunkFacts27
import Raw21ChunkFacts28
import Raw21ChunkFacts29
import Raw21ChunkFacts30
import Raw21ChunkFacts31
import Raw21ChunkFacts32
import Raw21ChunkFacts33
import Raw21ChunkFacts34
import Raw21ChunkFacts35
import Raw21ChunkFacts36
import Raw21ChunkFacts37
import Raw21ChunkFacts38
import Raw21ChunkFacts39
import Raw21ChunkFacts40
import Raw21ChunkFacts41
import Raw21ChunkFacts42
import Raw21ChunkFacts43
import Raw21ChunkFacts44
import Raw21ChunkFacts45
import Raw21ChunkFacts46
import Raw21ChunkFacts47
import Raw21ChunkFacts48
import Raw21ChunkFacts49
import Raw21ChunkFacts50
import Raw21ChunkFacts51
import Raw21ChunkFacts52
import Raw21ChunkFacts53
import Raw21ChunkFacts54
import Raw21ChunkFacts55
import Raw21ChunkFacts56
import Raw21ChunkFacts57
import Raw21ChunkFacts58
import Raw21ChunkFacts59
import Raw21ChunkFacts60
import Raw21ChunkFacts61
import Raw21ChunkFacts62
import Raw21ChunkFacts63
import Raw21ChunkFacts64
import Raw21ChunkFacts65
import Raw21ChunkFacts66
import Raw21ChunkFacts67
import Raw21ChunkFacts68
import Raw21ChunkFacts69
import Raw21ChunkFacts70
import Raw21ChunkFacts71
import Raw21ChunkFacts72
import Raw21ChunkFacts73
import Raw21ChunkFacts74
import Raw21ChunkFacts75
import Raw21ChunkFacts76
import Raw21ChunkFacts77
import Raw21ChunkFacts78
import Raw21ChunkFacts79
import Raw21ChunkFacts80
import Raw21ChunkFacts81
import Raw21ChunkFacts82
import Raw21ChunkFacts83
import Raw21ChunkFacts84
import Raw21ChunkFacts85
import Raw21ChunkFacts86
import Raw21ChunkFacts87
import Raw21ChunkFacts88
import Raw21ChunkFacts89
import Raw21ChunkFacts90
import Raw21ChunkFacts91
import Raw21ChunkFacts92
import Raw21ChunkFacts93
import Raw21ChunkFacts94
import Raw21ChunkFacts95
import Raw21ChunkFacts96
import Raw21ChunkFacts97
import Raw21ChunkFacts98
import Raw21ChunkFacts99
import Raw21ChunkFacts100
import Raw21ChunkFacts101
import Raw21ChunkFacts102
import Raw21ChunkFacts103
import Raw21ChunkFacts104
import Raw21ChunkFacts105
import Raw21ChunkFacts106
import Raw21ChunkFacts107
import Raw21ChunkFacts108
import Raw21ChunkFacts109
import Raw21ChunkFacts110
import Raw21ChunkFacts111
import Raw21ChunkFacts112
import Raw21ChunkFacts113
import Raw21ChunkFacts114
import Raw21ChunkFacts115
import Raw21ChunkFacts116
import Raw21ChunkFacts117
import Raw21ChunkFacts118
import Raw21ChunkFacts119
import Raw21ChunkFacts120
import Raw21ChunkFacts121
import Raw21ChunkFacts122
import Raw21ChunkFacts123
import Raw21ChunkFacts124
import Raw21ChunkFacts125
import Raw21ChunkFacts126
import Raw21ChunkFacts127
import Raw21ChunkFacts128
import Raw21ChunkFacts129
import Raw21ChunkFacts130
import Raw21ChunkFacts131
import Raw21ChunkFacts132
import Raw21ChunkFacts133
import Raw21ChunkFacts134
import Raw21ChunkFacts135
import Raw21ChunkFacts136
import Raw21ChunkFacts137
import Raw21ChunkFacts138
import Raw21ChunkFacts139
import Raw21ChunkFacts140
import Raw21ChunkFacts141
import Raw21ChunkFacts142
import Raw21ChunkFacts143
import Raw21ChunkFacts144
import Raw21ChunkFacts145
import Raw21ChunkFacts146
import Raw21ChunkFacts147
import Raw21ChunkFacts148
import Raw21ChunkFacts149
import Raw21ChunkFacts150
import Raw21ChunkFacts151
import Raw21ChunkFacts152
import Raw21ChunkFacts153
import Raw21ChunkFacts154
import Raw21ChunkFacts155
import Raw21ChunkFacts156
import Raw21ChunkFacts157
import Raw21ChunkFacts158
import Raw21ChunkFacts159
import Raw21ChunkFacts160
import Raw21ChunkFacts161
import Raw21ChunkFacts162
import Raw21ChunkFacts163
import Raw21ChunkFacts164
import Raw21ChunkFacts165
import Raw21ChunkFacts166
import Raw21ChunkFacts167
import Raw21ChunkFacts168
import Raw21ChunkFacts169
import Raw21ChunkFacts170
import Raw21ChunkFacts171
import Raw21ChunkFacts172
import Raw21ChunkFacts173
import Raw21ChunkFacts174
import Raw21ChunkFacts175
import Raw21ChunkFacts176
import Raw21ChunkFacts177
import Raw21ChunkFacts178
import Raw21ChunkFacts179
import Raw21ChunkFacts180
import Raw21ChunkFacts181
import Raw21ChunkFacts182
import Raw21ChunkFacts183
import Raw21ChunkFacts184
import Raw21ChunkFacts185
import Raw21ChunkFacts186
import Raw21ChunkFacts187
import Raw21ChunkFacts188
import Raw21ChunkFacts189
import Raw21ChunkFacts190
import Raw21ChunkFacts191

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem raw21_chunk_evidence_5791 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode5791 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode5791 raw21_chunk_children_5791
  intro child hc
  change child∈[raw21ChunkNode5792,raw21ChunkNode5828,raw21ChunkNode5860] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw21_chunk_evidence_5792
  · exact raw21_chunk_evidence_5828
  · exact raw21_chunk_evidence_5860

theorem raw21_chunk_evidence_5790 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode5790 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode5790 raw21_chunk_children_5790
  intro child hc
  change child∈[raw21ChunkNode5791] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_5791

theorem raw21_chunk_evidence_5789 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5789 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode5789 raw21_chunk_children_5789
  intro child hc
  change child∈[raw21ChunkNode5790] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_5790

theorem raw21_chunk_evidence_4524 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode4524 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode4524 raw21_chunk_children_4524
  intro child hc
  change child∈[raw21ChunkNode4525,raw21ChunkNode4526,raw21ChunkNode4527,raw21ChunkNode4528,raw21ChunkNode4529,raw21ChunkNode4530,raw21ChunkNode4531,raw21ChunkNode4532,raw21ChunkNode4533,raw21ChunkNode4534,raw21ChunkNode4535,raw21ChunkNode4536,raw21ChunkNode4537,raw21ChunkNode4538,raw21ChunkNode4539,raw21ChunkNode4540,raw21ChunkNode4541,raw21ChunkNode4542,raw21ChunkNode4543,raw21ChunkNode4544,raw21ChunkNode4545,raw21ChunkNode4546,raw21ChunkNode4547,raw21ChunkNode4548,raw21ChunkNode4549,raw21ChunkNode4550,raw21ChunkNode4551,raw21ChunkNode4552,raw21ChunkNode4553,raw21ChunkNode4554,raw21ChunkNode4555,raw21ChunkNode4556,raw21ChunkNode4557,raw21ChunkNode4558,raw21ChunkNode4559,raw21ChunkNode4560,raw21ChunkNode4561,raw21ChunkNode4562,raw21ChunkNode4563,raw21ChunkNode4564,raw21ChunkNode4565,raw21ChunkNode4566,raw21ChunkNode4567,raw21ChunkNode4568,raw21ChunkNode4569,raw21ChunkNode4570,raw21ChunkNode4571,raw21ChunkNode4572,raw21ChunkNode4573] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_4525
  · exact raw21_chunk_evidence_4526
  · exact raw21_chunk_evidence_4527
  · exact raw21_chunk_evidence_4528
  · exact raw21_chunk_evidence_4529
  · exact raw21_chunk_evidence_4530
  · exact raw21_chunk_evidence_4531
  · exact raw21_chunk_evidence_4532
  · exact raw21_chunk_evidence_4533
  · exact raw21_chunk_evidence_4534
  · exact raw21_chunk_evidence_4535
  · exact raw21_chunk_evidence_4536
  · exact raw21_chunk_evidence_4537
  · exact raw21_chunk_evidence_4538
  · exact raw21_chunk_evidence_4539
  · exact raw21_chunk_evidence_4540
  · exact raw21_chunk_evidence_4541
  · exact raw21_chunk_evidence_4542
  · exact raw21_chunk_evidence_4543
  · exact raw21_chunk_evidence_4544
  · exact raw21_chunk_evidence_4545
  · exact raw21_chunk_evidence_4546
  · exact raw21_chunk_evidence_4547
  · exact raw21_chunk_evidence_4548
  · exact raw21_chunk_evidence_4549
  · exact raw21_chunk_evidence_4550
  · exact raw21_chunk_evidence_4551
  · exact raw21_chunk_evidence_4552
  · exact raw21_chunk_evidence_4553
  · exact raw21_chunk_evidence_4554
  · exact raw21_chunk_evidence_4555
  · exact raw21_chunk_evidence_4556
  · exact raw21_chunk_evidence_4557
  · exact raw21_chunk_evidence_4558
  · exact raw21_chunk_evidence_4559
  · exact raw21_chunk_evidence_4560
  · exact raw21_chunk_evidence_4561
  · exact raw21_chunk_evidence_4562
  · exact raw21_chunk_evidence_4563
  · exact raw21_chunk_evidence_4564
  · exact raw21_chunk_evidence_4565
  · exact raw21_chunk_evidence_4566
  · exact raw21_chunk_evidence_4567
  · exact raw21_chunk_evidence_4568
  · exact raw21_chunk_evidence_4569
  · exact raw21_chunk_evidence_4570
  · exact raw21_chunk_evidence_4571
  · exact raw21_chunk_evidence_4572
  · exact raw21_chunk_evidence_4573

theorem raw21_chunk_evidence_4523 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode4523 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode4523 raw21_chunk_children_4523
  intro child hc
  change child∈[raw21ChunkNode4524,raw21ChunkNode4574,raw21ChunkNode4620] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw21_chunk_evidence_4524
  · exact raw21_chunk_evidence_4574
  · exact raw21_chunk_evidence_4620

theorem raw21_chunk_evidence_4522 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode4522 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode4522 raw21_chunk_children_4522
  intro child hc
  change child∈[raw21ChunkNode4523] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_4523

theorem raw21_chunk_evidence_4521 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode4521 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode4521 raw21_chunk_children_4521
  intro child hc
  change child∈[raw21ChunkNode4522] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_4522

theorem raw21_chunk_evidence_4520 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode4520 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace4 raw21ChunkPlan5
    raw21ChunkNode4520 raw21_chunk_children_4520
  intro child hc
  change child∈[raw21ChunkNode4521,raw21ChunkNode4623,raw21ChunkNode4661,raw21ChunkNode4680,raw21ChunkNode4718,raw21ChunkNode4737,raw21ChunkNode4782,raw21ChunkNode4803,raw21ChunkNode4838,raw21ChunkNode4851,raw21ChunkNode4892,raw21ChunkNode4907,raw21ChunkNode4948,raw21ChunkNode4983,raw21ChunkNode4996,raw21ChunkNode5041,raw21ChunkNode5062,raw21ChunkNode5085,raw21ChunkNode5098,raw21ChunkNode5113,raw21ChunkNode5138,raw21ChunkNode5149,raw21ChunkNode5172,raw21ChunkNode5183,raw21ChunkNode5206,raw21ChunkNode5223,raw21ChunkNode5232,raw21ChunkNode5257,raw21ChunkNode5272,raw21ChunkNode5295,raw21ChunkNode5308,raw21ChunkNode5335,raw21ChunkNode5358,raw21ChunkNode5383,raw21ChunkNode5406,raw21ChunkNode5431,raw21ChunkNode5454,raw21ChunkNode5481,raw21ChunkNode5498,raw21ChunkNode5517,raw21ChunkNode5532,raw21ChunkNode5545,raw21ChunkNode5596,raw21ChunkNode5647,raw21ChunkNode5690,raw21ChunkNode5729,raw21ChunkNode5768,raw21ChunkNode5789,raw21ChunkNode5862] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_4521
  · exact raw21_chunk_evidence_4623
  · exact raw21_chunk_evidence_4661
  · exact raw21_chunk_evidence_4680
  · exact raw21_chunk_evidence_4718
  · exact raw21_chunk_evidence_4737
  · exact raw21_chunk_evidence_4782
  · exact raw21_chunk_evidence_4803
  · exact raw21_chunk_evidence_4838
  · exact raw21_chunk_evidence_4851
  · exact raw21_chunk_evidence_4892
  · exact raw21_chunk_evidence_4907
  · exact raw21_chunk_evidence_4948
  · exact raw21_chunk_evidence_4983
  · exact raw21_chunk_evidence_4996
  · exact raw21_chunk_evidence_5041
  · exact raw21_chunk_evidence_5062
  · exact raw21_chunk_evidence_5085
  · exact raw21_chunk_evidence_5098
  · exact raw21_chunk_evidence_5113
  · exact raw21_chunk_evidence_5138
  · exact raw21_chunk_evidence_5149
  · exact raw21_chunk_evidence_5172
  · exact raw21_chunk_evidence_5183
  · exact raw21_chunk_evidence_5206
  · exact raw21_chunk_evidence_5223
  · exact raw21_chunk_evidence_5232
  · exact raw21_chunk_evidence_5257
  · exact raw21_chunk_evidence_5272
  · exact raw21_chunk_evidence_5295
  · exact raw21_chunk_evidence_5308
  · exact raw21_chunk_evidence_5335
  · exact raw21_chunk_evidence_5358
  · exact raw21_chunk_evidence_5383
  · exact raw21_chunk_evidence_5406
  · exact raw21_chunk_evidence_5431
  · exact raw21_chunk_evidence_5454
  · exact raw21_chunk_evidence_5481
  · exact raw21_chunk_evidence_5498
  · exact raw21_chunk_evidence_5517
  · exact raw21_chunk_evidence_5532
  · exact raw21_chunk_evidence_5545
  · exact raw21_chunk_evidence_5596
  · exact raw21_chunk_evidence_5647
  · exact raw21_chunk_evidence_5690
  · exact raw21_chunk_evidence_5729
  · exact raw21_chunk_evidence_5768
  · exact raw21_chunk_evidence_5789
  · exact raw21_chunk_evidence_5862

theorem raw21_chunk_evidence_4519 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport3 raw21ChunkPlan3 raw21ChunkNode4519 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace3 raw21ChunkPlan4
    raw21ChunkNode4519 raw21_chunk_children_4519
  intro child hc
  change child∈[raw21ChunkNode4520,raw21ChunkNode5909,raw21ChunkNode5919,raw21ChunkNode5929,raw21ChunkNode5942,raw21ChunkNode5958,raw21ChunkNode5966,raw21ChunkNode6002,raw21ChunkNode6038,raw21ChunkNode6058,raw21ChunkNode6083] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_4520
  · exact raw21_chunk_evidence_5909
  · exact raw21_chunk_evidence_5919
  · exact raw21_chunk_evidence_5929
  · exact raw21_chunk_evidence_5942
  · exact raw21_chunk_evidence_5958
  · exact raw21_chunk_evidence_5966
  · exact raw21_chunk_evidence_6002
  · exact raw21_chunk_evidence_6038
  · exact raw21_chunk_evidence_6058
  · exact raw21_chunk_evidence_6083

theorem raw21_chunk_evidence_4518 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4518 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace2 raw21ChunkPlan3
    raw21ChunkNode4518 raw21_chunk_children_4518
  intro child hc
  change child∈[raw21ChunkNode4519,raw21ChunkNode6167,raw21ChunkNode6174,raw21ChunkNode6181] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_4519
  · exact raw21_chunk_evidence_6167
  · exact raw21_chunk_evidence_6174
  · exact raw21_chunk_evidence_6181

theorem raw21_chunk_evidence_4517 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport1 raw21ChunkPlan1 raw21ChunkNode4517 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace1 raw21ChunkPlan2
    raw21ChunkNode4517 raw21_chunk_children_4517
  intro child hc
  change child∈[raw21ChunkNode4518,raw21ChunkNode6194,raw21ChunkNode6211,raw21ChunkNode6228,raw21ChunkNode6241,raw21ChunkNode6251,raw21ChunkNode6264,raw21ChunkNode6269,raw21ChunkNode6279,raw21ChunkNode6289,raw21ChunkNode6302,raw21ChunkNode6321,raw21ChunkNode6332,raw21ChunkNode6337,raw21ChunkNode6368,raw21ChunkNode6399,raw21ChunkNode6412,raw21ChunkNode6426,raw21ChunkNode6443,raw21ChunkNode6456,raw21ChunkNode6481,raw21ChunkNode6506,raw21ChunkNode6542] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_4518
  · exact raw21_chunk_evidence_6194
  · exact raw21_chunk_evidence_6211
  · exact raw21_chunk_evidence_6228
  · exact raw21_chunk_evidence_6241
  · exact raw21_chunk_evidence_6251
  · exact raw21_chunk_evidence_6264
  · exact raw21_chunk_evidence_6269
  · exact raw21_chunk_evidence_6279
  · exact raw21_chunk_evidence_6289
  · exact raw21_chunk_evidence_6302
  · exact raw21_chunk_evidence_6321
  · exact raw21_chunk_evidence_6332
  · exact raw21_chunk_evidence_6337
  · exact raw21_chunk_evidence_6368
  · exact raw21_chunk_evidence_6399
  · exact raw21_chunk_evidence_6412
  · exact raw21_chunk_evidence_6426
  · exact raw21_chunk_evidence_6443
  · exact raw21_chunk_evidence_6456
  · exact raw21_chunk_evidence_6481
  · exact raw21_chunk_evidence_6506
  · exact raw21_chunk_evidence_6542

theorem raw21_chunk_evidence_3705 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3705 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode3705 raw21_chunk_children_3705
  intro child hc
  change child∈[raw21ChunkNode3706,raw21ChunkNode3707,raw21ChunkNode3708,raw21ChunkNode3709,raw21ChunkNode3710,raw21ChunkNode3711,raw21ChunkNode3712,raw21ChunkNode3713,raw21ChunkNode3714,raw21ChunkNode3715,raw21ChunkNode3716,raw21ChunkNode3717,raw21ChunkNode3718,raw21ChunkNode3719,raw21ChunkNode3720,raw21ChunkNode3721,raw21ChunkNode3722,raw21ChunkNode3723,raw21ChunkNode3724,raw21ChunkNode3725,raw21ChunkNode3726,raw21ChunkNode3727,raw21ChunkNode3728,raw21ChunkNode3729,raw21ChunkNode3730,raw21ChunkNode3731,raw21ChunkNode3732,raw21ChunkNode3733,raw21ChunkNode3734,raw21ChunkNode3735,raw21ChunkNode3736,raw21ChunkNode3737,raw21ChunkNode3738,raw21ChunkNode3739,raw21ChunkNode3740,raw21ChunkNode3741,raw21ChunkNode3742,raw21ChunkNode3743,raw21ChunkNode3744,raw21ChunkNode3745,raw21ChunkNode3746,raw21ChunkNode3747,raw21ChunkNode3748,raw21ChunkNode3749,raw21ChunkNode3750,raw21ChunkNode3751,raw21ChunkNode3752,raw21ChunkNode3753,raw21ChunkNode3754,raw21ChunkNode3755,raw21ChunkNode3756] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_3706
  · exact raw21_chunk_evidence_3707
  · exact raw21_chunk_evidence_3708
  · exact raw21_chunk_evidence_3709
  · exact raw21_chunk_evidence_3710
  · exact raw21_chunk_evidence_3711
  · exact raw21_chunk_evidence_3712
  · exact raw21_chunk_evidence_3713
  · exact raw21_chunk_evidence_3714
  · exact raw21_chunk_evidence_3715
  · exact raw21_chunk_evidence_3716
  · exact raw21_chunk_evidence_3717
  · exact raw21_chunk_evidence_3718
  · exact raw21_chunk_evidence_3719
  · exact raw21_chunk_evidence_3720
  · exact raw21_chunk_evidence_3721
  · exact raw21_chunk_evidence_3722
  · exact raw21_chunk_evidence_3723
  · exact raw21_chunk_evidence_3724
  · exact raw21_chunk_evidence_3725
  · exact raw21_chunk_evidence_3726
  · exact raw21_chunk_evidence_3727
  · exact raw21_chunk_evidence_3728
  · exact raw21_chunk_evidence_3729
  · exact raw21_chunk_evidence_3730
  · exact raw21_chunk_evidence_3731
  · exact raw21_chunk_evidence_3732
  · exact raw21_chunk_evidence_3733
  · exact raw21_chunk_evidence_3734
  · exact raw21_chunk_evidence_3735
  · exact raw21_chunk_evidence_3736
  · exact raw21_chunk_evidence_3737
  · exact raw21_chunk_evidence_3738
  · exact raw21_chunk_evidence_3739
  · exact raw21_chunk_evidence_3740
  · exact raw21_chunk_evidence_3741
  · exact raw21_chunk_evidence_3742
  · exact raw21_chunk_evidence_3743
  · exact raw21_chunk_evidence_3744
  · exact raw21_chunk_evidence_3745
  · exact raw21_chunk_evidence_3746
  · exact raw21_chunk_evidence_3747
  · exact raw21_chunk_evidence_3748
  · exact raw21_chunk_evidence_3749
  · exact raw21_chunk_evidence_3750
  · exact raw21_chunk_evidence_3751
  · exact raw21_chunk_evidence_3752
  · exact raw21_chunk_evidence_3753
  · exact raw21_chunk_evidence_3754
  · exact raw21_chunk_evidence_3755
  · exact raw21_chunk_evidence_3756

theorem raw21_chunk_evidence_3649 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3649 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode3649 raw21_chunk_children_3649
  intro child hc
  change child∈[raw21ChunkNode3650,raw21ChunkNode3651,raw21ChunkNode3652,raw21ChunkNode3653,raw21ChunkNode3654,raw21ChunkNode3655,raw21ChunkNode3656,raw21ChunkNode3657,raw21ChunkNode3658,raw21ChunkNode3659,raw21ChunkNode3660,raw21ChunkNode3661,raw21ChunkNode3662,raw21ChunkNode3663,raw21ChunkNode3664,raw21ChunkNode3665,raw21ChunkNode3666,raw21ChunkNode3667,raw21ChunkNode3668,raw21ChunkNode3669,raw21ChunkNode3670,raw21ChunkNode3671,raw21ChunkNode3672,raw21ChunkNode3673,raw21ChunkNode3674,raw21ChunkNode3675,raw21ChunkNode3676,raw21ChunkNode3677,raw21ChunkNode3678,raw21ChunkNode3679,raw21ChunkNode3680,raw21ChunkNode3681,raw21ChunkNode3682,raw21ChunkNode3683,raw21ChunkNode3684,raw21ChunkNode3685,raw21ChunkNode3686,raw21ChunkNode3687,raw21ChunkNode3688,raw21ChunkNode3689,raw21ChunkNode3690,raw21ChunkNode3691,raw21ChunkNode3692,raw21ChunkNode3693,raw21ChunkNode3694,raw21ChunkNode3695,raw21ChunkNode3696,raw21ChunkNode3697,raw21ChunkNode3698,raw21ChunkNode3699,raw21ChunkNode3700,raw21ChunkNode3701,raw21ChunkNode3702,raw21ChunkNode3703,raw21ChunkNode3704] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_3650
  · exact raw21_chunk_evidence_3651
  · exact raw21_chunk_evidence_3652
  · exact raw21_chunk_evidence_3653
  · exact raw21_chunk_evidence_3654
  · exact raw21_chunk_evidence_3655
  · exact raw21_chunk_evidence_3656
  · exact raw21_chunk_evidence_3657
  · exact raw21_chunk_evidence_3658
  · exact raw21_chunk_evidence_3659
  · exact raw21_chunk_evidence_3660
  · exact raw21_chunk_evidence_3661
  · exact raw21_chunk_evidence_3662
  · exact raw21_chunk_evidence_3663
  · exact raw21_chunk_evidence_3664
  · exact raw21_chunk_evidence_3665
  · exact raw21_chunk_evidence_3666
  · exact raw21_chunk_evidence_3667
  · exact raw21_chunk_evidence_3668
  · exact raw21_chunk_evidence_3669
  · exact raw21_chunk_evidence_3670
  · exact raw21_chunk_evidence_3671
  · exact raw21_chunk_evidence_3672
  · exact raw21_chunk_evidence_3673
  · exact raw21_chunk_evidence_3674
  · exact raw21_chunk_evidence_3675
  · exact raw21_chunk_evidence_3676
  · exact raw21_chunk_evidence_3677
  · exact raw21_chunk_evidence_3678
  · exact raw21_chunk_evidence_3679
  · exact raw21_chunk_evidence_3680
  · exact raw21_chunk_evidence_3681
  · exact raw21_chunk_evidence_3682
  · exact raw21_chunk_evidence_3683
  · exact raw21_chunk_evidence_3684
  · exact raw21_chunk_evidence_3685
  · exact raw21_chunk_evidence_3686
  · exact raw21_chunk_evidence_3687
  · exact raw21_chunk_evidence_3688
  · exact raw21_chunk_evidence_3689
  · exact raw21_chunk_evidence_3690
  · exact raw21_chunk_evidence_3691
  · exact raw21_chunk_evidence_3692
  · exact raw21_chunk_evidence_3693
  · exact raw21_chunk_evidence_3694
  · exact raw21_chunk_evidence_3695
  · exact raw21_chunk_evidence_3696
  · exact raw21_chunk_evidence_3697
  · exact raw21_chunk_evidence_3698
  · exact raw21_chunk_evidence_3699
  · exact raw21_chunk_evidence_3700
  · exact raw21_chunk_evidence_3701
  · exact raw21_chunk_evidence_3702
  · exact raw21_chunk_evidence_3703
  · exact raw21_chunk_evidence_3704

theorem raw21_chunk_evidence_3648 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode3648 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode3648 raw21_chunk_children_3648
  intro child hc
  change child∈[raw21ChunkNode3649,raw21ChunkNode3705,raw21ChunkNode3757] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw21_chunk_evidence_3649
  · exact raw21_chunk_evidence_3705
  · exact raw21_chunk_evidence_3757

theorem raw21_chunk_evidence_3647 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode3647 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode3647 raw21_chunk_children_3647
  intro child hc
  change child∈[raw21ChunkNode3648] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_3648

theorem raw21_chunk_evidence_3646 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode3646 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode3646 raw21_chunk_children_3646
  intro child hc
  change child∈[raw21ChunkNode3647] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_3647

theorem raw21_chunk_evidence_3585 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3585 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode3585 raw21_chunk_children_3585
  intro child hc
  change child∈[raw21ChunkNode3586,raw21ChunkNode3587,raw21ChunkNode3588,raw21ChunkNode3589,raw21ChunkNode3590,raw21ChunkNode3591,raw21ChunkNode3592,raw21ChunkNode3593,raw21ChunkNode3594,raw21ChunkNode3595,raw21ChunkNode3596,raw21ChunkNode3597,raw21ChunkNode3598,raw21ChunkNode3599,raw21ChunkNode3600,raw21ChunkNode3601,raw21ChunkNode3602,raw21ChunkNode3603,raw21ChunkNode3604,raw21ChunkNode3605,raw21ChunkNode3606,raw21ChunkNode3607,raw21ChunkNode3608,raw21ChunkNode3609,raw21ChunkNode3610,raw21ChunkNode3611,raw21ChunkNode3612,raw21ChunkNode3613,raw21ChunkNode3614,raw21ChunkNode3615,raw21ChunkNode3616,raw21ChunkNode3617,raw21ChunkNode3618,raw21ChunkNode3619,raw21ChunkNode3620,raw21ChunkNode3621,raw21ChunkNode3622,raw21ChunkNode3623,raw21ChunkNode3624,raw21ChunkNode3625,raw21ChunkNode3626,raw21ChunkNode3627,raw21ChunkNode3628,raw21ChunkNode3629,raw21ChunkNode3630,raw21ChunkNode3631,raw21ChunkNode3632,raw21ChunkNode3633,raw21ChunkNode3634,raw21ChunkNode3635,raw21ChunkNode3636,raw21ChunkNode3637,raw21ChunkNode3638,raw21ChunkNode3639,raw21ChunkNode3640,raw21ChunkNode3641,raw21ChunkNode3642,raw21ChunkNode3643] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_3586
  · exact raw21_chunk_evidence_3587
  · exact raw21_chunk_evidence_3588
  · exact raw21_chunk_evidence_3589
  · exact raw21_chunk_evidence_3590
  · exact raw21_chunk_evidence_3591
  · exact raw21_chunk_evidence_3592
  · exact raw21_chunk_evidence_3593
  · exact raw21_chunk_evidence_3594
  · exact raw21_chunk_evidence_3595
  · exact raw21_chunk_evidence_3596
  · exact raw21_chunk_evidence_3597
  · exact raw21_chunk_evidence_3598
  · exact raw21_chunk_evidence_3599
  · exact raw21_chunk_evidence_3600
  · exact raw21_chunk_evidence_3601
  · exact raw21_chunk_evidence_3602
  · exact raw21_chunk_evidence_3603
  · exact raw21_chunk_evidence_3604
  · exact raw21_chunk_evidence_3605
  · exact raw21_chunk_evidence_3606
  · exact raw21_chunk_evidence_3607
  · exact raw21_chunk_evidence_3608
  · exact raw21_chunk_evidence_3609
  · exact raw21_chunk_evidence_3610
  · exact raw21_chunk_evidence_3611
  · exact raw21_chunk_evidence_3612
  · exact raw21_chunk_evidence_3613
  · exact raw21_chunk_evidence_3614
  · exact raw21_chunk_evidence_3615
  · exact raw21_chunk_evidence_3616
  · exact raw21_chunk_evidence_3617
  · exact raw21_chunk_evidence_3618
  · exact raw21_chunk_evidence_3619
  · exact raw21_chunk_evidence_3620
  · exact raw21_chunk_evidence_3621
  · exact raw21_chunk_evidence_3622
  · exact raw21_chunk_evidence_3623
  · exact raw21_chunk_evidence_3624
  · exact raw21_chunk_evidence_3625
  · exact raw21_chunk_evidence_3626
  · exact raw21_chunk_evidence_3627
  · exact raw21_chunk_evidence_3628
  · exact raw21_chunk_evidence_3629
  · exact raw21_chunk_evidence_3630
  · exact raw21_chunk_evidence_3631
  · exact raw21_chunk_evidence_3632
  · exact raw21_chunk_evidence_3633
  · exact raw21_chunk_evidence_3634
  · exact raw21_chunk_evidence_3635
  · exact raw21_chunk_evidence_3636
  · exact raw21_chunk_evidence_3637
  · exact raw21_chunk_evidence_3638
  · exact raw21_chunk_evidence_3639
  · exact raw21_chunk_evidence_3640
  · exact raw21_chunk_evidence_3641
  · exact raw21_chunk_evidence_3642
  · exact raw21_chunk_evidence_3643

theorem raw21_chunk_evidence_3522 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3522 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode3522 raw21_chunk_children_3522
  intro child hc
  change child∈[raw21ChunkNode3523,raw21ChunkNode3524,raw21ChunkNode3525,raw21ChunkNode3526,raw21ChunkNode3527,raw21ChunkNode3528,raw21ChunkNode3529,raw21ChunkNode3530,raw21ChunkNode3531,raw21ChunkNode3532,raw21ChunkNode3533,raw21ChunkNode3534,raw21ChunkNode3535,raw21ChunkNode3536,raw21ChunkNode3537,raw21ChunkNode3538,raw21ChunkNode3539,raw21ChunkNode3540,raw21ChunkNode3541,raw21ChunkNode3542,raw21ChunkNode3543,raw21ChunkNode3544,raw21ChunkNode3545,raw21ChunkNode3546,raw21ChunkNode3547,raw21ChunkNode3548,raw21ChunkNode3549,raw21ChunkNode3550,raw21ChunkNode3551,raw21ChunkNode3552,raw21ChunkNode3553,raw21ChunkNode3554,raw21ChunkNode3555,raw21ChunkNode3556,raw21ChunkNode3557,raw21ChunkNode3558,raw21ChunkNode3559,raw21ChunkNode3560,raw21ChunkNode3561,raw21ChunkNode3562,raw21ChunkNode3563,raw21ChunkNode3564,raw21ChunkNode3565,raw21ChunkNode3566,raw21ChunkNode3567,raw21ChunkNode3568,raw21ChunkNode3569,raw21ChunkNode3570,raw21ChunkNode3571,raw21ChunkNode3572,raw21ChunkNode3573,raw21ChunkNode3574,raw21ChunkNode3575,raw21ChunkNode3576,raw21ChunkNode3577,raw21ChunkNode3578,raw21ChunkNode3579,raw21ChunkNode3580,raw21ChunkNode3581,raw21ChunkNode3582,raw21ChunkNode3583,raw21ChunkNode3584] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_3523
  · exact raw21_chunk_evidence_3524
  · exact raw21_chunk_evidence_3525
  · exact raw21_chunk_evidence_3526
  · exact raw21_chunk_evidence_3527
  · exact raw21_chunk_evidence_3528
  · exact raw21_chunk_evidence_3529
  · exact raw21_chunk_evidence_3530
  · exact raw21_chunk_evidence_3531
  · exact raw21_chunk_evidence_3532
  · exact raw21_chunk_evidence_3533
  · exact raw21_chunk_evidence_3534
  · exact raw21_chunk_evidence_3535
  · exact raw21_chunk_evidence_3536
  · exact raw21_chunk_evidence_3537
  · exact raw21_chunk_evidence_3538
  · exact raw21_chunk_evidence_3539
  · exact raw21_chunk_evidence_3540
  · exact raw21_chunk_evidence_3541
  · exact raw21_chunk_evidence_3542
  · exact raw21_chunk_evidence_3543
  · exact raw21_chunk_evidence_3544
  · exact raw21_chunk_evidence_3545
  · exact raw21_chunk_evidence_3546
  · exact raw21_chunk_evidence_3547
  · exact raw21_chunk_evidence_3548
  · exact raw21_chunk_evidence_3549
  · exact raw21_chunk_evidence_3550
  · exact raw21_chunk_evidence_3551
  · exact raw21_chunk_evidence_3552
  · exact raw21_chunk_evidence_3553
  · exact raw21_chunk_evidence_3554
  · exact raw21_chunk_evidence_3555
  · exact raw21_chunk_evidence_3556
  · exact raw21_chunk_evidence_3557
  · exact raw21_chunk_evidence_3558
  · exact raw21_chunk_evidence_3559
  · exact raw21_chunk_evidence_3560
  · exact raw21_chunk_evidence_3561
  · exact raw21_chunk_evidence_3562
  · exact raw21_chunk_evidence_3563
  · exact raw21_chunk_evidence_3564
  · exact raw21_chunk_evidence_3565
  · exact raw21_chunk_evidence_3566
  · exact raw21_chunk_evidence_3567
  · exact raw21_chunk_evidence_3568
  · exact raw21_chunk_evidence_3569
  · exact raw21_chunk_evidence_3570
  · exact raw21_chunk_evidence_3571
  · exact raw21_chunk_evidence_3572
  · exact raw21_chunk_evidence_3573
  · exact raw21_chunk_evidence_3574
  · exact raw21_chunk_evidence_3575
  · exact raw21_chunk_evidence_3576
  · exact raw21_chunk_evidence_3577
  · exact raw21_chunk_evidence_3578
  · exact raw21_chunk_evidence_3579
  · exact raw21_chunk_evidence_3580
  · exact raw21_chunk_evidence_3581
  · exact raw21_chunk_evidence_3582
  · exact raw21_chunk_evidence_3583
  · exact raw21_chunk_evidence_3584

theorem raw21_chunk_evidence_3521 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode3521 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode3521 raw21_chunk_children_3521
  intro child hc
  change child∈[raw21ChunkNode3522,raw21ChunkNode3585,raw21ChunkNode3644] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw21_chunk_evidence_3522
  · exact raw21_chunk_evidence_3585
  · exact raw21_chunk_evidence_3644

theorem raw21_chunk_evidence_3520 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode3520 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode3520 raw21_chunk_children_3520
  intro child hc
  change child∈[raw21ChunkNode3521] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_3521

theorem raw21_chunk_evidence_3519 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode3519 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode3519 raw21_chunk_children_3519
  intro child hc
  change child∈[raw21ChunkNode3520] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_3520

theorem raw21_chunk_evidence_3360 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode3360 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode3360 raw21_chunk_children_3360
  intro child hc
  change child∈[raw21ChunkNode3361,raw21ChunkNode3395] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw21_chunk_evidence_3361
  · exact raw21_chunk_evidence_3395

theorem raw21_chunk_evidence_3359 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode3359 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode3359 raw21_chunk_children_3359
  intro child hc
  change child∈[raw21ChunkNode3360] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_3360

theorem raw21_chunk_evidence_3358 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode3358 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode3358 raw21_chunk_children_3358
  intro child hc
  change child∈[raw21ChunkNode3359] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_3359

theorem raw21_chunk_evidence_3271 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode3271 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode3271 raw21_chunk_children_3271
  intro child hc
  change child∈[raw21ChunkNode3272,raw21ChunkNode3316,raw21ChunkNode3356] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw21_chunk_evidence_3272
  · exact raw21_chunk_evidence_3316
  · exact raw21_chunk_evidence_3356

theorem raw21_chunk_evidence_3270 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode3270 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode3270 raw21_chunk_children_3270
  intro child hc
  change child∈[raw21ChunkNode3271] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_3271

theorem raw21_chunk_evidence_3269 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode3269 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode3269 raw21_chunk_children_3269
  intro child hc
  change child∈[raw21ChunkNode3270] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_3270

theorem raw21_chunk_evidence_3182 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode3182 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode3182 raw21_chunk_children_3182
  intro child hc
  change child∈[raw21ChunkNode3183,raw21ChunkNode3227,raw21ChunkNode3267] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw21_chunk_evidence_3183
  · exact raw21_chunk_evidence_3227
  · exact raw21_chunk_evidence_3267

theorem raw21_chunk_evidence_3181 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode3181 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode3181 raw21_chunk_children_3181
  intro child hc
  change child∈[raw21ChunkNode3182] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_3182

theorem raw21_chunk_evidence_3180 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode3180 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode3180 raw21_chunk_children_3180
  intro child hc
  change child∈[raw21ChunkNode3181] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_3181

theorem raw21_chunk_evidence_3089 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode3089 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode3089 raw21_chunk_children_3089
  intro child hc
  change child∈[raw21ChunkNode3090,raw21ChunkNode3136,raw21ChunkNode3178] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw21_chunk_evidence_3090
  · exact raw21_chunk_evidence_3136
  · exact raw21_chunk_evidence_3178

theorem raw21_chunk_evidence_3088 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode3088 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode3088 raw21_chunk_children_3088
  intro child hc
  change child∈[raw21ChunkNode3089] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_3089

theorem raw21_chunk_evidence_3087 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode3087 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode3087 raw21_chunk_children_3087
  intro child hc
  change child∈[raw21ChunkNode3088] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_3088

theorem raw21_chunk_evidence_3000 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode3000 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode3000 raw21_chunk_children_3000
  intro child hc
  change child∈[raw21ChunkNode3001,raw21ChunkNode3045,raw21ChunkNode3085] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw21_chunk_evidence_3001
  · exact raw21_chunk_evidence_3045
  · exact raw21_chunk_evidence_3085

theorem raw21_chunk_evidence_2999 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode2999 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode2999 raw21_chunk_children_2999
  intro child hc
  change child∈[raw21ChunkNode3000] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw21_chunk_evidence_3000


end FullTurnCertificate
