import Raw20ChunkPrefixFacts
import Raw20ChunkFacts0
import Raw20ChunkFacts1
import Raw20ChunkFacts2
import Raw20ChunkFacts3
import Raw20ChunkFacts4
import Raw20ChunkFacts5
import Raw20ChunkFacts6
import Raw20ChunkFacts7
import Raw20ChunkFacts8
import Raw20ChunkFacts9
import Raw20ChunkFacts10
import Raw20ChunkFacts11
import Raw20ChunkFacts12
import Raw20ChunkFacts13
import Raw20ChunkFacts14
import Raw20ChunkFacts15
import Raw20ChunkFacts16
import Raw20ChunkFacts17
import Raw20ChunkFacts18
import Raw20ChunkFacts19
import Raw20ChunkFacts20
import Raw20ChunkFacts21
import Raw20ChunkFacts22
import Raw20ChunkFacts23
import Raw20ChunkFacts24
import Raw20ChunkFacts25
import Raw20ChunkFacts26
import Raw20ChunkFacts27
import Raw20ChunkFacts28
import Raw20ChunkFacts29
import Raw20ChunkFacts30
import Raw20ChunkFacts31
import Raw20ChunkFacts32
import Raw20ChunkFacts33
import Raw20ChunkFacts34
import Raw20ChunkFacts35
import Raw20ChunkFacts36
import Raw20ChunkFacts37
import Raw20ChunkFacts38
import Raw20ChunkFacts39
import Raw20ChunkFacts40
import Raw20ChunkFacts41
import Raw20ChunkFacts42
import Raw20ChunkFacts43
import Raw20ChunkFacts44
import Raw20ChunkFacts45
import Raw20ChunkFacts46
import Raw20ChunkFacts47
import Raw20ChunkFacts48
import Raw20ChunkFacts49
import Raw20ChunkFacts50
import Raw20ChunkFacts51
import Raw20ChunkFacts52
import Raw20ChunkFacts53
import Raw20ChunkFacts54
import Raw20ChunkFacts55
import Raw20ChunkFacts56
import Raw20ChunkFacts57
import Raw20ChunkFacts58
import Raw20ChunkFacts59
import Raw20ChunkFacts60
import Raw20ChunkFacts61
import Raw20ChunkFacts62
import Raw20ChunkFacts63
import Raw20ChunkFacts64
import Raw20ChunkFacts65
import Raw20ChunkFacts66
import Raw20ChunkFacts67
import Raw20ChunkFacts68
import Raw20ChunkFacts69
import Raw20ChunkFacts70
import Raw20ChunkFacts71
import Raw20ChunkFacts72
import Raw20ChunkFacts73
import Raw20ChunkFacts74
import Raw20ChunkFacts75
import Raw20ChunkFacts76
import Raw20ChunkFacts77
import Raw20ChunkFacts78
import Raw20ChunkFacts79
import Raw20ChunkFacts80
import Raw20ChunkFacts81
import Raw20ChunkFacts82
import Raw20ChunkFacts83
import Raw20ChunkFacts84
import Raw20ChunkFacts85
import Raw20ChunkFacts86
import Raw20ChunkFacts87
import Raw20ChunkFacts88
import Raw20ChunkFacts89
import Raw20ChunkFacts90
import Raw20ChunkFacts91
import Raw20ChunkFacts92
import Raw20ChunkFacts93
import Raw20ChunkFacts94
import Raw20ChunkFacts95
import Raw20ChunkFacts96
import Raw20ChunkFacts97
import Raw20ChunkFacts98
import Raw20ChunkFacts99
import Raw20ChunkFacts100
import Raw20ChunkFacts101
import Raw20ChunkFacts102
import Raw20ChunkFacts103
import Raw20ChunkFacts104
import Raw20ChunkFacts105
import Raw20ChunkFacts106
import Raw20ChunkFacts107
import Raw20ChunkFacts108
import Raw20ChunkFacts109
import Raw20ChunkFacts110
import Raw20ChunkFacts111
import Raw20ChunkFacts112
import Raw20ChunkFacts113
import Raw20ChunkFacts114
import Raw20ChunkFacts115
import Raw20ChunkFacts116
import Raw20ChunkFacts117
import Raw20ChunkFacts118
import Raw20ChunkFacts119
import Raw20ChunkFacts120
import Raw20ChunkFacts121
import Raw20ChunkFacts122
import Raw20ChunkFacts123
import Raw20ChunkFacts124
import Raw20ChunkFacts125
import Raw20ChunkFacts126
import Raw20ChunkFacts127
import Raw20ChunkFacts128
import Raw20ChunkFacts129
import Raw20ChunkFacts130
import Raw20ChunkFacts131
import Raw20ChunkFacts132
import Raw20ChunkFacts133
import Raw20ChunkFacts134
import Raw20ChunkFacts135
import Raw20ChunkFacts136
import Raw20ChunkFacts137
import Raw20ChunkFacts138
import Raw20ChunkFacts139
import Raw20ChunkFacts140
import Raw20ChunkFacts141
import Raw20ChunkFacts142
import Raw20ChunkFacts143
import Raw20ChunkFacts144
import Raw20ChunkFacts145
import Raw20ChunkFacts146
import Raw20ChunkFacts147
import Raw20ChunkFacts148
import Raw20ChunkFacts149
import Raw20ChunkFacts150
import Raw20ChunkFacts151
import Raw20ChunkFacts152
import Raw20ChunkFacts153
import Raw20ChunkFacts154
import Raw20ChunkFacts155
import Raw20ChunkFacts156
import Raw20ChunkFacts157
import Raw20ChunkFacts158
import Raw20ChunkFacts159
import Raw20ChunkFacts160
import Raw20ChunkFacts161
import Raw20ChunkFacts162
import Raw20ChunkFacts163
import Raw20ChunkFacts164
import Raw20ChunkFacts165
import Raw20ChunkFacts166
import Raw20ChunkFacts167
import Raw20ChunkFacts168
import Raw20ChunkFacts169
import Raw20ChunkFacts170
import Raw20ChunkFacts171
import Raw20ChunkFacts172
import Raw20ChunkFacts173
import Raw20ChunkFacts174
import Raw20ChunkFacts175
import Raw20ChunkFacts176
import Raw20ChunkFacts177
import Raw20ChunkFacts178
import Raw20ChunkFacts179
import Raw20ChunkFacts180
import Raw20ChunkFacts181
import Raw20ChunkFacts182
import Raw20ChunkFacts183
import Raw20ChunkFacts184
import Raw20ChunkFacts185
import Raw20ChunkFacts186
import Raw20ChunkFacts187
import Raw20ChunkFacts188
import Raw20ChunkFacts189
import Raw20ChunkFacts190
import Raw20ChunkFacts191
import Raw20ChunkFacts192
import Raw20ChunkFacts193
import Raw20ChunkFacts194
import Raw20ChunkFacts195
import Raw20ChunkFacts196
import Raw20ChunkFacts197
import Raw20ChunkFacts198

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem raw20_chunk_evidence_4074 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode4074 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode4074 raw20_chunk_children_4074
  intro child hc
  change child∈[raw20ChunkNode4075,raw20ChunkNode4078,raw20ChunkNode4080,raw20ChunkNode4082,raw20ChunkNode4084,raw20ChunkNode4086,raw20ChunkNode4088,raw20ChunkNode4090,raw20ChunkNode4092,raw20ChunkNode4094,raw20ChunkNode4096,raw20ChunkNode4098,raw20ChunkNode4101,raw20ChunkNode4104,raw20ChunkNode4107,raw20ChunkNode4110,raw20ChunkNode4113,raw20ChunkNode4116,raw20ChunkNode4119,raw20ChunkNode4122,raw20ChunkNode4125,raw20ChunkNode4128,raw20ChunkNode4131,raw20ChunkNode4134,raw20ChunkNode4137,raw20ChunkNode4140,raw20ChunkNode4143,raw20ChunkNode4146,raw20ChunkNode4149,raw20ChunkNode4152,raw20ChunkNode4155,raw20ChunkNode4158,raw20ChunkNode4161] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw20_chunk_evidence_4075
  · exact raw20_chunk_evidence_4078
  · exact raw20_chunk_evidence_4080
  · exact raw20_chunk_evidence_4082
  · exact raw20_chunk_evidence_4084
  · exact raw20_chunk_evidence_4086
  · exact raw20_chunk_evidence_4088
  · exact raw20_chunk_evidence_4090
  · exact raw20_chunk_evidence_4092
  · exact raw20_chunk_evidence_4094
  · exact raw20_chunk_evidence_4096
  · exact raw20_chunk_evidence_4098
  · exact raw20_chunk_evidence_4101
  · exact raw20_chunk_evidence_4104
  · exact raw20_chunk_evidence_4107
  · exact raw20_chunk_evidence_4110
  · exact raw20_chunk_evidence_4113
  · exact raw20_chunk_evidence_4116
  · exact raw20_chunk_evidence_4119
  · exact raw20_chunk_evidence_4122
  · exact raw20_chunk_evidence_4125
  · exact raw20_chunk_evidence_4128
  · exact raw20_chunk_evidence_4131
  · exact raw20_chunk_evidence_4134
  · exact raw20_chunk_evidence_4137
  · exact raw20_chunk_evidence_4140
  · exact raw20_chunk_evidence_4143
  · exact raw20_chunk_evidence_4146
  · exact raw20_chunk_evidence_4149
  · exact raw20_chunk_evidence_4152
  · exact raw20_chunk_evidence_4155
  · exact raw20_chunk_evidence_4158
  · exact raw20_chunk_evidence_4161

theorem raw20_chunk_evidence_4073 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode4073 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode4073 raw20_chunk_children_4073
  intro child hc
  change child∈[raw20ChunkNode4074] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw20_chunk_evidence_4074

theorem raw20_chunk_evidence_3936 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode3936 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode3936 raw20_chunk_children_3936
  intro child hc
  change child∈[raw20ChunkNode3937,raw20ChunkNode3940,raw20ChunkNode3942,raw20ChunkNode3944,raw20ChunkNode3946,raw20ChunkNode3948,raw20ChunkNode3950,raw20ChunkNode3952,raw20ChunkNode3954,raw20ChunkNode3956,raw20ChunkNode3958,raw20ChunkNode3960,raw20ChunkNode3962,raw20ChunkNode3965,raw20ChunkNode3968,raw20ChunkNode3971,raw20ChunkNode3974,raw20ChunkNode3977,raw20ChunkNode3980,raw20ChunkNode3983,raw20ChunkNode3986,raw20ChunkNode3989,raw20ChunkNode3992,raw20ChunkNode3995,raw20ChunkNode3998,raw20ChunkNode4001,raw20ChunkNode4004,raw20ChunkNode4007,raw20ChunkNode4010,raw20ChunkNode4013,raw20ChunkNode4016,raw20ChunkNode4019,raw20ChunkNode4022,raw20ChunkNode4025,raw20ChunkNode4028,raw20ChunkNode4031,raw20ChunkNode4034,raw20ChunkNode4037,raw20ChunkNode4040,raw20ChunkNode4043,raw20ChunkNode4046,raw20ChunkNode4049,raw20ChunkNode4052,raw20ChunkNode4055,raw20ChunkNode4058,raw20ChunkNode4061,raw20ChunkNode4064,raw20ChunkNode4067,raw20ChunkNode4070] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw20_chunk_evidence_3937
  · exact raw20_chunk_evidence_3940
  · exact raw20_chunk_evidence_3942
  · exact raw20_chunk_evidence_3944
  · exact raw20_chunk_evidence_3946
  · exact raw20_chunk_evidence_3948
  · exact raw20_chunk_evidence_3950
  · exact raw20_chunk_evidence_3952
  · exact raw20_chunk_evidence_3954
  · exact raw20_chunk_evidence_3956
  · exact raw20_chunk_evidence_3958
  · exact raw20_chunk_evidence_3960
  · exact raw20_chunk_evidence_3962
  · exact raw20_chunk_evidence_3965
  · exact raw20_chunk_evidence_3968
  · exact raw20_chunk_evidence_3971
  · exact raw20_chunk_evidence_3974
  · exact raw20_chunk_evidence_3977
  · exact raw20_chunk_evidence_3980
  · exact raw20_chunk_evidence_3983
  · exact raw20_chunk_evidence_3986
  · exact raw20_chunk_evidence_3989
  · exact raw20_chunk_evidence_3992
  · exact raw20_chunk_evidence_3995
  · exact raw20_chunk_evidence_3998
  · exact raw20_chunk_evidence_4001
  · exact raw20_chunk_evidence_4004
  · exact raw20_chunk_evidence_4007
  · exact raw20_chunk_evidence_4010
  · exact raw20_chunk_evidence_4013
  · exact raw20_chunk_evidence_4016
  · exact raw20_chunk_evidence_4019
  · exact raw20_chunk_evidence_4022
  · exact raw20_chunk_evidence_4025
  · exact raw20_chunk_evidence_4028
  · exact raw20_chunk_evidence_4031
  · exact raw20_chunk_evidence_4034
  · exact raw20_chunk_evidence_4037
  · exact raw20_chunk_evidence_4040
  · exact raw20_chunk_evidence_4043
  · exact raw20_chunk_evidence_4046
  · exact raw20_chunk_evidence_4049
  · exact raw20_chunk_evidence_4052
  · exact raw20_chunk_evidence_4055
  · exact raw20_chunk_evidence_4058
  · exact raw20_chunk_evidence_4061
  · exact raw20_chunk_evidence_4064
  · exact raw20_chunk_evidence_4067
  · exact raw20_chunk_evidence_4070

theorem raw20_chunk_evidence_3935 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3935 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode3935 raw20_chunk_children_3935
  intro child hc
  change child∈[raw20ChunkNode3936] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw20_chunk_evidence_3936

theorem raw20_chunk_evidence_3642 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode3642 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode3642 raw20_chunk_children_3642
  intro child hc
  change child∈[raw20ChunkNode3643,raw20ChunkNode3646,raw20ChunkNode3648,raw20ChunkNode3650,raw20ChunkNode3652,raw20ChunkNode3654,raw20ChunkNode3656,raw20ChunkNode3658,raw20ChunkNode3660,raw20ChunkNode3662,raw20ChunkNode3664,raw20ChunkNode3666,raw20ChunkNode3668,raw20ChunkNode3671,raw20ChunkNode3674,raw20ChunkNode3677,raw20ChunkNode3680,raw20ChunkNode3683,raw20ChunkNode3686,raw20ChunkNode3689,raw20ChunkNode3692,raw20ChunkNode3695,raw20ChunkNode3698,raw20ChunkNode3701,raw20ChunkNode3704,raw20ChunkNode3707,raw20ChunkNode3710,raw20ChunkNode3713,raw20ChunkNode3716,raw20ChunkNode3719,raw20ChunkNode3722,raw20ChunkNode3725,raw20ChunkNode3728,raw20ChunkNode3731] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw20_chunk_evidence_3643
  · exact raw20_chunk_evidence_3646
  · exact raw20_chunk_evidence_3648
  · exact raw20_chunk_evidence_3650
  · exact raw20_chunk_evidence_3652
  · exact raw20_chunk_evidence_3654
  · exact raw20_chunk_evidence_3656
  · exact raw20_chunk_evidence_3658
  · exact raw20_chunk_evidence_3660
  · exact raw20_chunk_evidence_3662
  · exact raw20_chunk_evidence_3664
  · exact raw20_chunk_evidence_3666
  · exact raw20_chunk_evidence_3668
  · exact raw20_chunk_evidence_3671
  · exact raw20_chunk_evidence_3674
  · exact raw20_chunk_evidence_3677
  · exact raw20_chunk_evidence_3680
  · exact raw20_chunk_evidence_3683
  · exact raw20_chunk_evidence_3686
  · exact raw20_chunk_evidence_3689
  · exact raw20_chunk_evidence_3692
  · exact raw20_chunk_evidence_3695
  · exact raw20_chunk_evidence_3698
  · exact raw20_chunk_evidence_3701
  · exact raw20_chunk_evidence_3704
  · exact raw20_chunk_evidence_3707
  · exact raw20_chunk_evidence_3710
  · exact raw20_chunk_evidence_3713
  · exact raw20_chunk_evidence_3716
  · exact raw20_chunk_evidence_3719
  · exact raw20_chunk_evidence_3722
  · exact raw20_chunk_evidence_3725
  · exact raw20_chunk_evidence_3728
  · exact raw20_chunk_evidence_3731

theorem raw20_chunk_evidence_3641 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3641 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode3641 raw20_chunk_children_3641
  intro child hc
  change child∈[raw20ChunkNode3642] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw20_chunk_evidence_3642

theorem raw20_chunk_evidence_3537 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode3537 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode3537 raw20_chunk_children_3537
  intro child hc
  change child∈[raw20ChunkNode3538,raw20ChunkNode3541,raw20ChunkNode3543,raw20ChunkNode3545,raw20ChunkNode3547,raw20ChunkNode3549,raw20ChunkNode3551,raw20ChunkNode3553,raw20ChunkNode3555,raw20ChunkNode3557,raw20ChunkNode3559,raw20ChunkNode3561,raw20ChunkNode3563,raw20ChunkNode3566,raw20ChunkNode3569,raw20ChunkNode3572,raw20ChunkNode3575,raw20ChunkNode3578,raw20ChunkNode3581,raw20ChunkNode3584,raw20ChunkNode3587,raw20ChunkNode3590,raw20ChunkNode3593,raw20ChunkNode3596,raw20ChunkNode3599,raw20ChunkNode3602,raw20ChunkNode3605,raw20ChunkNode3608,raw20ChunkNode3611,raw20ChunkNode3614,raw20ChunkNode3617,raw20ChunkNode3620,raw20ChunkNode3623,raw20ChunkNode3626,raw20ChunkNode3629,raw20ChunkNode3632,raw20ChunkNode3635,raw20ChunkNode3638] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw20_chunk_evidence_3538
  · exact raw20_chunk_evidence_3541
  · exact raw20_chunk_evidence_3543
  · exact raw20_chunk_evidence_3545
  · exact raw20_chunk_evidence_3547
  · exact raw20_chunk_evidence_3549
  · exact raw20_chunk_evidence_3551
  · exact raw20_chunk_evidence_3553
  · exact raw20_chunk_evidence_3555
  · exact raw20_chunk_evidence_3557
  · exact raw20_chunk_evidence_3559
  · exact raw20_chunk_evidence_3561
  · exact raw20_chunk_evidence_3563
  · exact raw20_chunk_evidence_3566
  · exact raw20_chunk_evidence_3569
  · exact raw20_chunk_evidence_3572
  · exact raw20_chunk_evidence_3575
  · exact raw20_chunk_evidence_3578
  · exact raw20_chunk_evidence_3581
  · exact raw20_chunk_evidence_3584
  · exact raw20_chunk_evidence_3587
  · exact raw20_chunk_evidence_3590
  · exact raw20_chunk_evidence_3593
  · exact raw20_chunk_evidence_3596
  · exact raw20_chunk_evidence_3599
  · exact raw20_chunk_evidence_3602
  · exact raw20_chunk_evidence_3605
  · exact raw20_chunk_evidence_3608
  · exact raw20_chunk_evidence_3611
  · exact raw20_chunk_evidence_3614
  · exact raw20_chunk_evidence_3617
  · exact raw20_chunk_evidence_3620
  · exact raw20_chunk_evidence_3623
  · exact raw20_chunk_evidence_3626
  · exact raw20_chunk_evidence_3629
  · exact raw20_chunk_evidence_3632
  · exact raw20_chunk_evidence_3635
  · exact raw20_chunk_evidence_3638

theorem raw20_chunk_evidence_3536 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3536 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode3536 raw20_chunk_children_3536
  intro child hc
  change child∈[raw20ChunkNode3537] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw20_chunk_evidence_3537

theorem raw20_chunk_evidence_3432 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode3432 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode3432 raw20_chunk_children_3432
  intro child hc
  change child∈[raw20ChunkNode3433,raw20ChunkNode3436,raw20ChunkNode3438,raw20ChunkNode3440,raw20ChunkNode3442,raw20ChunkNode3444,raw20ChunkNode3446,raw20ChunkNode3448,raw20ChunkNode3450,raw20ChunkNode3452,raw20ChunkNode3454,raw20ChunkNode3456,raw20ChunkNode3458,raw20ChunkNode3461,raw20ChunkNode3464,raw20ChunkNode3467,raw20ChunkNode3470,raw20ChunkNode3473,raw20ChunkNode3476,raw20ChunkNode3479,raw20ChunkNode3482,raw20ChunkNode3485,raw20ChunkNode3488,raw20ChunkNode3491,raw20ChunkNode3494,raw20ChunkNode3497,raw20ChunkNode3500,raw20ChunkNode3503,raw20ChunkNode3506,raw20ChunkNode3509,raw20ChunkNode3512,raw20ChunkNode3515,raw20ChunkNode3518,raw20ChunkNode3521,raw20ChunkNode3524,raw20ChunkNode3527,raw20ChunkNode3530,raw20ChunkNode3533] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw20_chunk_evidence_3433
  · exact raw20_chunk_evidence_3436
  · exact raw20_chunk_evidence_3438
  · exact raw20_chunk_evidence_3440
  · exact raw20_chunk_evidence_3442
  · exact raw20_chunk_evidence_3444
  · exact raw20_chunk_evidence_3446
  · exact raw20_chunk_evidence_3448
  · exact raw20_chunk_evidence_3450
  · exact raw20_chunk_evidence_3452
  · exact raw20_chunk_evidence_3454
  · exact raw20_chunk_evidence_3456
  · exact raw20_chunk_evidence_3458
  · exact raw20_chunk_evidence_3461
  · exact raw20_chunk_evidence_3464
  · exact raw20_chunk_evidence_3467
  · exact raw20_chunk_evidence_3470
  · exact raw20_chunk_evidence_3473
  · exact raw20_chunk_evidence_3476
  · exact raw20_chunk_evidence_3479
  · exact raw20_chunk_evidence_3482
  · exact raw20_chunk_evidence_3485
  · exact raw20_chunk_evidence_3488
  · exact raw20_chunk_evidence_3491
  · exact raw20_chunk_evidence_3494
  · exact raw20_chunk_evidence_3497
  · exact raw20_chunk_evidence_3500
  · exact raw20_chunk_evidence_3503
  · exact raw20_chunk_evidence_3506
  · exact raw20_chunk_evidence_3509
  · exact raw20_chunk_evidence_3512
  · exact raw20_chunk_evidence_3515
  · exact raw20_chunk_evidence_3518
  · exact raw20_chunk_evidence_3521
  · exact raw20_chunk_evidence_3524
  · exact raw20_chunk_evidence_3527
  · exact raw20_chunk_evidence_3530
  · exact raw20_chunk_evidence_3533

theorem raw20_chunk_evidence_3431 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3431 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode3431 raw20_chunk_children_3431
  intro child hc
  change child∈[raw20ChunkNode3432] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw20_chunk_evidence_3432

theorem raw20_chunk_evidence_2970 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode2970 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode2970 raw20_chunk_children_2970
  intro child hc
  change child∈[raw20ChunkNode2971,raw20ChunkNode2975,raw20ChunkNode2977,raw20ChunkNode2979,raw20ChunkNode2981,raw20ChunkNode2983,raw20ChunkNode2985,raw20ChunkNode2987,raw20ChunkNode2989,raw20ChunkNode2991,raw20ChunkNode2993,raw20ChunkNode2995,raw20ChunkNode2997,raw20ChunkNode3000,raw20ChunkNode3003,raw20ChunkNode3006,raw20ChunkNode3009,raw20ChunkNode3012,raw20ChunkNode3015,raw20ChunkNode3018,raw20ChunkNode3021,raw20ChunkNode3024,raw20ChunkNode3027,raw20ChunkNode3030,raw20ChunkNode3033,raw20ChunkNode3036,raw20ChunkNode3039,raw20ChunkNode3042,raw20ChunkNode3045,raw20ChunkNode3048,raw20ChunkNode3051,raw20ChunkNode3054,raw20ChunkNode3057,raw20ChunkNode3060,raw20ChunkNode3063,raw20ChunkNode3066,raw20ChunkNode3069,raw20ChunkNode3072,raw20ChunkNode3075,raw20ChunkNode3078,raw20ChunkNode3081,raw20ChunkNode3084,raw20ChunkNode3087,raw20ChunkNode3090,raw20ChunkNode3093,raw20ChunkNode3096,raw20ChunkNode3099,raw20ChunkNode3102,raw20ChunkNode3105,raw20ChunkNode3108,raw20ChunkNode3111,raw20ChunkNode3114,raw20ChunkNode3117,raw20ChunkNode3120,raw20ChunkNode3123] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw20_chunk_evidence_2971
  · exact raw20_chunk_evidence_2975
  · exact raw20_chunk_evidence_2977
  · exact raw20_chunk_evidence_2979
  · exact raw20_chunk_evidence_2981
  · exact raw20_chunk_evidence_2983
  · exact raw20_chunk_evidence_2985
  · exact raw20_chunk_evidence_2987
  · exact raw20_chunk_evidence_2989
  · exact raw20_chunk_evidence_2991
  · exact raw20_chunk_evidence_2993
  · exact raw20_chunk_evidence_2995
  · exact raw20_chunk_evidence_2997
  · exact raw20_chunk_evidence_3000
  · exact raw20_chunk_evidence_3003
  · exact raw20_chunk_evidence_3006
  · exact raw20_chunk_evidence_3009
  · exact raw20_chunk_evidence_3012
  · exact raw20_chunk_evidence_3015
  · exact raw20_chunk_evidence_3018
  · exact raw20_chunk_evidence_3021
  · exact raw20_chunk_evidence_3024
  · exact raw20_chunk_evidence_3027
  · exact raw20_chunk_evidence_3030
  · exact raw20_chunk_evidence_3033
  · exact raw20_chunk_evidence_3036
  · exact raw20_chunk_evidence_3039
  · exact raw20_chunk_evidence_3042
  · exact raw20_chunk_evidence_3045
  · exact raw20_chunk_evidence_3048
  · exact raw20_chunk_evidence_3051
  · exact raw20_chunk_evidence_3054
  · exact raw20_chunk_evidence_3057
  · exact raw20_chunk_evidence_3060
  · exact raw20_chunk_evidence_3063
  · exact raw20_chunk_evidence_3066
  · exact raw20_chunk_evidence_3069
  · exact raw20_chunk_evidence_3072
  · exact raw20_chunk_evidence_3075
  · exact raw20_chunk_evidence_3078
  · exact raw20_chunk_evidence_3081
  · exact raw20_chunk_evidence_3084
  · exact raw20_chunk_evidence_3087
  · exact raw20_chunk_evidence_3090
  · exact raw20_chunk_evidence_3093
  · exact raw20_chunk_evidence_3096
  · exact raw20_chunk_evidence_3099
  · exact raw20_chunk_evidence_3102
  · exact raw20_chunk_evidence_3105
  · exact raw20_chunk_evidence_3108
  · exact raw20_chunk_evidence_3111
  · exact raw20_chunk_evidence_3114
  · exact raw20_chunk_evidence_3117
  · exact raw20_chunk_evidence_3120
  · exact raw20_chunk_evidence_3123

theorem raw20_chunk_evidence_2969 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode2969 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode2969 raw20_chunk_children_2969
  intro child hc
  change child∈[raw20ChunkNode2970] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw20_chunk_evidence_2970

theorem raw20_chunk_evidence_2968 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport3 raw20ChunkPlan3 raw20ChunkNode2968 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace3 raw20ChunkPlan4
    raw20ChunkNode2968 raw20_chunk_children_2968
  intro child hc
  change child∈[raw20ChunkNode2969,raw20ChunkNode3126,raw20ChunkNode3142,raw20ChunkNode3161,raw20ChunkNode3174,raw20ChunkNode3223,raw20ChunkNode3272,raw20ChunkNode3321,raw20ChunkNode3355,raw20ChunkNode3389,raw20ChunkNode3410,raw20ChunkNode3431,raw20ChunkNode3536,raw20ChunkNode3641,raw20ChunkNode3734,raw20ChunkNode3813,raw20ChunkNode3892,raw20ChunkNode3935,raw20ChunkNode4073] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw20_chunk_evidence_2969
  · exact raw20_chunk_evidence_3126
  · exact raw20_chunk_evidence_3142
  · exact raw20_chunk_evidence_3161
  · exact raw20_chunk_evidence_3174
  · exact raw20_chunk_evidence_3223
  · exact raw20_chunk_evidence_3272
  · exact raw20_chunk_evidence_3321
  · exact raw20_chunk_evidence_3355
  · exact raw20_chunk_evidence_3389
  · exact raw20_chunk_evidence_3410
  · exact raw20_chunk_evidence_3431
  · exact raw20_chunk_evidence_3536
  · exact raw20_chunk_evidence_3641
  · exact raw20_chunk_evidence_3734
  · exact raw20_chunk_evidence_3813
  · exact raw20_chunk_evidence_3892
  · exact raw20_chunk_evidence_3935
  · exact raw20_chunk_evidence_4073

theorem raw20_chunk_evidence_2967 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2967 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace2 raw20ChunkPlan3
    raw20ChunkNode2967 raw20_chunk_children_2967
  intro child hc
  change child∈[raw20ChunkNode2968] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw20_chunk_evidence_2968

theorem raw20_chunk_evidence_2966 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport1 raw20ChunkPlan1 raw20ChunkNode2966 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace1 raw20ChunkPlan2
    raw20ChunkNode2966 raw20_chunk_children_2966
  intro child hc
  change child∈[raw20ChunkNode2967,raw20ChunkNode4164,raw20ChunkNode4174,raw20ChunkNode4184,raw20ChunkNode4210,raw20ChunkNode4232,raw20ChunkNode4239,raw20ChunkNode4246,raw20ChunkNode4274,raw20ChunkNode4281,raw20ChunkNode4288,raw20ChunkNode4295,raw20ChunkNode4302,raw20ChunkNode4314,raw20ChunkNode4326,raw20ChunkNode4333,raw20ChunkNode4340,raw20ChunkNode4349,raw20ChunkNode4358,raw20ChunkNode4368,raw20ChunkNode4375,raw20ChunkNode4382,raw20ChunkNode4389,raw20ChunkNode4396,raw20ChunkNode4403,raw20ChunkNode4410,raw20ChunkNode4417,raw20ChunkNode4424,raw20ChunkNode4436,raw20ChunkNode4448,raw20ChunkNode4455,raw20ChunkNode4462,raw20ChunkNode4471,raw20ChunkNode4480,raw20ChunkNode4487,raw20ChunkNode4494,raw20ChunkNode4501,raw20ChunkNode4508,raw20ChunkNode4515,raw20ChunkNode4522,raw20ChunkNode4529,raw20ChunkNode4545,raw20ChunkNode4554,raw20ChunkNode4563,raw20ChunkNode4572,raw20ChunkNode4581,raw20ChunkNode4588,raw20ChunkNode4602,raw20ChunkNode4616,raw20ChunkNode4632,raw20ChunkNode4668,raw20ChunkNode4704,raw20ChunkNode4721] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw20_chunk_evidence_2967
  · exact raw20_chunk_evidence_4164
  · exact raw20_chunk_evidence_4174
  · exact raw20_chunk_evidence_4184
  · exact raw20_chunk_evidence_4210
  · exact raw20_chunk_evidence_4232
  · exact raw20_chunk_evidence_4239
  · exact raw20_chunk_evidence_4246
  · exact raw20_chunk_evidence_4274
  · exact raw20_chunk_evidence_4281
  · exact raw20_chunk_evidence_4288
  · exact raw20_chunk_evidence_4295
  · exact raw20_chunk_evidence_4302
  · exact raw20_chunk_evidence_4314
  · exact raw20_chunk_evidence_4326
  · exact raw20_chunk_evidence_4333
  · exact raw20_chunk_evidence_4340
  · exact raw20_chunk_evidence_4349
  · exact raw20_chunk_evidence_4358
  · exact raw20_chunk_evidence_4368
  · exact raw20_chunk_evidence_4375
  · exact raw20_chunk_evidence_4382
  · exact raw20_chunk_evidence_4389
  · exact raw20_chunk_evidence_4396
  · exact raw20_chunk_evidence_4403
  · exact raw20_chunk_evidence_4410
  · exact raw20_chunk_evidence_4417
  · exact raw20_chunk_evidence_4424
  · exact raw20_chunk_evidence_4436
  · exact raw20_chunk_evidence_4448
  · exact raw20_chunk_evidence_4455
  · exact raw20_chunk_evidence_4462
  · exact raw20_chunk_evidence_4471
  · exact raw20_chunk_evidence_4480
  · exact raw20_chunk_evidence_4487
  · exact raw20_chunk_evidence_4494
  · exact raw20_chunk_evidence_4501
  · exact raw20_chunk_evidence_4508
  · exact raw20_chunk_evidence_4515
  · exact raw20_chunk_evidence_4522
  · exact raw20_chunk_evidence_4529
  · exact raw20_chunk_evidence_4545
  · exact raw20_chunk_evidence_4554
  · exact raw20_chunk_evidence_4563
  · exact raw20_chunk_evidence_4572
  · exact raw20_chunk_evidence_4581
  · exact raw20_chunk_evidence_4588
  · exact raw20_chunk_evidence_4602
  · exact raw20_chunk_evidence_4616
  · exact raw20_chunk_evidence_4632
  · exact raw20_chunk_evidence_4668
  · exact raw20_chunk_evidence_4704
  · exact raw20_chunk_evidence_4721

theorem raw20_chunk_evidence_1538 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode1538 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode1538 raw20_chunk_children_1538
  intro child hc
  change child∈[raw20ChunkNode1539,raw20ChunkNode1542,raw20ChunkNode1544,raw20ChunkNode1546,raw20ChunkNode1548,raw20ChunkNode1550,raw20ChunkNode1552,raw20ChunkNode1554,raw20ChunkNode1556,raw20ChunkNode1558,raw20ChunkNode1560,raw20ChunkNode1562,raw20ChunkNode1565,raw20ChunkNode1568,raw20ChunkNode1571,raw20ChunkNode1574,raw20ChunkNode1577,raw20ChunkNode1580,raw20ChunkNode1583,raw20ChunkNode1586,raw20ChunkNode1589,raw20ChunkNode1592,raw20ChunkNode1595,raw20ChunkNode1598,raw20ChunkNode1601,raw20ChunkNode1604,raw20ChunkNode1607,raw20ChunkNode1610,raw20ChunkNode1613,raw20ChunkNode1616,raw20ChunkNode1619,raw20ChunkNode1622,raw20ChunkNode1625] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw20_chunk_evidence_1539
  · exact raw20_chunk_evidence_1542
  · exact raw20_chunk_evidence_1544
  · exact raw20_chunk_evidence_1546
  · exact raw20_chunk_evidence_1548
  · exact raw20_chunk_evidence_1550
  · exact raw20_chunk_evidence_1552
  · exact raw20_chunk_evidence_1554
  · exact raw20_chunk_evidence_1556
  · exact raw20_chunk_evidence_1558
  · exact raw20_chunk_evidence_1560
  · exact raw20_chunk_evidence_1562
  · exact raw20_chunk_evidence_1565
  · exact raw20_chunk_evidence_1568
  · exact raw20_chunk_evidence_1571
  · exact raw20_chunk_evidence_1574
  · exact raw20_chunk_evidence_1577
  · exact raw20_chunk_evidence_1580
  · exact raw20_chunk_evidence_1583
  · exact raw20_chunk_evidence_1586
  · exact raw20_chunk_evidence_1589
  · exact raw20_chunk_evidence_1592
  · exact raw20_chunk_evidence_1595
  · exact raw20_chunk_evidence_1598
  · exact raw20_chunk_evidence_1601
  · exact raw20_chunk_evidence_1604
  · exact raw20_chunk_evidence_1607
  · exact raw20_chunk_evidence_1610
  · exact raw20_chunk_evidence_1613
  · exact raw20_chunk_evidence_1616
  · exact raw20_chunk_evidence_1619
  · exact raw20_chunk_evidence_1622
  · exact raw20_chunk_evidence_1625

theorem raw20_chunk_evidence_1537 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode1537 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode1537 raw20_chunk_children_1537
  intro child hc
  change child∈[raw20ChunkNode1538] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw20_chunk_evidence_1538

theorem raw20_chunk_evidence_1376 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode1376 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode1376 raw20_chunk_children_1376
  intro child hc
  change child∈[raw20ChunkNode1377,raw20ChunkNode1380,raw20ChunkNode1382,raw20ChunkNode1384,raw20ChunkNode1386,raw20ChunkNode1388,raw20ChunkNode1390,raw20ChunkNode1392,raw20ChunkNode1394,raw20ChunkNode1396,raw20ChunkNode1398,raw20ChunkNode1400,raw20ChunkNode1402,raw20ChunkNode1405,raw20ChunkNode1408,raw20ChunkNode1411,raw20ChunkNode1414,raw20ChunkNode1417,raw20ChunkNode1420,raw20ChunkNode1423,raw20ChunkNode1426,raw20ChunkNode1429,raw20ChunkNode1432,raw20ChunkNode1435,raw20ChunkNode1438,raw20ChunkNode1441,raw20ChunkNode1444,raw20ChunkNode1447,raw20ChunkNode1450,raw20ChunkNode1453,raw20ChunkNode1456,raw20ChunkNode1459,raw20ChunkNode1462,raw20ChunkNode1465,raw20ChunkNode1468,raw20ChunkNode1471,raw20ChunkNode1474,raw20ChunkNode1477,raw20ChunkNode1480,raw20ChunkNode1483,raw20ChunkNode1486,raw20ChunkNode1489,raw20ChunkNode1492,raw20ChunkNode1495,raw20ChunkNode1498,raw20ChunkNode1501,raw20ChunkNode1504,raw20ChunkNode1507,raw20ChunkNode1510,raw20ChunkNode1513,raw20ChunkNode1516,raw20ChunkNode1519,raw20ChunkNode1522,raw20ChunkNode1525,raw20ChunkNode1528,raw20ChunkNode1531,raw20ChunkNode1534] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw20_chunk_evidence_1377
  · exact raw20_chunk_evidence_1380
  · exact raw20_chunk_evidence_1382
  · exact raw20_chunk_evidence_1384
  · exact raw20_chunk_evidence_1386
  · exact raw20_chunk_evidence_1388
  · exact raw20_chunk_evidence_1390
  · exact raw20_chunk_evidence_1392
  · exact raw20_chunk_evidence_1394
  · exact raw20_chunk_evidence_1396
  · exact raw20_chunk_evidence_1398
  · exact raw20_chunk_evidence_1400
  · exact raw20_chunk_evidence_1402
  · exact raw20_chunk_evidence_1405
  · exact raw20_chunk_evidence_1408
  · exact raw20_chunk_evidence_1411
  · exact raw20_chunk_evidence_1414
  · exact raw20_chunk_evidence_1417
  · exact raw20_chunk_evidence_1420
  · exact raw20_chunk_evidence_1423
  · exact raw20_chunk_evidence_1426
  · exact raw20_chunk_evidence_1429
  · exact raw20_chunk_evidence_1432
  · exact raw20_chunk_evidence_1435
  · exact raw20_chunk_evidence_1438
  · exact raw20_chunk_evidence_1441
  · exact raw20_chunk_evidence_1444
  · exact raw20_chunk_evidence_1447
  · exact raw20_chunk_evidence_1450
  · exact raw20_chunk_evidence_1453
  · exact raw20_chunk_evidence_1456
  · exact raw20_chunk_evidence_1459
  · exact raw20_chunk_evidence_1462
  · exact raw20_chunk_evidence_1465
  · exact raw20_chunk_evidence_1468
  · exact raw20_chunk_evidence_1471
  · exact raw20_chunk_evidence_1474
  · exact raw20_chunk_evidence_1477
  · exact raw20_chunk_evidence_1480
  · exact raw20_chunk_evidence_1483
  · exact raw20_chunk_evidence_1486
  · exact raw20_chunk_evidence_1489
  · exact raw20_chunk_evidence_1492
  · exact raw20_chunk_evidence_1495
  · exact raw20_chunk_evidence_1498
  · exact raw20_chunk_evidence_1501
  · exact raw20_chunk_evidence_1504
  · exact raw20_chunk_evidence_1507
  · exact raw20_chunk_evidence_1510
  · exact raw20_chunk_evidence_1513
  · exact raw20_chunk_evidence_1516
  · exact raw20_chunk_evidence_1519
  · exact raw20_chunk_evidence_1522
  · exact raw20_chunk_evidence_1525
  · exact raw20_chunk_evidence_1528
  · exact raw20_chunk_evidence_1531
  · exact raw20_chunk_evidence_1534

theorem raw20_chunk_evidence_1375 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode1375 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode1375 raw20_chunk_children_1375
  intro child hc
  change child∈[raw20ChunkNode1376] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw20_chunk_evidence_1376

theorem raw20_chunk_evidence_1245 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode1245 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode1245 raw20_chunk_children_1245
  intro child hc
  change child∈[raw20ChunkNode1246,raw20ChunkNode1249,raw20ChunkNode1251,raw20ChunkNode1253,raw20ChunkNode1255,raw20ChunkNode1257,raw20ChunkNode1259,raw20ChunkNode1261,raw20ChunkNode1263,raw20ChunkNode1265,raw20ChunkNode1267,raw20ChunkNode1269,raw20ChunkNode1272,raw20ChunkNode1275,raw20ChunkNode1278,raw20ChunkNode1281,raw20ChunkNode1284,raw20ChunkNode1287,raw20ChunkNode1290,raw20ChunkNode1293,raw20ChunkNode1296,raw20ChunkNode1299,raw20ChunkNode1302,raw20ChunkNode1305,raw20ChunkNode1308,raw20ChunkNode1311,raw20ChunkNode1314,raw20ChunkNode1317,raw20ChunkNode1320,raw20ChunkNode1323,raw20ChunkNode1326] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw20_chunk_evidence_1246
  · exact raw20_chunk_evidence_1249
  · exact raw20_chunk_evidence_1251
  · exact raw20_chunk_evidence_1253
  · exact raw20_chunk_evidence_1255
  · exact raw20_chunk_evidence_1257
  · exact raw20_chunk_evidence_1259
  · exact raw20_chunk_evidence_1261
  · exact raw20_chunk_evidence_1263
  · exact raw20_chunk_evidence_1265
  · exact raw20_chunk_evidence_1267
  · exact raw20_chunk_evidence_1269
  · exact raw20_chunk_evidence_1272
  · exact raw20_chunk_evidence_1275
  · exact raw20_chunk_evidence_1278
  · exact raw20_chunk_evidence_1281
  · exact raw20_chunk_evidence_1284
  · exact raw20_chunk_evidence_1287
  · exact raw20_chunk_evidence_1290
  · exact raw20_chunk_evidence_1293
  · exact raw20_chunk_evidence_1296
  · exact raw20_chunk_evidence_1299
  · exact raw20_chunk_evidence_1302
  · exact raw20_chunk_evidence_1305
  · exact raw20_chunk_evidence_1308
  · exact raw20_chunk_evidence_1311
  · exact raw20_chunk_evidence_1314
  · exact raw20_chunk_evidence_1317
  · exact raw20_chunk_evidence_1320
  · exact raw20_chunk_evidence_1323
  · exact raw20_chunk_evidence_1326

theorem raw20_chunk_evidence_1244 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode1244 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode1244 raw20_chunk_children_1244
  intro child hc
  change child∈[raw20ChunkNode1245] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw20_chunk_evidence_1245

theorem raw20_chunk_evidence_1163 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode1163 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode1163 raw20_chunk_children_1163
  intro child hc
  change child∈[raw20ChunkNode1164,raw20ChunkNode1167,raw20ChunkNode1169,raw20ChunkNode1171,raw20ChunkNode1173,raw20ChunkNode1175,raw20ChunkNode1177,raw20ChunkNode1179,raw20ChunkNode1181,raw20ChunkNode1183,raw20ChunkNode1185,raw20ChunkNode1187,raw20ChunkNode1190,raw20ChunkNode1193,raw20ChunkNode1196,raw20ChunkNode1199,raw20ChunkNode1202,raw20ChunkNode1205,raw20ChunkNode1208,raw20ChunkNode1211,raw20ChunkNode1214,raw20ChunkNode1217,raw20ChunkNode1220,raw20ChunkNode1223,raw20ChunkNode1226,raw20ChunkNode1229,raw20ChunkNode1232,raw20ChunkNode1235,raw20ChunkNode1238,raw20ChunkNode1241] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw20_chunk_evidence_1164
  · exact raw20_chunk_evidence_1167
  · exact raw20_chunk_evidence_1169
  · exact raw20_chunk_evidence_1171
  · exact raw20_chunk_evidence_1173
  · exact raw20_chunk_evidence_1175
  · exact raw20_chunk_evidence_1177
  · exact raw20_chunk_evidence_1179
  · exact raw20_chunk_evidence_1181
  · exact raw20_chunk_evidence_1183
  · exact raw20_chunk_evidence_1185
  · exact raw20_chunk_evidence_1187
  · exact raw20_chunk_evidence_1190
  · exact raw20_chunk_evidence_1193
  · exact raw20_chunk_evidence_1196
  · exact raw20_chunk_evidence_1199
  · exact raw20_chunk_evidence_1202
  · exact raw20_chunk_evidence_1205
  · exact raw20_chunk_evidence_1208
  · exact raw20_chunk_evidence_1211
  · exact raw20_chunk_evidence_1214
  · exact raw20_chunk_evidence_1217
  · exact raw20_chunk_evidence_1220
  · exact raw20_chunk_evidence_1223
  · exact raw20_chunk_evidence_1226
  · exact raw20_chunk_evidence_1229
  · exact raw20_chunk_evidence_1232
  · exact raw20_chunk_evidence_1235
  · exact raw20_chunk_evidence_1238
  · exact raw20_chunk_evidence_1241

theorem raw20_chunk_evidence_1162 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode1162 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode1162 raw20_chunk_children_1162
  intro child hc
  change child∈[raw20ChunkNode1163] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw20_chunk_evidence_1163


end FullTurnCertificate
