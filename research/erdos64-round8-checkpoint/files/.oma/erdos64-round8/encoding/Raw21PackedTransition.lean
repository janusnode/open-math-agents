import Raw21PackedPrefixFacts
import Raw21PackedFacts
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw21_chunk_evidence_5791 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode5791 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode5791 raw21_chunk_children_5791
  exact (patternJobs_evidence raw21_pattern_checked_217)
theorem raw21_chunk_evidence_5790 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode5790 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode5790 raw21_chunk_children_5790
  exact (refinementEvidence_singleton raw21_chunk_evidence_5791)
theorem raw21_chunk_evidence_5789 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5789 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode5789 raw21_chunk_children_5789
  exact (refinementEvidence_singleton raw21_chunk_evidence_5790)
theorem raw21_chunk_evidence_4524 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode4524 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode4524 raw21_chunk_children_4524
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_204) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_205) (patternJobs_evidence raw21_pattern_checked_206))) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_207) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_208) (patternJobs_evidence raw21_pattern_checked_209)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_210) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_211) (patternJobs_evidence raw21_pattern_checked_212))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_213) (patternJobs_evidence raw21_pattern_checked_214)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_215) (patternJobs_evidence raw21_pattern_checked_216)))))
theorem raw21_chunk_evidence_4523 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode4523 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode4523 raw21_chunk_children_4523
  exact (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4524) (patternJobs_evidence raw21_pattern_checked_203))
theorem raw21_chunk_evidence_4522 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode4522 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode4522 raw21_chunk_children_4522
  exact (refinementEvidence_singleton raw21_chunk_evidence_4523)
theorem raw21_chunk_evidence_4521 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode4521 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode4521 raw21_chunk_children_4521
  exact (refinementEvidence_singleton raw21_chunk_evidence_4522)
theorem raw21_chunk_evidence_4520 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode4520 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace4 raw21ChunkPlan5
    raw21ChunkNode4520 raw21_chunk_children_4520
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4521) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_190) (patternJobs_evidence raw21_pattern_checked_191))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_192) (patternJobs_evidence raw21_pattern_checked_193)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_194) (patternJobs_evidence raw21_pattern_checked_195)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_196) (patternJobs_evidence raw21_pattern_checked_197)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_198) (patternJobs_evidence raw21_pattern_checked_199))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_200) (patternJobs_evidence raw21_pattern_checked_201)) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_5789) (patternJobs_evidence raw21_pattern_checked_202)))))
theorem raw21_chunk_evidence_4519 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport3 raw21ChunkPlan3 raw21ChunkNode4519 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace3 raw21ChunkPlan4
    raw21ChunkNode4519 raw21_chunk_children_4519
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4520) (patternJobs_evidence raw21_pattern_checked_187)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_188) (patternJobs_evidence raw21_pattern_checked_189)))
theorem raw21_chunk_evidence_4518 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode4518 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace2 raw21ChunkPlan3
    raw21ChunkNode4518 raw21_chunk_children_4518
  exact (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4519) (patternJobs_evidence raw21_pattern_checked_186))
theorem raw21_chunk_evidence_4517 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport1 raw21ChunkPlan1 raw21ChunkNode4517 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace1 raw21ChunkPlan2
    raw21ChunkNode4517 raw21_chunk_children_4517
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4518) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_180) (patternJobs_evidence raw21_pattern_checked_181))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_182) (patternJobs_evidence raw21_pattern_checked_183)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_184) (patternJobs_evidence raw21_pattern_checked_185))))
theorem raw21_chunk_evidence_3705 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3705 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode3705 raw21_chunk_children_3705
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_167) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_168) (patternJobs_evidence raw21_pattern_checked_169))) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_170) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_171) (patternJobs_evidence raw21_pattern_checked_172)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_173) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_174) (patternJobs_evidence raw21_pattern_checked_175))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_176) (patternJobs_evidence raw21_pattern_checked_177)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_178) (patternJobs_evidence raw21_pattern_checked_179)))))
theorem raw21_chunk_evidence_3649 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3649 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode3649 raw21_chunk_children_3649
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_153) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_154) (patternJobs_evidence raw21_pattern_checked_155))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_156) (patternJobs_evidence raw21_pattern_checked_157)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_158) (patternJobs_evidence raw21_pattern_checked_159)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_160) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_161) (patternJobs_evidence raw21_pattern_checked_162))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_163) (patternJobs_evidence raw21_pattern_checked_164)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_165) (patternJobs_evidence raw21_pattern_checked_166)))))
theorem raw21_chunk_evidence_3648 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode3648 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode3648 raw21_chunk_children_3648
  exact (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3649) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3705) (patternJobs_evidence raw21_pattern_checked_152)))
theorem raw21_chunk_evidence_3647 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode3647 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode3647 raw21_chunk_children_3647
  exact (refinementEvidence_singleton raw21_chunk_evidence_3648)
theorem raw21_chunk_evidence_3646 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode3646 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode3646 raw21_chunk_children_3646
  exact (refinementEvidence_singleton raw21_chunk_evidence_3647)
theorem raw21_chunk_evidence_3585 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3585 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode3585 raw21_chunk_children_3585
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_137) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_138) (patternJobs_evidence raw21_pattern_checked_139))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_140) (patternJobs_evidence raw21_pattern_checked_141)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_142) (patternJobs_evidence raw21_pattern_checked_143)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_144) (patternJobs_evidence raw21_pattern_checked_145)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_146) (patternJobs_evidence raw21_pattern_checked_147))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_148) (patternJobs_evidence raw21_pattern_checked_149)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_150) (patternJobs_evidence raw21_pattern_checked_151)))))
theorem raw21_chunk_evidence_3522 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode3522 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode3522 raw21_chunk_children_3522
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_121) (patternJobs_evidence raw21_pattern_checked_122)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_123) (patternJobs_evidence raw21_pattern_checked_124))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_125) (patternJobs_evidence raw21_pattern_checked_126)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_127) (patternJobs_evidence raw21_pattern_checked_128)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_129) (patternJobs_evidence raw21_pattern_checked_130)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_131) (patternJobs_evidence raw21_pattern_checked_132))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_133) (patternJobs_evidence raw21_pattern_checked_134)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_135) (patternJobs_evidence raw21_pattern_checked_136)))))
theorem raw21_chunk_evidence_3521 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode3521 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode3521 raw21_chunk_children_3521
  exact (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3522) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3585) (patternJobs_evidence raw21_pattern_checked_120)))
theorem raw21_chunk_evidence_3520 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode3520 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode3520 raw21_chunk_children_3520
  exact (refinementEvidence_singleton raw21_chunk_evidence_3521)
theorem raw21_chunk_evidence_3519 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode3519 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode3519 raw21_chunk_children_3519
  exact (refinementEvidence_singleton raw21_chunk_evidence_3520)
theorem raw21_chunk_evidence_3360 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode3360 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode3360 raw21_chunk_children_3360
  exact (patternJobs_evidence raw21_pattern_checked_119)
theorem raw21_chunk_evidence_3359 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode3359 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode3359 raw21_chunk_children_3359
  exact (refinementEvidence_singleton raw21_chunk_evidence_3360)
theorem raw21_chunk_evidence_3358 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode3358 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode3358 raw21_chunk_children_3358
  exact (refinementEvidence_singleton raw21_chunk_evidence_3359)
theorem raw21_chunk_evidence_3271 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode3271 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode3271 raw21_chunk_children_3271
  exact (patternJobs_evidence raw21_pattern_checked_118)
theorem raw21_chunk_evidence_3270 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode3270 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode3270 raw21_chunk_children_3270
  exact (refinementEvidence_singleton raw21_chunk_evidence_3271)
theorem raw21_chunk_evidence_3269 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode3269 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode3269 raw21_chunk_children_3269
  exact (refinementEvidence_singleton raw21_chunk_evidence_3270)
theorem raw21_chunk_evidence_3182 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode3182 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode3182 raw21_chunk_children_3182
  exact (patternJobs_evidence raw21_pattern_checked_117)
theorem raw21_chunk_evidence_3181 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode3181 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode3181 raw21_chunk_children_3181
  exact (refinementEvidence_singleton raw21_chunk_evidence_3182)
theorem raw21_chunk_evidence_3180 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode3180 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode3180 raw21_chunk_children_3180
  exact (refinementEvidence_singleton raw21_chunk_evidence_3181)
theorem raw21_chunk_evidence_3089 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode3089 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode3089 raw21_chunk_children_3089
  exact (patternJobs_evidence raw21_pattern_checked_116)
theorem raw21_chunk_evidence_3088 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode3088 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode3088 raw21_chunk_children_3088
  exact (refinementEvidence_singleton raw21_chunk_evidence_3089)
theorem raw21_chunk_evidence_3087 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode3087 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode3087 raw21_chunk_children_3087
  exact (refinementEvidence_singleton raw21_chunk_evidence_3088)
theorem raw21_chunk_evidence_3000 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode3000 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode3000 raw21_chunk_children_3000
  exact (patternJobs_evidence raw21_pattern_checked_115)
theorem raw21_chunk_evidence_2999 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode2999 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode2999 raw21_chunk_children_2999
  exact (refinementEvidence_singleton raw21_chunk_evidence_3000)
theorem raw21_chunk_evidence_2998 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2998 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode2998 raw21_chunk_children_2998
  exact (refinementEvidence_singleton raw21_chunk_evidence_2999)
theorem raw21_chunk_evidence_2911 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode2911 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode2911 raw21_chunk_children_2911
  exact (patternJobs_evidence raw21_pattern_checked_114)
theorem raw21_chunk_evidence_2910 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode2910 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode2910 raw21_chunk_children_2910
  exact (refinementEvidence_singleton raw21_chunk_evidence_2911)
theorem raw21_chunk_evidence_2909 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2909 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode2909 raw21_chunk_children_2909
  exact (refinementEvidence_singleton raw21_chunk_evidence_2910)
theorem raw21_chunk_evidence_2585 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode2585 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode2585 raw21_chunk_children_2585
  exact (patternJobs_evidence raw21_pattern_checked_113)
theorem raw21_chunk_evidence_2584 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode2584 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode2584 raw21_chunk_children_2584
  exact (refinementEvidence_singleton raw21_chunk_evidence_2585)
theorem raw21_chunk_evidence_2583 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2583 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode2583 raw21_chunk_children_2583
  exact (refinementEvidence_singleton raw21_chunk_evidence_2584)
theorem raw21_chunk_evidence_2530 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode2530 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode2530 raw21_chunk_children_2530
  exact (patternJobs_evidence raw21_pattern_checked_112)
theorem raw21_chunk_evidence_2529 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode2529 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode2529 raw21_chunk_children_2529
  exact (refinementEvidence_singleton raw21_chunk_evidence_2530)
theorem raw21_chunk_evidence_2528 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2528 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode2528 raw21_chunk_children_2528
  exact (refinementEvidence_singleton raw21_chunk_evidence_2529)
theorem raw21_chunk_evidence_2471 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode2471 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode2471 raw21_chunk_children_2471
  exact (patternJobs_evidence raw21_pattern_checked_111)
theorem raw21_chunk_evidence_2470 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode2470 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode2470 raw21_chunk_children_2470
  exact (refinementEvidence_singleton raw21_chunk_evidence_2471)
theorem raw21_chunk_evidence_2469 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode2469 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode2469 raw21_chunk_children_2469
  exact (refinementEvidence_singleton raw21_chunk_evidence_2470)
theorem raw21_chunk_evidence_1539 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode1539 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode1539 raw21_chunk_children_1539
  exact (patternJobs_evidence raw21_pattern_checked_110)
theorem raw21_chunk_evidence_1538 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode1538 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode1538 raw21_chunk_children_1538
  exact (refinementEvidence_singleton raw21_chunk_evidence_1539)
theorem raw21_chunk_evidence_1537 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode1537 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode1537 raw21_chunk_children_1537
  exact (refinementEvidence_singleton raw21_chunk_evidence_1538)
theorem raw21_chunk_evidence_1214 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode1214 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode1214 raw21_chunk_children_1214
  exact (patternJobs_evidence raw21_pattern_checked_109)
theorem raw21_chunk_evidence_1213 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode1213 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode1213 raw21_chunk_children_1213
  exact (refinementEvidence_singleton raw21_chunk_evidence_1214)
theorem raw21_chunk_evidence_1212 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode1212 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode1212 raw21_chunk_children_1212
  exact (refinementEvidence_singleton raw21_chunk_evidence_1213)
theorem raw21_chunk_evidence_959 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode959 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode959 raw21_chunk_children_959
  exact (patternJobs_evidence raw21_pattern_checked_108)
theorem raw21_chunk_evidence_958 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode958 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode958 raw21_chunk_children_958
  exact (refinementEvidence_singleton raw21_chunk_evidence_959)
theorem raw21_chunk_evidence_957 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode957 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode957 raw21_chunk_children_957
  exact (refinementEvidence_singleton raw21_chunk_evidence_958)
theorem raw21_chunk_evidence_861 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode861 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode861 raw21_chunk_children_861
  exact (patternJobs_evidence raw21_pattern_checked_107)
theorem raw21_chunk_evidence_860 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode860 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode860 raw21_chunk_children_860
  exact (refinementEvidence_singleton raw21_chunk_evidence_861)
theorem raw21_chunk_evidence_859 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode859 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode859 raw21_chunk_children_859
  exact (refinementEvidence_singleton raw21_chunk_evidence_860)
theorem raw21_chunk_evidence_739 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode739 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode739 raw21_chunk_children_739
  exact (patternJobs_evidence raw21_pattern_checked_106)
theorem raw21_chunk_evidence_738 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode738 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode738 raw21_chunk_children_738
  exact (refinementEvidence_singleton raw21_chunk_evidence_739)
theorem raw21_chunk_evidence_737 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode737 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode737 raw21_chunk_children_737
  exact (refinementEvidence_singleton raw21_chunk_evidence_738)
theorem raw21_chunk_evidence_617 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode617 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode617 raw21_chunk_children_617
  exact (patternJobs_evidence raw21_pattern_checked_105)
theorem raw21_chunk_evidence_616 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode616 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode616 raw21_chunk_children_616
  exact (refinementEvidence_singleton raw21_chunk_evidence_617)
theorem raw21_chunk_evidence_615 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode615 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode615 raw21_chunk_children_615
  exact (refinementEvidence_singleton raw21_chunk_evidence_616)
theorem raw21_chunk_evidence_519 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode519 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode519 raw21_chunk_children_519
  exact (patternJobs_evidence raw21_pattern_checked_104)
theorem raw21_chunk_evidence_518 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode518 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode518 raw21_chunk_children_518
  exact (refinementEvidence_singleton raw21_chunk_evidence_519)
theorem raw21_chunk_evidence_517 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode517 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode517 raw21_chunk_children_517
  exact (refinementEvidence_singleton raw21_chunk_evidence_518)
theorem raw21_chunk_evidence_375 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode375 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode375 raw21_chunk_children_375
  exact (patternJobs_evidence raw21_pattern_checked_103)
theorem raw21_chunk_evidence_374 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode374 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode374 raw21_chunk_children_374
  exact (refinementEvidence_singleton raw21_chunk_evidence_375)
theorem raw21_chunk_evidence_373 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode373 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode373 raw21_chunk_children_373
  exact (refinementEvidence_singleton raw21_chunk_evidence_374)
theorem raw21_chunk_evidence_274 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode274 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode274 raw21_chunk_children_274
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_87) (patternJobs_evidence raw21_pattern_checked_88)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_89) (patternJobs_evidence raw21_pattern_checked_90))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_91) (patternJobs_evidence raw21_pattern_checked_92)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_93) (patternJobs_evidence raw21_pattern_checked_94)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_95) (patternJobs_evidence raw21_pattern_checked_96)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_97) (patternJobs_evidence raw21_pattern_checked_98))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_99) (patternJobs_evidence raw21_pattern_checked_100)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_101) (patternJobs_evidence raw21_pattern_checked_102)))))
theorem raw21_chunk_evidence_273 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode273 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode273 raw21_chunk_children_273
  exact (refinementEvidence_singleton raw21_chunk_evidence_274)
theorem raw21_chunk_evidence_272 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode272 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode272 raw21_chunk_children_272
  exact (refinementEvidence_singleton raw21_chunk_evidence_273)
theorem raw21_chunk_evidence_271 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode271 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode271 raw21_chunk_children_271
  exact (refinementEvidence_singleton raw21_chunk_evidence_272)
theorem raw21_chunk_evidence_172 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode172 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode172 raw21_chunk_children_172
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_71) (patternJobs_evidence raw21_pattern_checked_72)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_73) (patternJobs_evidence raw21_pattern_checked_74))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_75) (patternJobs_evidence raw21_pattern_checked_76)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_77) (patternJobs_evidence raw21_pattern_checked_78)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_79) (patternJobs_evidence raw21_pattern_checked_80)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_81) (patternJobs_evidence raw21_pattern_checked_82))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_83) (patternJobs_evidence raw21_pattern_checked_84)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_85) (patternJobs_evidence raw21_pattern_checked_86)))))
theorem raw21_chunk_evidence_171 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode171 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode171 raw21_chunk_children_171
  exact (refinementEvidence_singleton raw21_chunk_evidence_172)
theorem raw21_chunk_evidence_170 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode170 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode170 raw21_chunk_children_170
  exact (refinementEvidence_singleton raw21_chunk_evidence_171)
theorem raw21_chunk_evidence_169 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode169 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode169 raw21_chunk_children_169
  exact (refinementEvidence_singleton raw21_chunk_evidence_170)
theorem raw21_chunk_evidence_86 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode86 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode86 raw21_chunk_children_86
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_52) (patternJobs_evidence raw21_pattern_checked_53)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_54) (patternJobs_evidence raw21_pattern_checked_55))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_56) (patternJobs_evidence raw21_pattern_checked_57)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_58) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_59) (patternJobs_evidence raw21_pattern_checked_60))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_61) (patternJobs_evidence raw21_pattern_checked_62)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_63) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_64) (patternJobs_evidence raw21_pattern_checked_65)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_66) (patternJobs_evidence raw21_pattern_checked_67)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_68) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_69) (patternJobs_evidence raw21_pattern_checked_70))))))
theorem raw21_chunk_evidence_8 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport8 raw21ChunkPlan8 raw21ChunkNode8 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace8 raw21ChunkPlan9
    raw21ChunkNode8 raw21_chunk_children_8
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_32) (patternJobs_evidence raw21_pattern_checked_33)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_34) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_35) (patternJobs_evidence raw21_pattern_checked_36)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_37) (patternJobs_evidence raw21_pattern_checked_38)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_39) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_40) (patternJobs_evidence raw21_pattern_checked_41))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_42) (patternJobs_evidence raw21_pattern_checked_43)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_44) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_45) (patternJobs_evidence raw21_pattern_checked_46)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_47) (patternJobs_evidence raw21_pattern_checked_48)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_49) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_50) (patternJobs_evidence raw21_pattern_checked_51))))))
theorem raw21_chunk_evidence_7 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport7 raw21ChunkPlan7 raw21ChunkNode7 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace7 raw21ChunkPlan8
    raw21ChunkNode7 raw21_chunk_children_7
  exact (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_8) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_86) (patternJobs_evidence raw21_pattern_checked_31)))
theorem raw21_chunk_evidence_6 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport6 raw21ChunkPlan6 raw21ChunkNode6 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace6 raw21ChunkPlan7
    raw21ChunkNode6 raw21_chunk_children_6
  exact (refinementEvidence_singleton raw21_chunk_evidence_7)
theorem raw21_chunk_evidence_5 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport5 raw21ChunkPlan5 raw21ChunkNode5 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace5 raw21ChunkPlan6
    raw21ChunkNode5 raw21_chunk_children_5
  exact (refinementEvidence_singleton raw21_chunk_evidence_6)
theorem raw21_chunk_evidence_4 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport4 raw21ChunkPlan4 raw21ChunkNode4 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace4 raw21ChunkPlan5
    raw21ChunkNode4 raw21_chunk_children_4
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_5) (refinementEvidence_singleton raw21_chunk_evidence_169)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_11) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_271) (patternJobs_evidence raw21_pattern_checked_12)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_373) (patternJobs_evidence raw21_pattern_checked_13)) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_517) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_14) (refinementEvidence_singleton raw21_chunk_evidence_615))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_15) (refinementEvidence_singleton raw21_chunk_evidence_737)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_16) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_859) (patternJobs_evidence raw21_pattern_checked_17)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_957) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_18) (refinementEvidence_singleton raw21_chunk_evidence_1212))) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_19) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_20) (refinementEvidence_singleton raw21_chunk_evidence_1537)))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_21) (patternJobs_evidence raw21_pattern_checked_22)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_23) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_24) (patternJobs_evidence raw21_pattern_checked_25)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_26) (patternJobs_evidence raw21_pattern_checked_27)) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2469) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2528) (refinementEvidence_singleton raw21_chunk_evidence_2583))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_28) (patternJobs_evidence raw21_pattern_checked_29)) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2909) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2998) (refinementEvidence_singleton raw21_chunk_evidence_3087)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3180) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3269) (refinementEvidence_singleton raw21_chunk_evidence_3358))) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_30) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3519) (refinementEvidence_singleton raw21_chunk_evidence_3646)))))))
theorem raw21_chunk_evidence_3 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport3 raw21ChunkPlan3 raw21ChunkNode3 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace3 raw21ChunkPlan4
    raw21ChunkNode3 raw21_chunk_children_3
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4) (patternJobs_evidence raw21_pattern_checked_8)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_9) (patternJobs_evidence raw21_pattern_checked_10)))
theorem raw21_chunk_evidence_2 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode2 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace2 raw21ChunkPlan3
    raw21ChunkNode2 raw21_chunk_children_2
  exact (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3) (patternJobs_evidence raw21_pattern_checked_7))
theorem raw21_chunk_evidence_1 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport1 raw21ChunkPlan1 raw21ChunkNode1 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace1 raw21ChunkPlan2
    raw21ChunkNode1 raw21_chunk_children_1
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_1) (patternJobs_evidence raw21_pattern_checked_2))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_3) (patternJobs_evidence raw21_pattern_checked_4)) (refinementEvidence_append (patternJobs_evidence raw21_pattern_checked_5) (patternJobs_evidence raw21_pattern_checked_6))))
theorem raw21_chunk_evidence_0 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport0 raw21ChunkPlan0 raw21ChunkNode0 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace0 raw21ChunkPlan1
    raw21ChunkNode0 raw21_chunk_children_0
  exact (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4517) (patternJobs_evidence raw21_pattern_checked_0)))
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
