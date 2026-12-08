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
  change child∈[raw21ChunkNode5,raw21ChunkNode169,raw21CompactJob234.tree,raw21ChunkNode271,raw21CompactJob336.tree,raw21ChunkNode373,raw21CompactJob466.tree,raw21ChunkNode517,raw21CompactJob588.tree,raw21ChunkNode615,raw21CompactJob700.tree,raw21ChunkNode737,raw21CompactJob822.tree,raw21ChunkNode859,raw21CompactJob930.tree,raw21ChunkNode957,raw21CompactJob1050.tree,raw21CompactJob1101.tree,raw21CompactJob1154.tree,raw21CompactJob1183.tree,raw21ChunkNode1212,raw21CompactJob1269.tree,raw21CompactJob1294.tree,raw21CompactJob1333.tree,raw21CompactJob1386.tree,raw21CompactJob1409.tree,raw21CompactJob1462.tree,raw21CompactJob1485.tree,raw21CompactJob1524.tree,raw21ChunkNode1537,raw21CompactJob1594.tree,raw21CompactJob1619.tree,raw21CompactJob1648.tree,raw21CompactJob1701.tree,raw21CompactJob1730.tree,raw21CompactJob1757.tree,raw21CompactJob1774.tree,raw21CompactJob1807.tree,raw21CompactJob1828.tree,raw21CompactJob1871.tree,raw21CompactJob1898.tree,raw21CompactJob1935.tree,raw21CompactJob1974.tree,raw21CompactJob1999.tree,raw21CompactJob2038.tree,raw21CompactJob2075.tree,raw21CompactJob2100.tree,raw21CompactJob2143.tree,raw21CompactJob2170.tree,raw21CompactJob2191.tree,raw21CompactJob2224.tree,raw21CompactJob2245.tree,raw21CompactJob2272.tree,raw21CompactJob2289.tree,raw21CompactJob2332.tree,raw21CompactJob2371.tree,raw21CompactJob2422.tree,raw21ChunkNode2469,raw21ChunkNode2528,raw21ChunkNode2583,raw21CompactJob2642.tree,raw21CompactJob2691.tree,raw21CompactJob2742.tree,raw21CompactJob2783.tree,raw21CompactJob2826.tree,raw21CompactJob2865.tree,raw21CompactJob2888.tree,raw21ChunkNode2909,raw21ChunkNode2998,raw21ChunkNode3087,raw21ChunkNode3180,raw21ChunkNode3269,raw21ChunkNode3358,raw21CompactJob3425.tree,raw21CompactJob3472.tree,raw21ChunkNode3519,raw21ChunkNode3646] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_5
  · exact raw21_chunk_evidence_169
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob234) raw21_compact_checked_53 (by simp [raw21CompactGroup53]))
  · exact raw21_chunk_evidence_271
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob336) raw21_compact_checked_68 (by simp [raw21CompactGroup68]))
  · exact raw21_chunk_evidence_373
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob466) raw21_compact_checked_69 (by simp [raw21CompactGroup69]))
  · exact raw21_chunk_evidence_517
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob588) raw21_compact_checked_70 (by simp [raw21CompactGroup70]))
  · exact raw21_chunk_evidence_615
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob700) raw21_compact_checked_70 (by simp [raw21CompactGroup70]))
  · exact raw21_chunk_evidence_737
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob822) raw21_compact_checked_71 (by simp [raw21CompactGroup71]))
  · exact raw21_chunk_evidence_859
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob930) raw21_compact_checked_72 (by simp [raw21CompactGroup72]))
  · exact raw21_chunk_evidence_957
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1050) raw21_compact_checked_73 (by simp [raw21CompactGroup73]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1101) raw21_compact_checked_73 (by simp [raw21CompactGroup73]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1154) raw21_compact_checked_73 (by simp [raw21CompactGroup73]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1183) raw21_compact_checked_73 (by simp [raw21CompactGroup73]))
  · exact raw21_chunk_evidence_1212
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1269) raw21_compact_checked_74 (by simp [raw21CompactGroup74]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1294) raw21_compact_checked_74 (by simp [raw21CompactGroup74]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1333) raw21_compact_checked_75 (by simp [raw21CompactGroup75]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1386) raw21_compact_checked_75 (by simp [raw21CompactGroup75]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1409) raw21_compact_checked_75 (by simp [raw21CompactGroup75]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1462) raw21_compact_checked_75 (by simp [raw21CompactGroup75]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1485) raw21_compact_checked_76 (by simp [raw21CompactGroup76]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1524) raw21_compact_checked_76 (by simp [raw21CompactGroup76]))
  · exact raw21_chunk_evidence_1537
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1594) raw21_compact_checked_77 (by simp [raw21CompactGroup77]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1619) raw21_compact_checked_77 (by simp [raw21CompactGroup77]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1648) raw21_compact_checked_77 (by simp [raw21CompactGroup77]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1701) raw21_compact_checked_77 (by simp [raw21CompactGroup77]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1730) raw21_compact_checked_78 (by simp [raw21CompactGroup78]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1757) raw21_compact_checked_78 (by simp [raw21CompactGroup78]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1774) raw21_compact_checked_78 (by simp [raw21CompactGroup78]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1807) raw21_compact_checked_78 (by simp [raw21CompactGroup78]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1828) raw21_compact_checked_79 (by simp [raw21CompactGroup79]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1871) raw21_compact_checked_79 (by simp [raw21CompactGroup79]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1898) raw21_compact_checked_79 (by simp [raw21CompactGroup79]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1935) raw21_compact_checked_79 (by simp [raw21CompactGroup79]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1974) raw21_compact_checked_80 (by simp [raw21CompactGroup80]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob1999) raw21_compact_checked_80 (by simp [raw21CompactGroup80]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2038) raw21_compact_checked_80 (by simp [raw21CompactGroup80]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2075) raw21_compact_checked_80 (by simp [raw21CompactGroup80]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2100) raw21_compact_checked_81 (by simp [raw21CompactGroup81]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2143) raw21_compact_checked_81 (by simp [raw21CompactGroup81]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2170) raw21_compact_checked_81 (by simp [raw21CompactGroup81]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2191) raw21_compact_checked_81 (by simp [raw21CompactGroup81]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2224) raw21_compact_checked_82 (by simp [raw21CompactGroup82]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2245) raw21_compact_checked_82 (by simp [raw21CompactGroup82]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2272) raw21_compact_checked_82 (by simp [raw21CompactGroup82]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2289) raw21_compact_checked_82 (by simp [raw21CompactGroup82]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2332) raw21_compact_checked_83 (by simp [raw21CompactGroup83]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2371) raw21_compact_checked_83 (by simp [raw21CompactGroup83]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2422) raw21_compact_checked_83 (by simp [raw21CompactGroup83]))
  · exact raw21_chunk_evidence_2469
  · exact raw21_chunk_evidence_2528
  · exact raw21_chunk_evidence_2583
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2642) raw21_compact_checked_85 (by simp [raw21CompactGroup85]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2691) raw21_compact_checked_85 (by simp [raw21CompactGroup85]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2742) raw21_compact_checked_85 (by simp [raw21CompactGroup85]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2783) raw21_compact_checked_86 (by simp [raw21CompactGroup86]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2826) raw21_compact_checked_86 (by simp [raw21CompactGroup86]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2865) raw21_compact_checked_86 (by simp [raw21CompactGroup86]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob2888) raw21_compact_checked_86 (by simp [raw21CompactGroup86]))
  · exact raw21_chunk_evidence_2909
  · exact raw21_chunk_evidence_2998
  · exact raw21_chunk_evidence_3087
  · exact raw21_chunk_evidence_3180
  · exact raw21_chunk_evidence_3269
  · exact raw21_chunk_evidence_3358
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob3425) raw21_compact_checked_91 (by simp [raw21CompactGroup91]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob3472) raw21_compact_checked_91 (by simp [raw21CompactGroup91]))
  · exact raw21_chunk_evidence_3519
  · exact raw21_chunk_evidence_3646

theorem raw21_chunk_evidence_3 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport3 raw21ChunkPlan3 raw21ChunkNode3 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace3 raw21ChunkPlan4
    raw21ChunkNode3 raw21_chunk_children_3
  intro child hc
  change child∈[raw21ChunkNode4,raw21CompactJob3759.tree,raw21CompactJob3794.tree,raw21CompactJob3811.tree,raw21CompactJob3824.tree,raw21CompactJob3847.tree,raw21CompactJob3855.tree,raw21CompactJob3891.tree,raw21CompactJob3927.tree,raw21CompactJob3947.tree,raw21CompactJob3972.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_4
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob3759) raw21_compact_checked_148 (by simp [raw21CompactGroup148]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob3794) raw21_compact_checked_149 (by simp [raw21CompactGroup149]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob3811) raw21_compact_checked_149 (by simp [raw21CompactGroup149]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob3824) raw21_compact_checked_149 (by simp [raw21CompactGroup149]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob3847) raw21_compact_checked_149 (by simp [raw21CompactGroup149]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob3855) raw21_compact_checked_150 (by simp [raw21CompactGroup150]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob3891) raw21_compact_checked_150 (by simp [raw21CompactGroup150]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob3927) raw21_compact_checked_150 (by simp [raw21CompactGroup150]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob3947) raw21_compact_checked_150 (by simp [raw21CompactGroup150]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob3972) raw21_compact_checked_151 (by simp [raw21CompactGroup151]))

theorem raw21_chunk_evidence_2 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport2 raw21ChunkPlan2 raw21ChunkNode2 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace2 raw21ChunkPlan3
    raw21ChunkNode2 raw21_chunk_children_2
  intro child hc
  change child∈[raw21ChunkNode3,raw21CompactJob4056.tree,raw21CompactJob4063.tree,raw21CompactJob4070.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_3
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4056) raw21_compact_checked_151 (by simp [raw21CompactGroup151]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4063) raw21_compact_checked_151 (by simp [raw21CompactGroup151]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4070) raw21_compact_checked_151 (by simp [raw21CompactGroup151]))

theorem raw21_chunk_evidence_1 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport1 raw21ChunkPlan1 raw21ChunkNode1 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace1 raw21ChunkPlan2
    raw21ChunkNode1 raw21_chunk_children_1
  intro child hc
  change child∈[raw21ChunkNode2,raw21CompactJob4083.tree,raw21CompactJob4120.tree,raw21CompactJob4139.tree,raw21CompactJob4152.tree,raw21CompactJob4162.tree,raw21CompactJob4175.tree,raw21CompactJob4180.tree,raw21CompactJob4190.tree,raw21CompactJob4200.tree,raw21CompactJob4213.tree,raw21CompactJob4234.tree,raw21CompactJob4245.tree,raw21CompactJob4250.tree,raw21CompactJob4281.tree,raw21CompactJob4312.tree,raw21CompactJob4325.tree,raw21CompactJob4339.tree,raw21CompactJob4356.tree,raw21CompactJob4369.tree,raw21CompactJob4394.tree,raw21CompactJob4419.tree,raw21CompactJob4455.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw21_chunk_evidence_2
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4083) raw21_compact_checked_152 (by simp [raw21CompactGroup152]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4120) raw21_compact_checked_152 (by simp [raw21CompactGroup152]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4139) raw21_compact_checked_152 (by simp [raw21CompactGroup152]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4152) raw21_compact_checked_152 (by simp [raw21CompactGroup152]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4162) raw21_compact_checked_153 (by simp [raw21CompactGroup153]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4175) raw21_compact_checked_153 (by simp [raw21CompactGroup153]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4180) raw21_compact_checked_153 (by simp [raw21CompactGroup153]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4190) raw21_compact_checked_153 (by simp [raw21CompactGroup153]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4200) raw21_compact_checked_154 (by simp [raw21CompactGroup154]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4213) raw21_compact_checked_154 (by simp [raw21CompactGroup154]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4234) raw21_compact_checked_154 (by simp [raw21CompactGroup154]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4245) raw21_compact_checked_154 (by simp [raw21CompactGroup154]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4250) raw21_compact_checked_155 (by simp [raw21CompactGroup155]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4281) raw21_compact_checked_155 (by simp [raw21CompactGroup155]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4312) raw21_compact_checked_155 (by simp [raw21CompactGroup155]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4325) raw21_compact_checked_155 (by simp [raw21CompactGroup155]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4339) raw21_compact_checked_156 (by simp [raw21CompactGroup156]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4356) raw21_compact_checked_156 (by simp [raw21CompactGroup156]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4369) raw21_compact_checked_156 (by simp [raw21CompactGroup156]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4394) raw21_compact_checked_156 (by simp [raw21CompactGroup156]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4419) raw21_compact_checked_157 (by simp [raw21CompactGroup157]))
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob4455) raw21_compact_checked_157 (by simp [raw21CompactGroup157]))

theorem raw21_chunk_evidence_0 :
    RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune
      raw21ChunkSupport0 raw21ChunkPlan0 raw21ChunkNode0 := by
  apply refinementEvidence_node _ _ _ _ raw21ChunkRefFace0 raw21ChunkPlan1
    raw21ChunkNode0 raw21_chunk_children_0
  intro child hc
  change child∈[raw21ChunkNode1,raw21ChunkNode4517,raw21CompactJob6604.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw21_chunk_evidence_1
  · exact raw21_chunk_evidence_4517
  · exact (pooledRefinementJob_evidence (job:=raw21CompactJob6604) raw21_compact_checked_191 (by simp [raw21CompactGroup191]))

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
