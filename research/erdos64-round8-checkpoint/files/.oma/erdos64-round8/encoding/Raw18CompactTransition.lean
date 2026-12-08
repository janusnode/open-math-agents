import Raw18CompactPrefixFacts
import Raw18CompactFacts0
import Raw18CompactFacts1
import Raw18CompactFacts2
import Raw18CompactFacts3
import Raw18CompactFacts4
import Raw18CompactFacts5
import Raw18CompactFacts6
import Raw18CompactFacts7
import Raw18CompactFacts8
import Raw18CompactFacts9
import Raw18CompactFacts10
import Raw18CompactFacts11
import Raw18CompactFacts12
import Raw18CompactFacts13
import Raw18CompactFacts14
import Raw18CompactFacts15
import Raw18CompactFacts16
import Raw18CompactFacts17
import Raw18CompactFacts18
import Raw18CompactFacts19
import Raw18CompactFacts20
import Raw18CompactFacts21
import Raw18CompactFacts22
import Raw18CompactFacts23

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem raw18_chunk_evidence_566 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport4 raw18ChunkPlan4 raw18ChunkNode566 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace4 raw18ChunkPlan5
    raw18ChunkNode566 raw18_chunk_children_566
  intro child hc
  change child∈[raw18CompactJob567.tree,raw18CompactJob593.tree,raw18CompactJob607.tree,raw18CompactJob613.tree,raw18CompactJob627.tree,raw18CompactJob633.tree,raw18CompactJob639.tree,raw18CompactJob643.tree,raw18CompactJob649.tree,raw18CompactJob655.tree,raw18CompactJob661.tree,raw18CompactJob667.tree,raw18CompactJob673.tree,raw18CompactJob677.tree,raw18CompactJob683.tree,raw18CompactJob689.tree,raw18CompactJob695.tree,raw18CompactJob701.tree,raw18CompactJob707.tree,raw18CompactJob713.tree,raw18CompactJob719.tree,raw18CompactJob725.tree,raw18CompactJob739.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob567) raw18_compact_checked_17 (by simp [raw18CompactGroup17]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob593) raw18_compact_checked_17 (by simp [raw18CompactGroup17]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob607) raw18_compact_checked_17 (by simp [raw18CompactGroup17]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob613) raw18_compact_checked_18 (by simp [raw18CompactGroup18]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob627) raw18_compact_checked_18 (by simp [raw18CompactGroup18]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob633) raw18_compact_checked_18 (by simp [raw18CompactGroup18]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob639) raw18_compact_checked_18 (by simp [raw18CompactGroup18]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob643) raw18_compact_checked_19 (by simp [raw18CompactGroup19]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob649) raw18_compact_checked_19 (by simp [raw18CompactGroup19]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob655) raw18_compact_checked_19 (by simp [raw18CompactGroup19]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob661) raw18_compact_checked_19 (by simp [raw18CompactGroup19]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob667) raw18_compact_checked_20 (by simp [raw18CompactGroup20]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob673) raw18_compact_checked_20 (by simp [raw18CompactGroup20]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob677) raw18_compact_checked_20 (by simp [raw18CompactGroup20]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob683) raw18_compact_checked_20 (by simp [raw18CompactGroup20]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob689) raw18_compact_checked_21 (by simp [raw18CompactGroup21]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob695) raw18_compact_checked_21 (by simp [raw18CompactGroup21]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob701) raw18_compact_checked_21 (by simp [raw18CompactGroup21]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob707) raw18_compact_checked_21 (by simp [raw18CompactGroup21]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob713) raw18_compact_checked_22 (by simp [raw18CompactGroup22]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob719) raw18_compact_checked_22 (by simp [raw18CompactGroup22]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob725) raw18_compact_checked_22 (by simp [raw18CompactGroup22]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob739) raw18_compact_checked_22 (by simp [raw18CompactGroup22]))

theorem raw18_chunk_evidence_379 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport4 raw18ChunkPlan4 raw18ChunkNode379 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace4 raw18ChunkPlan5
    raw18ChunkNode379 raw18_chunk_children_379
  intro child hc
  change child∈[raw18CompactJob380.tree,raw18CompactJob406.tree,raw18CompactJob420.tree,raw18CompactJob426.tree,raw18CompactJob440.tree,raw18CompactJob446.tree,raw18CompactJob452.tree,raw18CompactJob456.tree,raw18CompactJob462.tree,raw18CompactJob468.tree,raw18CompactJob474.tree,raw18CompactJob480.tree,raw18CompactJob486.tree,raw18CompactJob490.tree,raw18CompactJob496.tree,raw18CompactJob502.tree,raw18CompactJob508.tree,raw18CompactJob514.tree,raw18CompactJob520.tree,raw18CompactJob526.tree,raw18CompactJob532.tree,raw18CompactJob538.tree,raw18CompactJob552.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob380) raw18_compact_checked_11 (by simp [raw18CompactGroup11]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob406) raw18_compact_checked_11 (by simp [raw18CompactGroup11]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob420) raw18_compact_checked_12 (by simp [raw18CompactGroup12]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob426) raw18_compact_checked_12 (by simp [raw18CompactGroup12]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob440) raw18_compact_checked_12 (by simp [raw18CompactGroup12]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob446) raw18_compact_checked_12 (by simp [raw18CompactGroup12]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob452) raw18_compact_checked_13 (by simp [raw18CompactGroup13]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob456) raw18_compact_checked_13 (by simp [raw18CompactGroup13]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob462) raw18_compact_checked_13 (by simp [raw18CompactGroup13]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob468) raw18_compact_checked_13 (by simp [raw18CompactGroup13]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob474) raw18_compact_checked_14 (by simp [raw18CompactGroup14]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob480) raw18_compact_checked_14 (by simp [raw18CompactGroup14]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob486) raw18_compact_checked_14 (by simp [raw18CompactGroup14]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob490) raw18_compact_checked_14 (by simp [raw18CompactGroup14]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob496) raw18_compact_checked_15 (by simp [raw18CompactGroup15]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob502) raw18_compact_checked_15 (by simp [raw18CompactGroup15]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob508) raw18_compact_checked_15 (by simp [raw18CompactGroup15]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob514) raw18_compact_checked_15 (by simp [raw18CompactGroup15]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob520) raw18_compact_checked_16 (by simp [raw18CompactGroup16]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob526) raw18_compact_checked_16 (by simp [raw18CompactGroup16]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob532) raw18_compact_checked_16 (by simp [raw18CompactGroup16]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob538) raw18_compact_checked_16 (by simp [raw18CompactGroup16]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob552) raw18_compact_checked_17 (by simp [raw18CompactGroup17]))

theorem raw18_chunk_evidence_378 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport3 raw18ChunkPlan3 raw18ChunkNode378 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace3 raw18ChunkPlan4
    raw18ChunkNode378 raw18_chunk_children_378
  intro child hc
  change child∈[raw18ChunkNode379,raw18ChunkNode566] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw18_chunk_evidence_379
  · exact raw18_chunk_evidence_566

theorem raw18_chunk_evidence_191 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport4 raw18ChunkPlan4 raw18ChunkNode191 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace4 raw18ChunkPlan5
    raw18ChunkNode191 raw18_chunk_children_191
  intro child hc
  change child∈[raw18CompactJob192.tree,raw18CompactJob218.tree,raw18CompactJob232.tree,raw18CompactJob238.tree,raw18CompactJob252.tree,raw18CompactJob258.tree,raw18CompactJob264.tree,raw18CompactJob268.tree,raw18CompactJob274.tree,raw18CompactJob280.tree,raw18CompactJob286.tree,raw18CompactJob292.tree,raw18CompactJob298.tree,raw18CompactJob302.tree,raw18CompactJob308.tree,raw18CompactJob314.tree,raw18CompactJob320.tree,raw18CompactJob326.tree,raw18CompactJob332.tree,raw18CompactJob338.tree,raw18CompactJob344.tree,raw18CompactJob350.tree,raw18CompactJob364.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob192) raw18_compact_checked_5 (by simp [raw18CompactGroup5]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob218) raw18_compact_checked_6 (by simp [raw18CompactGroup6]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob232) raw18_compact_checked_6 (by simp [raw18CompactGroup6]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob238) raw18_compact_checked_6 (by simp [raw18CompactGroup6]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob252) raw18_compact_checked_6 (by simp [raw18CompactGroup6]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob258) raw18_compact_checked_7 (by simp [raw18CompactGroup7]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob264) raw18_compact_checked_7 (by simp [raw18CompactGroup7]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob268) raw18_compact_checked_7 (by simp [raw18CompactGroup7]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob274) raw18_compact_checked_7 (by simp [raw18CompactGroup7]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob280) raw18_compact_checked_8 (by simp [raw18CompactGroup8]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob286) raw18_compact_checked_8 (by simp [raw18CompactGroup8]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob292) raw18_compact_checked_8 (by simp [raw18CompactGroup8]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob298) raw18_compact_checked_8 (by simp [raw18CompactGroup8]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob302) raw18_compact_checked_9 (by simp [raw18CompactGroup9]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob308) raw18_compact_checked_9 (by simp [raw18CompactGroup9]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob314) raw18_compact_checked_9 (by simp [raw18CompactGroup9]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob320) raw18_compact_checked_9 (by simp [raw18CompactGroup9]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob326) raw18_compact_checked_10 (by simp [raw18CompactGroup10]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob332) raw18_compact_checked_10 (by simp [raw18CompactGroup10]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob338) raw18_compact_checked_10 (by simp [raw18CompactGroup10]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob344) raw18_compact_checked_10 (by simp [raw18CompactGroup10]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob350) raw18_compact_checked_11 (by simp [raw18CompactGroup11]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob364) raw18_compact_checked_11 (by simp [raw18CompactGroup11]))

theorem raw18_chunk_evidence_4 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport4 raw18ChunkPlan4 raw18ChunkNode4 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace4 raw18ChunkPlan5
    raw18ChunkNode4 raw18_chunk_children_4
  intro child hc
  change child∈[raw18CompactJob5.tree,raw18CompactJob31.tree,raw18CompactJob45.tree,raw18CompactJob51.tree,raw18CompactJob65.tree,raw18CompactJob71.tree,raw18CompactJob77.tree,raw18CompactJob81.tree,raw18CompactJob87.tree,raw18CompactJob93.tree,raw18CompactJob99.tree,raw18CompactJob105.tree,raw18CompactJob111.tree,raw18CompactJob115.tree,raw18CompactJob121.tree,raw18CompactJob127.tree,raw18CompactJob133.tree,raw18CompactJob139.tree,raw18CompactJob145.tree,raw18CompactJob151.tree,raw18CompactJob157.tree,raw18CompactJob163.tree,raw18CompactJob177.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob5) raw18_compact_checked_0 (by simp [raw18CompactGroup0]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob31) raw18_compact_checked_0 (by simp [raw18CompactGroup0]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob45) raw18_compact_checked_0 (by simp [raw18CompactGroup0]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob51) raw18_compact_checked_0 (by simp [raw18CompactGroup0]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob65) raw18_compact_checked_1 (by simp [raw18CompactGroup1]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob71) raw18_compact_checked_1 (by simp [raw18CompactGroup1]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob77) raw18_compact_checked_1 (by simp [raw18CompactGroup1]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob81) raw18_compact_checked_1 (by simp [raw18CompactGroup1]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob87) raw18_compact_checked_2 (by simp [raw18CompactGroup2]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob93) raw18_compact_checked_2 (by simp [raw18CompactGroup2]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob99) raw18_compact_checked_2 (by simp [raw18CompactGroup2]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob105) raw18_compact_checked_2 (by simp [raw18CompactGroup2]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob111) raw18_compact_checked_3 (by simp [raw18CompactGroup3]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob115) raw18_compact_checked_3 (by simp [raw18CompactGroup3]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob121) raw18_compact_checked_3 (by simp [raw18CompactGroup3]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob127) raw18_compact_checked_3 (by simp [raw18CompactGroup3]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob133) raw18_compact_checked_4 (by simp [raw18CompactGroup4]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob139) raw18_compact_checked_4 (by simp [raw18CompactGroup4]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob145) raw18_compact_checked_4 (by simp [raw18CompactGroup4]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob151) raw18_compact_checked_4 (by simp [raw18CompactGroup4]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob157) raw18_compact_checked_5 (by simp [raw18CompactGroup5]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob163) raw18_compact_checked_5 (by simp [raw18CompactGroup5]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob177) raw18_compact_checked_5 (by simp [raw18CompactGroup5]))

theorem raw18_chunk_evidence_3 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport3 raw18ChunkPlan3 raw18ChunkNode3 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace3 raw18ChunkPlan4
    raw18ChunkNode3 raw18_chunk_children_3
  intro child hc
  change child∈[raw18ChunkNode4,raw18ChunkNode191] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw18_chunk_evidence_4
  · exact raw18_chunk_evidence_191

theorem raw18_chunk_evidence_2 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport2 raw18ChunkPlan2 raw18ChunkNode2 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace2 raw18ChunkPlan3
    raw18ChunkNode2 raw18_chunk_children_2
  intro child hc
  change child∈[raw18ChunkNode3,raw18ChunkNode378] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw18_chunk_evidence_3
  · exact raw18_chunk_evidence_378

theorem raw18_chunk_evidence_1 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport1 raw18ChunkPlan1 raw18ChunkNode1 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace1 raw18ChunkPlan2
    raw18ChunkNode1 raw18_chunk_children_1
  intro child hc
  change child∈[raw18ChunkNode2,raw18CompactJob753.tree,raw18CompactJob762.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw18_chunk_evidence_2
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob753) raw18_compact_checked_23 (by simp [raw18CompactGroup23]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob762) raw18_compact_checked_23 (by simp [raw18CompactGroup23]))

theorem raw18_chunk_evidence_0 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport0 raw18ChunkPlan0 raw18ChunkNode0 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace0 raw18ChunkPlan1
    raw18ChunkNode0 raw18_chunk_children_0
  intro child hc
  change child∈[raw18ChunkNode1,raw18CompactJob765.tree,raw18CompactJob767.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw18_chunk_evidence_1
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob765) raw18_compact_checked_23 (by simp [raw18CompactGroup23]))
  · exact (pooledRefinementJob_evidence (job:=raw18CompactJob767) raw18_compact_checked_23 (by simp [raw18CompactGroup23]))

theorem raw18_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch18.target.vertexCount rawPatch18.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw18ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert := raw18_chunk_evidence_0
  rw [←raw18_edge_values] at hcert
  exact rawPatch_transition_of_lengthEvidence avoid cover rawPatch18 rawPatch18_positive
    raw18FastNeighbors raw18FastOracle raw18CompactLengthOracle
    raw18_fast_neighbors_valid raw18_fast_oracle_valid raw18_compact_length_summary
    raw18ChunkTargets raw18ChunkSupport0 raw18ChunkPlan0 raw18ChunkNode0
    raw18_chunk_root_support raw18_chunk_root_eq raw18_chunk_plan_valid raw18_chunk_plan_faces hcert f

#print axioms raw18_chunked_transition
end FullTurnCertificate
