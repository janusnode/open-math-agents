import Raw14CompactPrefixFacts
import Raw14CompactFacts0
import Raw14CompactFacts1
import Raw14CompactFacts2
import Raw14CompactFacts3
import Raw14CompactFacts4
import Raw14CompactFacts5
import Raw14CompactFacts6
import Raw14CompactFacts7
import Raw14CompactFacts8
import Raw14CompactFacts9
import Raw14CompactFacts10
import Raw14CompactFacts11
import Raw14CompactFacts12
import Raw14CompactFacts13
import Raw14CompactFacts14
import Raw14CompactFacts15
import Raw14CompactFacts16
import Raw14CompactFacts17
import Raw14CompactFacts18
import Raw14CompactFacts19
import Raw14CompactFacts20
import Raw14CompactFacts21
import Raw14CompactFacts22
import Raw14CompactFacts23
import Raw14CompactFacts24
import Raw14CompactFacts25
import Raw14CompactFacts26
import Raw14CompactFacts27
import Raw14CompactFacts28
import Raw14CompactFacts29
import Raw14CompactFacts30
import Raw14CompactFacts31
import Raw14CompactFacts32
import Raw14CompactFacts33
import Raw14CompactFacts34
import Raw14CompactFacts35
import Raw14CompactFacts36
import Raw14CompactFacts37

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
  change child∈[raw14CompactJob1053.tree,raw14CompactJob1060.tree,raw14CompactJob1065.tree,raw14CompactJob1070.tree,raw14CompactJob1075.tree,raw14CompactJob1080.tree,raw14CompactJob1085.tree,raw14CompactJob1090.tree,raw14CompactJob1095.tree,raw14CompactJob1100.tree,raw14CompactJob1105.tree,raw14CompactJob1110.tree,raw14CompactJob1115.tree,raw14CompactJob1120.tree,raw14CompactJob1125.tree,raw14CompactJob1130.tree,raw14CompactJob1135.tree,raw14CompactJob1140.tree,raw14CompactJob1145.tree,raw14CompactJob1150.tree,raw14CompactJob1155.tree,raw14CompactJob1160.tree,raw14CompactJob1165.tree,raw14CompactJob1170.tree,raw14CompactJob1175.tree,raw14CompactJob1180.tree,raw14CompactJob1185.tree,raw14CompactJob1190.tree,raw14CompactJob1195.tree,raw14CompactJob1200.tree,raw14CompactJob1205.tree,raw14CompactJob1210.tree,raw14CompactJob1215.tree,raw14CompactJob1220.tree,raw14CompactJob1225.tree,raw14CompactJob1230.tree,raw14CompactJob1237.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1053) raw14_compact_checked_21 (by simp [raw14CompactGroup21]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1060) raw14_compact_checked_21 (by simp [raw14CompactGroup21]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1065) raw14_compact_checked_21 (by simp [raw14CompactGroup21]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1070) raw14_compact_checked_22 (by simp [raw14CompactGroup22]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1075) raw14_compact_checked_22 (by simp [raw14CompactGroup22]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1080) raw14_compact_checked_22 (by simp [raw14CompactGroup22]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1085) raw14_compact_checked_22 (by simp [raw14CompactGroup22]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1090) raw14_compact_checked_23 (by simp [raw14CompactGroup23]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1095) raw14_compact_checked_23 (by simp [raw14CompactGroup23]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1100) raw14_compact_checked_23 (by simp [raw14CompactGroup23]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1105) raw14_compact_checked_23 (by simp [raw14CompactGroup23]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1110) raw14_compact_checked_24 (by simp [raw14CompactGroup24]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1115) raw14_compact_checked_24 (by simp [raw14CompactGroup24]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1120) raw14_compact_checked_24 (by simp [raw14CompactGroup24]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1125) raw14_compact_checked_24 (by simp [raw14CompactGroup24]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1130) raw14_compact_checked_25 (by simp [raw14CompactGroup25]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1135) raw14_compact_checked_25 (by simp [raw14CompactGroup25]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1140) raw14_compact_checked_25 (by simp [raw14CompactGroup25]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1145) raw14_compact_checked_25 (by simp [raw14CompactGroup25]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1150) raw14_compact_checked_26 (by simp [raw14CompactGroup26]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1155) raw14_compact_checked_26 (by simp [raw14CompactGroup26]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1160) raw14_compact_checked_26 (by simp [raw14CompactGroup26]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1165) raw14_compact_checked_26 (by simp [raw14CompactGroup26]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1170) raw14_compact_checked_27 (by simp [raw14CompactGroup27]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1175) raw14_compact_checked_27 (by simp [raw14CompactGroup27]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1180) raw14_compact_checked_27 (by simp [raw14CompactGroup27]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1185) raw14_compact_checked_27 (by simp [raw14CompactGroup27]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1190) raw14_compact_checked_28 (by simp [raw14CompactGroup28]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1195) raw14_compact_checked_28 (by simp [raw14CompactGroup28]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1200) raw14_compact_checked_28 (by simp [raw14CompactGroup28]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1205) raw14_compact_checked_28 (by simp [raw14CompactGroup28]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1210) raw14_compact_checked_29 (by simp [raw14CompactGroup29]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1215) raw14_compact_checked_29 (by simp [raw14CompactGroup29]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1220) raw14_compact_checked_29 (by simp [raw14CompactGroup29]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1225) raw14_compact_checked_29 (by simp [raw14CompactGroup29]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1230) raw14_compact_checked_30 (by simp [raw14CompactGroup30]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1237) raw14_compact_checked_30 (by simp [raw14CompactGroup30]))

theorem raw14_chunk_evidence_1051 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14ChunkNode1051 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace2 raw14ChunkPlan3
    raw14ChunkNode1051 raw14_chunk_children_1051
  intro child hc
  change child∈[raw14ChunkNode1052,raw14CompactJob1242.tree,raw14CompactJob1248.tree,raw14CompactJob1254.tree,raw14CompactJob1280.tree,raw14CompactJob1291.tree,raw14CompactJob1302.tree,raw14CompactJob1313.tree,raw14CompactJob1329.tree,raw14CompactJob1335.tree,raw14CompactJob1341.tree,raw14CompactJob1347.tree,raw14CompactJob1353.tree,raw14CompactJob1359.tree,raw14CompactJob1385.tree,raw14CompactJob1411.tree,raw14CompactJob1427.tree,raw14CompactJob1438.tree,raw14CompactJob1449.tree,raw14CompactJob1455.tree,raw14CompactJob1461.tree,raw14CompactJob1467.tree,raw14CompactJob1523.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw14_chunk_evidence_1052
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1242) raw14_compact_checked_30 (by simp [raw14CompactGroup30]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1248) raw14_compact_checked_30 (by simp [raw14CompactGroup30]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1254) raw14_compact_checked_31 (by simp [raw14CompactGroup31]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1280) raw14_compact_checked_31 (by simp [raw14CompactGroup31]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1291) raw14_compact_checked_31 (by simp [raw14CompactGroup31]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1302) raw14_compact_checked_31 (by simp [raw14CompactGroup31]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1313) raw14_compact_checked_32 (by simp [raw14CompactGroup32]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1329) raw14_compact_checked_32 (by simp [raw14CompactGroup32]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1335) raw14_compact_checked_32 (by simp [raw14CompactGroup32]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1341) raw14_compact_checked_32 (by simp [raw14CompactGroup32]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1347) raw14_compact_checked_33 (by simp [raw14CompactGroup33]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1353) raw14_compact_checked_33 (by simp [raw14CompactGroup33]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1359) raw14_compact_checked_33 (by simp [raw14CompactGroup33]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1385) raw14_compact_checked_33 (by simp [raw14CompactGroup33]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1411) raw14_compact_checked_34 (by simp [raw14CompactGroup34]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1427) raw14_compact_checked_34 (by simp [raw14CompactGroup34]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1438) raw14_compact_checked_34 (by simp [raw14CompactGroup34]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1449) raw14_compact_checked_34 (by simp [raw14CompactGroup34]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1455) raw14_compact_checked_35 (by simp [raw14CompactGroup35]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1461) raw14_compact_checked_35 (by simp [raw14CompactGroup35]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1467) raw14_compact_checked_35 (by simp [raw14CompactGroup35]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1523) raw14_compact_checked_35 (by simp [raw14CompactGroup35]))

theorem raw14_chunk_evidence_1050 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport1 raw14ChunkPlan1 raw14ChunkNode1050 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace1 raw14ChunkPlan2
    raw14ChunkNode1050 raw14_chunk_children_1050
  intro child hc
  change child∈[raw14ChunkNode1051,raw14CompactJob1534.tree,raw14CompactJob1541.tree,raw14CompactJob1554.tree,raw14CompactJob1567.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact raw14_chunk_evidence_1051
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1534) raw14_compact_checked_36 (by simp [raw14CompactGroup36]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1541) raw14_compact_checked_36 (by simp [raw14CompactGroup36]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1554) raw14_compact_checked_36 (by simp [raw14CompactGroup36]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1567) raw14_compact_checked_36 (by simp [raw14CompactGroup36]))

theorem raw14_chunk_evidence_3 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode3 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace3 raw14ChunkPlan4
    raw14ChunkNode3 raw14_chunk_children_3
  intro child hc
  change child∈[raw14CompactJob4.tree,raw14CompactJob16.tree,raw14CompactJob25.tree,raw14CompactJob34.tree,raw14CompactJob43.tree,raw14CompactJob52.tree,raw14CompactJob61.tree,raw14CompactJob68.tree,raw14CompactJob77.tree,raw14CompactJob84.tree,raw14CompactJob93.tree,raw14CompactJob100.tree,raw14CompactJob109.tree,raw14CompactJob116.tree,raw14CompactJob125.tree,raw14CompactJob132.tree,raw14CompactJob141.tree,raw14CompactJob148.tree,raw14CompactJob155.tree,raw14CompactJob162.tree,raw14CompactJob169.tree,raw14CompactJob176.tree,raw14CompactJob183.tree,raw14CompactJob190.tree,raw14CompactJob197.tree,raw14CompactJob204.tree,raw14CompactJob211.tree,raw14CompactJob218.tree,raw14CompactJob225.tree,raw14CompactJob232.tree,raw14CompactJob239.tree,raw14CompactJob246.tree,raw14CompactJob253.tree,raw14CompactJob260.tree,raw14CompactJob267.tree,raw14CompactJob274.tree,raw14CompactJob281.tree,raw14CompactJob288.tree,raw14CompactJob295.tree,raw14CompactJob302.tree,raw14CompactJob309.tree,raw14CompactJob316.tree,raw14CompactJob323.tree,raw14CompactJob330.tree,raw14CompactJob337.tree,raw14CompactJob344.tree,raw14CompactJob351.tree,raw14CompactJob358.tree,raw14CompactJob365.tree,raw14CompactJob372.tree,raw14CompactJob379.tree,raw14CompactJob386.tree,raw14CompactJob393.tree,raw14CompactJob403.tree,raw14CompactJob413.tree,raw14CompactJob420.tree,raw14CompactJob427.tree,raw14CompactJob434.tree,raw14CompactJob444.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob4) raw14_compact_checked_0 (by simp [raw14CompactGroup0]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob16) raw14_compact_checked_0 (by simp [raw14CompactGroup0]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob25) raw14_compact_checked_0 (by simp [raw14CompactGroup0]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob34) raw14_compact_checked_0 (by simp [raw14CompactGroup0]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob43) raw14_compact_checked_1 (by simp [raw14CompactGroup1]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob52) raw14_compact_checked_1 (by simp [raw14CompactGroup1]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob61) raw14_compact_checked_1 (by simp [raw14CompactGroup1]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob68) raw14_compact_checked_1 (by simp [raw14CompactGroup1]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob77) raw14_compact_checked_2 (by simp [raw14CompactGroup2]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob84) raw14_compact_checked_2 (by simp [raw14CompactGroup2]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob93) raw14_compact_checked_2 (by simp [raw14CompactGroup2]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob100) raw14_compact_checked_2 (by simp [raw14CompactGroup2]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob109) raw14_compact_checked_3 (by simp [raw14CompactGroup3]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob116) raw14_compact_checked_3 (by simp [raw14CompactGroup3]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob125) raw14_compact_checked_3 (by simp [raw14CompactGroup3]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob132) raw14_compact_checked_3 (by simp [raw14CompactGroup3]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob141) raw14_compact_checked_4 (by simp [raw14CompactGroup4]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob148) raw14_compact_checked_4 (by simp [raw14CompactGroup4]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob155) raw14_compact_checked_4 (by simp [raw14CompactGroup4]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob162) raw14_compact_checked_4 (by simp [raw14CompactGroup4]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob169) raw14_compact_checked_5 (by simp [raw14CompactGroup5]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob176) raw14_compact_checked_5 (by simp [raw14CompactGroup5]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob183) raw14_compact_checked_5 (by simp [raw14CompactGroup5]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob190) raw14_compact_checked_5 (by simp [raw14CompactGroup5]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob197) raw14_compact_checked_6 (by simp [raw14CompactGroup6]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob204) raw14_compact_checked_6 (by simp [raw14CompactGroup6]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob211) raw14_compact_checked_6 (by simp [raw14CompactGroup6]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob218) raw14_compact_checked_6 (by simp [raw14CompactGroup6]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob225) raw14_compact_checked_7 (by simp [raw14CompactGroup7]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob232) raw14_compact_checked_7 (by simp [raw14CompactGroup7]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob239) raw14_compact_checked_7 (by simp [raw14CompactGroup7]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob246) raw14_compact_checked_7 (by simp [raw14CompactGroup7]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob253) raw14_compact_checked_8 (by simp [raw14CompactGroup8]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob260) raw14_compact_checked_8 (by simp [raw14CompactGroup8]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob267) raw14_compact_checked_8 (by simp [raw14CompactGroup8]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob274) raw14_compact_checked_8 (by simp [raw14CompactGroup8]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob281) raw14_compact_checked_9 (by simp [raw14CompactGroup9]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob288) raw14_compact_checked_9 (by simp [raw14CompactGroup9]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob295) raw14_compact_checked_9 (by simp [raw14CompactGroup9]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob302) raw14_compact_checked_9 (by simp [raw14CompactGroup9]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob309) raw14_compact_checked_10 (by simp [raw14CompactGroup10]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob316) raw14_compact_checked_10 (by simp [raw14CompactGroup10]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob323) raw14_compact_checked_10 (by simp [raw14CompactGroup10]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob330) raw14_compact_checked_10 (by simp [raw14CompactGroup10]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob337) raw14_compact_checked_11 (by simp [raw14CompactGroup11]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob344) raw14_compact_checked_11 (by simp [raw14CompactGroup11]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob351) raw14_compact_checked_11 (by simp [raw14CompactGroup11]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob358) raw14_compact_checked_11 (by simp [raw14CompactGroup11]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob365) raw14_compact_checked_12 (by simp [raw14CompactGroup12]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob372) raw14_compact_checked_12 (by simp [raw14CompactGroup12]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob379) raw14_compact_checked_12 (by simp [raw14CompactGroup12]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob386) raw14_compact_checked_12 (by simp [raw14CompactGroup12]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob393) raw14_compact_checked_13 (by simp [raw14CompactGroup13]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob403) raw14_compact_checked_13 (by simp [raw14CompactGroup13]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob413) raw14_compact_checked_13 (by simp [raw14CompactGroup13]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob420) raw14_compact_checked_13 (by simp [raw14CompactGroup13]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob427) raw14_compact_checked_14 (by simp [raw14CompactGroup14]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob434) raw14_compact_checked_14 (by simp [raw14CompactGroup14]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob444) raw14_compact_checked_14 (by simp [raw14CompactGroup14]))

theorem raw14_chunk_evidence_2 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14ChunkNode2 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace2 raw14ChunkPlan3
    raw14ChunkNode2 raw14_chunk_children_2
  intro child hc
  change child∈[raw14ChunkNode3,raw14CompactJob454.tree,raw14CompactJob471.tree,raw14CompactJob479.tree,raw14CompactJob559.tree,raw14CompactJob595.tree,raw14CompactJob617.tree,raw14CompactJob632.tree,raw14CompactJob675.tree,raw14CompactJob683.tree,raw14CompactJob705.tree,raw14CompactJob713.tree,raw14CompactJob728.tree,raw14CompactJob743.tree,raw14CompactJob786.tree,raw14CompactJob822.tree,raw14CompactJob844.tree,raw14CompactJob859.tree,raw14CompactJob881.tree,raw14CompactJob889.tree,raw14CompactJob897.tree,raw14CompactJob905.tree,raw14CompactJob983.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw14_chunk_evidence_3
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob454) raw14_compact_checked_14 (by simp [raw14CompactGroup14]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob471) raw14_compact_checked_15 (by simp [raw14CompactGroup15]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob479) raw14_compact_checked_15 (by simp [raw14CompactGroup15]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob559) raw14_compact_checked_15 (by simp [raw14CompactGroup15]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob595) raw14_compact_checked_15 (by simp [raw14CompactGroup15]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob617) raw14_compact_checked_16 (by simp [raw14CompactGroup16]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob632) raw14_compact_checked_16 (by simp [raw14CompactGroup16]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob675) raw14_compact_checked_16 (by simp [raw14CompactGroup16]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob683) raw14_compact_checked_16 (by simp [raw14CompactGroup16]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob705) raw14_compact_checked_17 (by simp [raw14CompactGroup17]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob713) raw14_compact_checked_17 (by simp [raw14CompactGroup17]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob728) raw14_compact_checked_17 (by simp [raw14CompactGroup17]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob743) raw14_compact_checked_17 (by simp [raw14CompactGroup17]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob786) raw14_compact_checked_18 (by simp [raw14CompactGroup18]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob822) raw14_compact_checked_18 (by simp [raw14CompactGroup18]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob844) raw14_compact_checked_18 (by simp [raw14CompactGroup18]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob859) raw14_compact_checked_18 (by simp [raw14CompactGroup18]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob881) raw14_compact_checked_19 (by simp [raw14CompactGroup19]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob889) raw14_compact_checked_19 (by simp [raw14CompactGroup19]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob897) raw14_compact_checked_19 (by simp [raw14CompactGroup19]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob905) raw14_compact_checked_19 (by simp [raw14CompactGroup19]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob983) raw14_compact_checked_20 (by simp [raw14CompactGroup20]))

theorem raw14_chunk_evidence_1 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport1 raw14ChunkPlan1 raw14ChunkNode1 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace1 raw14ChunkPlan2
    raw14ChunkNode1 raw14_chunk_children_1
  intro child hc
  change child∈[raw14ChunkNode2,raw14CompactJob998.tree,raw14CompactJob1007.tree,raw14CompactJob1024.tree,raw14CompactJob1041.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact raw14_chunk_evidence_2
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob998) raw14_compact_checked_20 (by simp [raw14CompactGroup20]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1007) raw14_compact_checked_20 (by simp [raw14CompactGroup20]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1024) raw14_compact_checked_20 (by simp [raw14CompactGroup20]))
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1041) raw14_compact_checked_21 (by simp [raw14CompactGroup21]))

theorem raw14_chunk_evidence_0 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport0 raw14ChunkPlan0 raw14ChunkNode0 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace0 raw14ChunkPlan1
    raw14ChunkNode0 raw14_chunk_children_0
  intro child hc
  change child∈[raw14ChunkNode1,raw14ChunkNode1050,raw14CompactJob1574.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw14_chunk_evidence_1
  · exact raw14_chunk_evidence_1050
  · exact (pooledRefinementJob_evidence (job:=raw14CompactJob1574) raw14_compact_checked_37 (by simp [raw14CompactGroup37]))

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
