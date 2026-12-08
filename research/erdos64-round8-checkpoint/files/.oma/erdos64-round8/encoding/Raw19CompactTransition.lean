import Raw19CompactPrefixFacts
import Raw19CompactFacts0
import Raw19CompactFacts1
import Raw19CompactFacts2
import Raw19CompactFacts3
import Raw19CompactFacts4
import Raw19CompactFacts5
import Raw19CompactFacts6
import Raw19CompactFacts7
import Raw19CompactFacts8
import Raw19CompactFacts9
import Raw19CompactFacts10
import Raw19CompactFacts11
import Raw19CompactFacts12
import Raw19CompactFacts13
import Raw19CompactFacts14
import Raw19CompactFacts15
import Raw19CompactFacts16
import Raw19CompactFacts17
import Raw19CompactFacts18
import Raw19CompactFacts19
import Raw19CompactFacts20
import Raw19CompactFacts21
import Raw19CompactFacts22
import Raw19CompactFacts23
import Raw19CompactFacts24
import Raw19CompactFacts25
import Raw19CompactFacts26
import Raw19CompactFacts27
import Raw19CompactFacts28
import Raw19CompactFacts29
import Raw19CompactFacts30
import Raw19CompactFacts31
import Raw19CompactFacts32
import Raw19CompactFacts33
import Raw19CompactFacts34
import Raw19CompactFacts35
import Raw19CompactFacts36
import Raw19CompactFacts37
import Raw19CompactFacts38
import Raw19CompactFacts39
import Raw19CompactFacts40
import Raw19CompactFacts41
import Raw19CompactFacts42
import Raw19CompactFacts43
import Raw19CompactFacts44
import Raw19CompactFacts45
import Raw19CompactFacts46
import Raw19CompactFacts47
import Raw19CompactFacts48
import Raw19CompactFacts49
import Raw19CompactFacts50
import Raw19CompactFacts51
import Raw19CompactFacts52
import Raw19CompactFacts53
import Raw19CompactFacts54
import Raw19CompactFacts55
import Raw19CompactFacts56
import Raw19CompactFacts57
import Raw19CompactFacts58
import Raw19CompactFacts59
import Raw19CompactFacts60
import Raw19CompactFacts61
import Raw19CompactFacts62
import Raw19CompactFacts63
import Raw19CompactFacts64
import Raw19CompactFacts65
import Raw19CompactFacts66
import Raw19CompactFacts67
import Raw19CompactFacts68
import Raw19CompactFacts69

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
  change child∈[raw19CompactJob3400.tree,raw19CompactJob3460.tree,raw19CompactJob3500.tree,raw19CompactJob3524.tree,raw19CompactJob3564.tree,raw19CompactJob3588.tree,raw19CompactJob3618.tree,raw19CompactJob3630.tree,raw19CompactJob3670.tree,raw19CompactJob3700.tree,raw19CompactJob3724.tree,raw19CompactJob3764.tree,raw19CompactJob3798.tree,raw19CompactJob3848.tree,raw19CompactJob3874.tree,raw19CompactJob3909.tree,raw19CompactJob3923.tree,raw19CompactJob3967.tree,raw19CompactJob3984.tree,raw19CompactJob4028.tree,raw19CompactJob4063.tree,raw19CompactJob4077.tree,raw19CompactJob4127.tree,raw19CompactJob4153.tree,raw19CompactJob4170.tree,raw19CompactJob4214.tree,raw19CompactJob4243.tree,raw19CompactJob4278.tree,raw19CompactJob4304.tree,raw19CompactJob4330.tree,raw19CompactJob4341.tree,raw19CompactJob4355.tree,raw19CompactJob4360.tree,raw19CompactJob4389.tree,raw19CompactJob4397.tree,raw19CompactJob4423.tree,raw19CompactJob4431.tree,raw19CompactJob4457.tree,raw19CompactJob4474.tree,raw19CompactJob4503.tree,raw19CompactJob4517.tree,raw19CompactJob4543.tree,raw19CompactJob4554.tree,raw19CompactJob4571.tree,raw19CompactJob4579.tree,raw19CompactJob4584.tree,raw19CompactJob4595.tree,raw19CompactJob4600.tree,raw19CompactJob4608.tree,raw19CompactJob4616.tree,raw19CompactJob4627.tree,raw19CompactJob4635.tree,raw19CompactJob4643.tree,raw19CompactJob4648.tree,raw19CompactJob4659.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3400) raw19_compact_checked_43 (by simp [raw19CompactGroup43]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3460) raw19_compact_checked_43 (by simp [raw19CompactGroup43]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3500) raw19_compact_checked_43 (by simp [raw19CompactGroup43]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3524) raw19_compact_checked_43 (by simp [raw19CompactGroup43]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3564) raw19_compact_checked_44 (by simp [raw19CompactGroup44]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3588) raw19_compact_checked_44 (by simp [raw19CompactGroup44]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3618) raw19_compact_checked_44 (by simp [raw19CompactGroup44]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3630) raw19_compact_checked_44 (by simp [raw19CompactGroup44]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3670) raw19_compact_checked_45 (by simp [raw19CompactGroup45]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3700) raw19_compact_checked_45 (by simp [raw19CompactGroup45]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3724) raw19_compact_checked_45 (by simp [raw19CompactGroup45]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3764) raw19_compact_checked_45 (by simp [raw19CompactGroup45]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3798) raw19_compact_checked_46 (by simp [raw19CompactGroup46]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3848) raw19_compact_checked_46 (by simp [raw19CompactGroup46]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3874) raw19_compact_checked_46 (by simp [raw19CompactGroup46]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3909) raw19_compact_checked_46 (by simp [raw19CompactGroup46]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3923) raw19_compact_checked_47 (by simp [raw19CompactGroup47]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3967) raw19_compact_checked_47 (by simp [raw19CompactGroup47]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3984) raw19_compact_checked_47 (by simp [raw19CompactGroup47]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4028) raw19_compact_checked_47 (by simp [raw19CompactGroup47]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4063) raw19_compact_checked_48 (by simp [raw19CompactGroup48]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4077) raw19_compact_checked_48 (by simp [raw19CompactGroup48]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4127) raw19_compact_checked_48 (by simp [raw19CompactGroup48]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4153) raw19_compact_checked_48 (by simp [raw19CompactGroup48]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4170) raw19_compact_checked_49 (by simp [raw19CompactGroup49]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4214) raw19_compact_checked_49 (by simp [raw19CompactGroup49]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4243) raw19_compact_checked_49 (by simp [raw19CompactGroup49]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4278) raw19_compact_checked_49 (by simp [raw19CompactGroup49]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4304) raw19_compact_checked_50 (by simp [raw19CompactGroup50]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4330) raw19_compact_checked_50 (by simp [raw19CompactGroup50]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4341) raw19_compact_checked_50 (by simp [raw19CompactGroup50]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4355) raw19_compact_checked_50 (by simp [raw19CompactGroup50]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4360) raw19_compact_checked_51 (by simp [raw19CompactGroup51]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4389) raw19_compact_checked_51 (by simp [raw19CompactGroup51]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4397) raw19_compact_checked_51 (by simp [raw19CompactGroup51]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4423) raw19_compact_checked_51 (by simp [raw19CompactGroup51]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4431) raw19_compact_checked_52 (by simp [raw19CompactGroup52]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4457) raw19_compact_checked_52 (by simp [raw19CompactGroup52]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4474) raw19_compact_checked_52 (by simp [raw19CompactGroup52]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4503) raw19_compact_checked_52 (by simp [raw19CompactGroup52]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4517) raw19_compact_checked_53 (by simp [raw19CompactGroup53]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4543) raw19_compact_checked_53 (by simp [raw19CompactGroup53]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4554) raw19_compact_checked_53 (by simp [raw19CompactGroup53]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4571) raw19_compact_checked_53 (by simp [raw19CompactGroup53]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4579) raw19_compact_checked_54 (by simp [raw19CompactGroup54]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4584) raw19_compact_checked_54 (by simp [raw19CompactGroup54]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4595) raw19_compact_checked_54 (by simp [raw19CompactGroup54]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4600) raw19_compact_checked_54 (by simp [raw19CompactGroup54]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4608) raw19_compact_checked_55 (by simp [raw19CompactGroup55]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4616) raw19_compact_checked_55 (by simp [raw19CompactGroup55]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4627) raw19_compact_checked_55 (by simp [raw19CompactGroup55]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4635) raw19_compact_checked_55 (by simp [raw19CompactGroup55]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4643) raw19_compact_checked_56 (by simp [raw19CompactGroup56]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4648) raw19_compact_checked_56 (by simp [raw19CompactGroup56]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4659) raw19_compact_checked_56 (by simp [raw19CompactGroup56]))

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
  change child∈[raw19ChunkNode3398,raw19CompactJob4667.tree,raw19CompactJob4693.tree,raw19CompactJob4711.tree,raw19CompactJob4719.tree,raw19CompactJob4727.tree,raw19CompactJob4734.tree,raw19CompactJob4741.tree,raw19CompactJob4751.tree,raw19CompactJob4761.tree,raw19CompactJob4768.tree,raw19CompactJob4775.tree,raw19CompactJob4782.tree,raw19CompactJob4806.tree,raw19CompactJob4813.tree,raw19CompactJob4820.tree,raw19CompactJob4827.tree,raw19CompactJob4834.tree,raw19CompactJob4841.tree,raw19CompactJob4851.tree,raw19CompactJob4861.tree,raw19CompactJob4868.tree,raw19CompactJob4875.tree,raw19CompactJob4882.tree,raw19CompactJob4889.tree,raw19CompactJob4896.tree,raw19CompactJob4903.tree,raw19CompactJob4910.tree,raw19CompactJob4917.tree,raw19CompactJob4929.tree,raw19CompactJob4940.tree,raw19CompactJob4951.tree,raw19CompactJob4962.tree,raw19CompactJob4973.tree,raw19CompactJob4989.tree,raw19CompactJob4996.tree,raw19CompactJob5003.tree,raw19CompactJob5010.tree,raw19CompactJob5017.tree,raw19CompactJob5024.tree,raw19CompactJob5031.tree,raw19CompactJob5038.tree,raw19CompactJob5049.tree,raw19CompactJob5060.tree,raw19CompactJob5108.tree,raw19CompactJob5156.tree,raw19CompactJob5180.tree,raw19CompactJob5200.tree,raw19CompactJob5220.tree,raw19CompactJob5227.tree,raw19CompactJob5238.tree,raw19CompactJob5249.tree,raw19CompactJob5330.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw19_chunk_evidence_3398
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4667) raw19_compact_checked_56 (by simp [raw19CompactGroup56]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4693) raw19_compact_checked_57 (by simp [raw19CompactGroup57]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4711) raw19_compact_checked_57 (by simp [raw19CompactGroup57]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4719) raw19_compact_checked_57 (by simp [raw19CompactGroup57]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4727) raw19_compact_checked_57 (by simp [raw19CompactGroup57]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4734) raw19_compact_checked_58 (by simp [raw19CompactGroup58]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4741) raw19_compact_checked_58 (by simp [raw19CompactGroup58]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4751) raw19_compact_checked_58 (by simp [raw19CompactGroup58]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4761) raw19_compact_checked_58 (by simp [raw19CompactGroup58]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4768) raw19_compact_checked_59 (by simp [raw19CompactGroup59]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4775) raw19_compact_checked_59 (by simp [raw19CompactGroup59]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4782) raw19_compact_checked_59 (by simp [raw19CompactGroup59]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4806) raw19_compact_checked_59 (by simp [raw19CompactGroup59]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4813) raw19_compact_checked_60 (by simp [raw19CompactGroup60]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4820) raw19_compact_checked_60 (by simp [raw19CompactGroup60]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4827) raw19_compact_checked_60 (by simp [raw19CompactGroup60]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4834) raw19_compact_checked_60 (by simp [raw19CompactGroup60]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4841) raw19_compact_checked_61 (by simp [raw19CompactGroup61]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4851) raw19_compact_checked_61 (by simp [raw19CompactGroup61]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4861) raw19_compact_checked_61 (by simp [raw19CompactGroup61]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4868) raw19_compact_checked_61 (by simp [raw19CompactGroup61]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4875) raw19_compact_checked_62 (by simp [raw19CompactGroup62]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4882) raw19_compact_checked_62 (by simp [raw19CompactGroup62]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4889) raw19_compact_checked_62 (by simp [raw19CompactGroup62]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4896) raw19_compact_checked_62 (by simp [raw19CompactGroup62]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4903) raw19_compact_checked_63 (by simp [raw19CompactGroup63]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4910) raw19_compact_checked_63 (by simp [raw19CompactGroup63]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4917) raw19_compact_checked_63 (by simp [raw19CompactGroup63]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4929) raw19_compact_checked_63 (by simp [raw19CompactGroup63]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4940) raw19_compact_checked_64 (by simp [raw19CompactGroup64]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4951) raw19_compact_checked_64 (by simp [raw19CompactGroup64]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4962) raw19_compact_checked_64 (by simp [raw19CompactGroup64]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4973) raw19_compact_checked_64 (by simp [raw19CompactGroup64]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4989) raw19_compact_checked_65 (by simp [raw19CompactGroup65]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4996) raw19_compact_checked_65 (by simp [raw19CompactGroup65]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5003) raw19_compact_checked_65 (by simp [raw19CompactGroup65]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5010) raw19_compact_checked_65 (by simp [raw19CompactGroup65]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5017) raw19_compact_checked_66 (by simp [raw19CompactGroup66]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5024) raw19_compact_checked_66 (by simp [raw19CompactGroup66]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5031) raw19_compact_checked_66 (by simp [raw19CompactGroup66]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5038) raw19_compact_checked_66 (by simp [raw19CompactGroup66]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5049) raw19_compact_checked_67 (by simp [raw19CompactGroup67]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5060) raw19_compact_checked_67 (by simp [raw19CompactGroup67]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5108) raw19_compact_checked_67 (by simp [raw19CompactGroup67]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5156) raw19_compact_checked_67 (by simp [raw19CompactGroup67]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5180) raw19_compact_checked_68 (by simp [raw19CompactGroup68]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5200) raw19_compact_checked_68 (by simp [raw19CompactGroup68]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5220) raw19_compact_checked_68 (by simp [raw19CompactGroup68]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5227) raw19_compact_checked_68 (by simp [raw19CompactGroup68]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5238) raw19_compact_checked_69 (by simp [raw19CompactGroup69]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5249) raw19_compact_checked_69 (by simp [raw19CompactGroup69]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5330) raw19_compact_checked_69 (by simp [raw19CompactGroup69]))

theorem raw19_chunk_evidence_3 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport3 raw19ChunkPlan3 raw19ChunkNode3 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace3 raw19ChunkPlan4
    raw19ChunkNode3 raw19_chunk_children_3
  intro child hc
  change child∈[raw19CompactJob4.tree,raw19CompactJob64.tree,raw19CompactJob104.tree,raw19CompactJob128.tree,raw19CompactJob168.tree,raw19CompactJob192.tree,raw19CompactJob222.tree,raw19CompactJob234.tree,raw19CompactJob274.tree,raw19CompactJob304.tree,raw19CompactJob328.tree,raw19CompactJob368.tree,raw19CompactJob402.tree,raw19CompactJob452.tree,raw19CompactJob478.tree,raw19CompactJob513.tree,raw19CompactJob527.tree,raw19CompactJob571.tree,raw19CompactJob588.tree,raw19CompactJob632.tree,raw19CompactJob649.tree,raw19CompactJob684.tree,raw19CompactJob698.tree,raw19CompactJob748.tree,raw19CompactJob774.tree,raw19CompactJob791.tree,raw19CompactJob835.tree,raw19CompactJob864.tree,raw19CompactJob899.tree,raw19CompactJob925.tree,raw19CompactJob951.tree,raw19CompactJob962.tree,raw19CompactJob976.tree,raw19CompactJob1005.tree,raw19CompactJob1013.tree,raw19CompactJob1030.tree,raw19CompactJob1056.tree,raw19CompactJob1064.tree,raw19CompactJob1090.tree,raw19CompactJob1098.tree,raw19CompactJob1115.tree,raw19CompactJob1120.tree,raw19CompactJob1149.tree,raw19CompactJob1157.tree,raw19CompactJob1171.tree,raw19CompactJob1197.tree,raw19CompactJob1208.tree,raw19CompactJob1225.tree,raw19CompactJob1233.tree,raw19CompactJob1241.tree,raw19CompactJob1246.tree,raw19CompactJob1254.tree,raw19CompactJob1259.tree,raw19CompactJob1270.tree,raw19CompactJob1275.tree,raw19CompactJob1283.tree,raw19CompactJob1291.tree,raw19CompactJob1296.tree,raw19CompactJob1304.tree,raw19CompactJob1312.tree,raw19CompactJob1317.tree,raw19CompactJob1328.tree,raw19CompactJob1333.tree,raw19CompactJob1338.tree,raw19CompactJob1346.tree,raw19CompactJob1351.tree,raw19CompactJob1359.tree,raw19CompactJob1364.tree,raw19CompactJob1372.tree,raw19CompactJob1380.tree,raw19CompactJob1388.tree,raw19CompactJob1396.tree,raw19CompactJob1407.tree,raw19CompactJob1418.tree,raw19CompactJob1429.tree,raw19CompactJob1437.tree,raw19CompactJob1445.tree,raw19CompactJob1453.tree,raw19CompactJob1461.tree,raw19CompactJob1469.tree,raw19CompactJob1474.tree,raw19CompactJob1479.tree,raw19CompactJob1506.tree,raw19CompactJob1533.tree,raw19CompactJob1563.tree,raw19CompactJob1590.tree,raw19CompactJob1617.tree,raw19CompactJob1635.tree,raw19CompactJob1650.tree,raw19CompactJob1665.tree,raw19CompactJob1716.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob4) raw19_compact_checked_0 (by simp [raw19CompactGroup0]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob64) raw19_compact_checked_0 (by simp [raw19CompactGroup0]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob104) raw19_compact_checked_0 (by simp [raw19CompactGroup0]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob128) raw19_compact_checked_0 (by simp [raw19CompactGroup0]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob168) raw19_compact_checked_1 (by simp [raw19CompactGroup1]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob192) raw19_compact_checked_1 (by simp [raw19CompactGroup1]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob222) raw19_compact_checked_1 (by simp [raw19CompactGroup1]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob234) raw19_compact_checked_1 (by simp [raw19CompactGroup1]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob274) raw19_compact_checked_2 (by simp [raw19CompactGroup2]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob304) raw19_compact_checked_2 (by simp [raw19CompactGroup2]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob328) raw19_compact_checked_2 (by simp [raw19CompactGroup2]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob368) raw19_compact_checked_2 (by simp [raw19CompactGroup2]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob402) raw19_compact_checked_3 (by simp [raw19CompactGroup3]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob452) raw19_compact_checked_3 (by simp [raw19CompactGroup3]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob478) raw19_compact_checked_3 (by simp [raw19CompactGroup3]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob513) raw19_compact_checked_3 (by simp [raw19CompactGroup3]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob527) raw19_compact_checked_4 (by simp [raw19CompactGroup4]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob571) raw19_compact_checked_4 (by simp [raw19CompactGroup4]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob588) raw19_compact_checked_4 (by simp [raw19CompactGroup4]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob632) raw19_compact_checked_4 (by simp [raw19CompactGroup4]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob649) raw19_compact_checked_5 (by simp [raw19CompactGroup5]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob684) raw19_compact_checked_5 (by simp [raw19CompactGroup5]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob698) raw19_compact_checked_5 (by simp [raw19CompactGroup5]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob748) raw19_compact_checked_5 (by simp [raw19CompactGroup5]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob774) raw19_compact_checked_6 (by simp [raw19CompactGroup6]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob791) raw19_compact_checked_6 (by simp [raw19CompactGroup6]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob835) raw19_compact_checked_6 (by simp [raw19CompactGroup6]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob864) raw19_compact_checked_6 (by simp [raw19CompactGroup6]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob899) raw19_compact_checked_7 (by simp [raw19CompactGroup7]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob925) raw19_compact_checked_7 (by simp [raw19CompactGroup7]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob951) raw19_compact_checked_7 (by simp [raw19CompactGroup7]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob962) raw19_compact_checked_7 (by simp [raw19CompactGroup7]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob976) raw19_compact_checked_8 (by simp [raw19CompactGroup8]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1005) raw19_compact_checked_8 (by simp [raw19CompactGroup8]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1013) raw19_compact_checked_8 (by simp [raw19CompactGroup8]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1030) raw19_compact_checked_8 (by simp [raw19CompactGroup8]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1056) raw19_compact_checked_9 (by simp [raw19CompactGroup9]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1064) raw19_compact_checked_9 (by simp [raw19CompactGroup9]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1090) raw19_compact_checked_9 (by simp [raw19CompactGroup9]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1098) raw19_compact_checked_9 (by simp [raw19CompactGroup9]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1115) raw19_compact_checked_10 (by simp [raw19CompactGroup10]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1120) raw19_compact_checked_10 (by simp [raw19CompactGroup10]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1149) raw19_compact_checked_10 (by simp [raw19CompactGroup10]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1157) raw19_compact_checked_10 (by simp [raw19CompactGroup10]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1171) raw19_compact_checked_11 (by simp [raw19CompactGroup11]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1197) raw19_compact_checked_11 (by simp [raw19CompactGroup11]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1208) raw19_compact_checked_11 (by simp [raw19CompactGroup11]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1225) raw19_compact_checked_11 (by simp [raw19CompactGroup11]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1233) raw19_compact_checked_12 (by simp [raw19CompactGroup12]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1241) raw19_compact_checked_12 (by simp [raw19CompactGroup12]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1246) raw19_compact_checked_12 (by simp [raw19CompactGroup12]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1254) raw19_compact_checked_12 (by simp [raw19CompactGroup12]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1259) raw19_compact_checked_13 (by simp [raw19CompactGroup13]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1270) raw19_compact_checked_13 (by simp [raw19CompactGroup13]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1275) raw19_compact_checked_13 (by simp [raw19CompactGroup13]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1283) raw19_compact_checked_13 (by simp [raw19CompactGroup13]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1291) raw19_compact_checked_14 (by simp [raw19CompactGroup14]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1296) raw19_compact_checked_14 (by simp [raw19CompactGroup14]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1304) raw19_compact_checked_14 (by simp [raw19CompactGroup14]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1312) raw19_compact_checked_14 (by simp [raw19CompactGroup14]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1317) raw19_compact_checked_15 (by simp [raw19CompactGroup15]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1328) raw19_compact_checked_15 (by simp [raw19CompactGroup15]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1333) raw19_compact_checked_15 (by simp [raw19CompactGroup15]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1338) raw19_compact_checked_15 (by simp [raw19CompactGroup15]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1346) raw19_compact_checked_16 (by simp [raw19CompactGroup16]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1351) raw19_compact_checked_16 (by simp [raw19CompactGroup16]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1359) raw19_compact_checked_16 (by simp [raw19CompactGroup16]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1364) raw19_compact_checked_16 (by simp [raw19CompactGroup16]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1372) raw19_compact_checked_17 (by simp [raw19CompactGroup17]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1380) raw19_compact_checked_17 (by simp [raw19CompactGroup17]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1388) raw19_compact_checked_17 (by simp [raw19CompactGroup17]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1396) raw19_compact_checked_17 (by simp [raw19CompactGroup17]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1407) raw19_compact_checked_18 (by simp [raw19CompactGroup18]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1418) raw19_compact_checked_18 (by simp [raw19CompactGroup18]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1429) raw19_compact_checked_18 (by simp [raw19CompactGroup18]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1437) raw19_compact_checked_18 (by simp [raw19CompactGroup18]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1445) raw19_compact_checked_19 (by simp [raw19CompactGroup19]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1453) raw19_compact_checked_19 (by simp [raw19CompactGroup19]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1461) raw19_compact_checked_19 (by simp [raw19CompactGroup19]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1469) raw19_compact_checked_19 (by simp [raw19CompactGroup19]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1474) raw19_compact_checked_20 (by simp [raw19CompactGroup20]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1479) raw19_compact_checked_20 (by simp [raw19CompactGroup20]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1506) raw19_compact_checked_20 (by simp [raw19CompactGroup20]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1533) raw19_compact_checked_20 (by simp [raw19CompactGroup20]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1563) raw19_compact_checked_21 (by simp [raw19CompactGroup21]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1590) raw19_compact_checked_21 (by simp [raw19CompactGroup21]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1617) raw19_compact_checked_21 (by simp [raw19CompactGroup21]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1635) raw19_compact_checked_21 (by simp [raw19CompactGroup21]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1650) raw19_compact_checked_22 (by simp [raw19CompactGroup22]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1665) raw19_compact_checked_22 (by simp [raw19CompactGroup22]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1716) raw19_compact_checked_22 (by simp [raw19CompactGroup22]))

theorem raw19_chunk_evidence_2 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace2 raw19ChunkPlan3
    raw19ChunkNode2 raw19_chunk_children_2
  intro child hc
  change child∈[raw19ChunkNode3,raw19CompactJob1752.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact raw19_chunk_evidence_3
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1752) raw19_compact_checked_22 (by simp [raw19CompactGroup22]))

theorem raw19_chunk_evidence_1 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport1 raw19ChunkPlan1 raw19ChunkNode1 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace1 raw19ChunkPlan2
    raw19ChunkNode1 raw19_chunk_children_1
  intro child hc
  change child∈[raw19ChunkNode2,raw19CompactJob1826.tree,raw19CompactJob1867.tree,raw19CompactJob1888.tree,raw19CompactJob1921.tree,raw19CompactJob1954.tree,raw19CompactJob1978.tree,raw19CompactJob2002.tree,raw19CompactJob2042.tree,raw19CompactJob2070.tree,raw19CompactJob2094.tree,raw19CompactJob2106.tree,raw19CompactJob2115.tree,raw19CompactJob2124.tree,raw19CompactJob2151.tree,raw19CompactJob2158.tree,raw19CompactJob2167.tree,raw19CompactJob2176.tree,raw19CompactJob2185.tree,raw19CompactJob2194.tree,raw19CompactJob2222.tree,raw19CompactJob2237.tree,raw19CompactJob2246.tree,raw19CompactJob2253.tree,raw19CompactJob2262.tree,raw19CompactJob2269.tree,raw19CompactJob2293.tree,raw19CompactJob2305.tree,raw19CompactJob2314.tree,raw19CompactJob2323.tree,raw19CompactJob2335.tree,raw19CompactJob2344.tree,raw19CompactJob2353.tree,raw19CompactJob2365.tree,raw19CompactJob2379.tree,raw19CompactJob2393.tree,raw19CompactJob2407.tree,raw19CompactJob2421.tree,raw19CompactJob2442.tree,raw19CompactJob2451.tree,raw19CompactJob2458.tree,raw19CompactJob2465.tree,raw19CompactJob2474.tree,raw19CompactJob2481.tree,raw19CompactJob2490.tree,raw19CompactJob2497.tree,raw19CompactJob2504.tree,raw19CompactJob2513.tree,raw19CompactJob2520.tree,raw19CompactJob2532.tree,raw19CompactJob2546.tree,raw19CompactJob2560.tree,raw19CompactJob2572.tree,raw19CompactJob2584.tree,raw19CompactJob2596.tree,raw19CompactJob2603.tree,raw19CompactJob2651.tree,raw19CompactJob2699.tree,raw19CompactJob2723.tree,raw19CompactJob2747.tree,raw19CompactJob2772.tree,raw19CompactJob2792.tree,raw19CompactJob2812.tree,raw19CompactJob2819.tree,raw19CompactJob2826.tree,raw19CompactJob2833.tree,raw19CompactJob2847.tree,raw19CompactJob2858.tree,raw19CompactJob2878.tree,raw19CompactJob2898.tree,raw19CompactJob2910.tree,raw19CompactJob2922.tree,raw19CompactJob3003.tree,raw19CompactJob3074.tree,raw19CompactJob3117.tree,raw19CompactJob3138.tree,raw19CompactJob3163.tree,raw19CompactJob3184.tree,raw19CompactJob3215.tree,raw19CompactJob3246.tree,raw19CompactJob3353.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw19_chunk_evidence_2
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1826) raw19_compact_checked_23 (by simp [raw19CompactGroup23]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1867) raw19_compact_checked_23 (by simp [raw19CompactGroup23]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1888) raw19_compact_checked_23 (by simp [raw19CompactGroup23]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1921) raw19_compact_checked_23 (by simp [raw19CompactGroup23]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1954) raw19_compact_checked_24 (by simp [raw19CompactGroup24]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob1978) raw19_compact_checked_24 (by simp [raw19CompactGroup24]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2002) raw19_compact_checked_24 (by simp [raw19CompactGroup24]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2042) raw19_compact_checked_24 (by simp [raw19CompactGroup24]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2070) raw19_compact_checked_25 (by simp [raw19CompactGroup25]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2094) raw19_compact_checked_25 (by simp [raw19CompactGroup25]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2106) raw19_compact_checked_25 (by simp [raw19CompactGroup25]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2115) raw19_compact_checked_25 (by simp [raw19CompactGroup25]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2124) raw19_compact_checked_26 (by simp [raw19CompactGroup26]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2151) raw19_compact_checked_26 (by simp [raw19CompactGroup26]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2158) raw19_compact_checked_26 (by simp [raw19CompactGroup26]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2167) raw19_compact_checked_26 (by simp [raw19CompactGroup26]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2176) raw19_compact_checked_27 (by simp [raw19CompactGroup27]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2185) raw19_compact_checked_27 (by simp [raw19CompactGroup27]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2194) raw19_compact_checked_27 (by simp [raw19CompactGroup27]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2222) raw19_compact_checked_27 (by simp [raw19CompactGroup27]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2237) raw19_compact_checked_28 (by simp [raw19CompactGroup28]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2246) raw19_compact_checked_28 (by simp [raw19CompactGroup28]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2253) raw19_compact_checked_28 (by simp [raw19CompactGroup28]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2262) raw19_compact_checked_28 (by simp [raw19CompactGroup28]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2269) raw19_compact_checked_29 (by simp [raw19CompactGroup29]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2293) raw19_compact_checked_29 (by simp [raw19CompactGroup29]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2305) raw19_compact_checked_29 (by simp [raw19CompactGroup29]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2314) raw19_compact_checked_29 (by simp [raw19CompactGroup29]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2323) raw19_compact_checked_30 (by simp [raw19CompactGroup30]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2335) raw19_compact_checked_30 (by simp [raw19CompactGroup30]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2344) raw19_compact_checked_30 (by simp [raw19CompactGroup30]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2353) raw19_compact_checked_30 (by simp [raw19CompactGroup30]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2365) raw19_compact_checked_31 (by simp [raw19CompactGroup31]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2379) raw19_compact_checked_31 (by simp [raw19CompactGroup31]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2393) raw19_compact_checked_31 (by simp [raw19CompactGroup31]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2407) raw19_compact_checked_31 (by simp [raw19CompactGroup31]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2421) raw19_compact_checked_32 (by simp [raw19CompactGroup32]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2442) raw19_compact_checked_32 (by simp [raw19CompactGroup32]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2451) raw19_compact_checked_32 (by simp [raw19CompactGroup32]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2458) raw19_compact_checked_32 (by simp [raw19CompactGroup32]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2465) raw19_compact_checked_33 (by simp [raw19CompactGroup33]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2474) raw19_compact_checked_33 (by simp [raw19CompactGroup33]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2481) raw19_compact_checked_33 (by simp [raw19CompactGroup33]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2490) raw19_compact_checked_33 (by simp [raw19CompactGroup33]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2497) raw19_compact_checked_34 (by simp [raw19CompactGroup34]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2504) raw19_compact_checked_34 (by simp [raw19CompactGroup34]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2513) raw19_compact_checked_34 (by simp [raw19CompactGroup34]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2520) raw19_compact_checked_34 (by simp [raw19CompactGroup34]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2532) raw19_compact_checked_35 (by simp [raw19CompactGroup35]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2546) raw19_compact_checked_35 (by simp [raw19CompactGroup35]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2560) raw19_compact_checked_35 (by simp [raw19CompactGroup35]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2572) raw19_compact_checked_35 (by simp [raw19CompactGroup35]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2584) raw19_compact_checked_36 (by simp [raw19CompactGroup36]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2596) raw19_compact_checked_36 (by simp [raw19CompactGroup36]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2603) raw19_compact_checked_36 (by simp [raw19CompactGroup36]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2651) raw19_compact_checked_36 (by simp [raw19CompactGroup36]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2699) raw19_compact_checked_37 (by simp [raw19CompactGroup37]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2723) raw19_compact_checked_37 (by simp [raw19CompactGroup37]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2747) raw19_compact_checked_37 (by simp [raw19CompactGroup37]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2772) raw19_compact_checked_37 (by simp [raw19CompactGroup37]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2792) raw19_compact_checked_38 (by simp [raw19CompactGroup38]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2812) raw19_compact_checked_38 (by simp [raw19CompactGroup38]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2819) raw19_compact_checked_38 (by simp [raw19CompactGroup38]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2826) raw19_compact_checked_38 (by simp [raw19CompactGroup38]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2833) raw19_compact_checked_39 (by simp [raw19CompactGroup39]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2847) raw19_compact_checked_39 (by simp [raw19CompactGroup39]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2858) raw19_compact_checked_39 (by simp [raw19CompactGroup39]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2878) raw19_compact_checked_39 (by simp [raw19CompactGroup39]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2898) raw19_compact_checked_40 (by simp [raw19CompactGroup40]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2910) raw19_compact_checked_40 (by simp [raw19CompactGroup40]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob2922) raw19_compact_checked_40 (by simp [raw19CompactGroup40]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3003) raw19_compact_checked_40 (by simp [raw19CompactGroup40]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3074) raw19_compact_checked_41 (by simp [raw19CompactGroup41]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3117) raw19_compact_checked_41 (by simp [raw19CompactGroup41]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3138) raw19_compact_checked_41 (by simp [raw19CompactGroup41]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3163) raw19_compact_checked_41 (by simp [raw19CompactGroup41]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3184) raw19_compact_checked_42 (by simp [raw19CompactGroup42]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3215) raw19_compact_checked_42 (by simp [raw19CompactGroup42]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3246) raw19_compact_checked_42 (by simp [raw19CompactGroup42]))
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob3353) raw19_compact_checked_42 (by simp [raw19CompactGroup42]))

theorem raw19_chunk_evidence_0 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport0 raw19ChunkPlan0 raw19ChunkNode0 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace0 raw19ChunkPlan1
    raw19ChunkNode0 raw19_chunk_children_0
  intro child hc
  change child∈[raw19ChunkNode1,raw19ChunkNode3397,raw19CompactJob5355.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw19_chunk_evidence_1
  · exact raw19_chunk_evidence_3397
  · exact (pooledRefinementJob_evidence (job:=raw19CompactJob5355) raw19_compact_checked_69 (by simp [raw19CompactGroup69]))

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
