import Raw20ChunkAssembly0

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw20_chunk_evidence_1061 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode1061 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode1061 raw20_chunk_children_1061
  intro child hc
  change child∈[raw20CompactJob1062.tree,raw20CompactJob1065.tree,raw20CompactJob1067.tree,raw20CompactJob1069.tree,raw20CompactJob1071.tree,raw20CompactJob1073.tree,raw20CompactJob1075.tree,raw20CompactJob1077.tree,raw20CompactJob1079.tree,raw20CompactJob1081.tree,raw20CompactJob1083.tree,raw20CompactJob1085.tree,raw20CompactJob1087.tree,raw20CompactJob1090.tree,raw20CompactJob1093.tree,raw20CompactJob1096.tree,raw20CompactJob1099.tree,raw20CompactJob1102.tree,raw20CompactJob1105.tree,raw20CompactJob1108.tree,raw20CompactJob1111.tree,raw20CompactJob1114.tree,raw20CompactJob1117.tree,raw20CompactJob1120.tree,raw20CompactJob1123.tree,raw20CompactJob1126.tree,raw20CompactJob1129.tree,raw20CompactJob1132.tree,raw20CompactJob1135.tree,raw20CompactJob1138.tree,raw20CompactJob1141.tree,raw20CompactJob1144.tree,raw20CompactJob1147.tree,raw20CompactJob1150.tree,raw20CompactJob1153.tree,raw20CompactJob1156.tree,raw20CompactJob1159.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1062) raw20_compact_checked_52 (by simp [raw20CompactGroup52]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1065) raw20_compact_checked_52 (by simp [raw20CompactGroup52]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1067) raw20_compact_checked_53 (by simp [raw20CompactGroup53]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1069) raw20_compact_checked_53 (by simp [raw20CompactGroup53]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1071) raw20_compact_checked_53 (by simp [raw20CompactGroup53]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1073) raw20_compact_checked_53 (by simp [raw20CompactGroup53]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1075) raw20_compact_checked_54 (by simp [raw20CompactGroup54]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1077) raw20_compact_checked_54 (by simp [raw20CompactGroup54]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1079) raw20_compact_checked_54 (by simp [raw20CompactGroup54]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1081) raw20_compact_checked_54 (by simp [raw20CompactGroup54]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1083) raw20_compact_checked_55 (by simp [raw20CompactGroup55]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1085) raw20_compact_checked_55 (by simp [raw20CompactGroup55]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1087) raw20_compact_checked_55 (by simp [raw20CompactGroup55]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1090) raw20_compact_checked_55 (by simp [raw20CompactGroup55]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1093) raw20_compact_checked_56 (by simp [raw20CompactGroup56]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1096) raw20_compact_checked_56 (by simp [raw20CompactGroup56]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1099) raw20_compact_checked_56 (by simp [raw20CompactGroup56]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1102) raw20_compact_checked_56 (by simp [raw20CompactGroup56]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1105) raw20_compact_checked_57 (by simp [raw20CompactGroup57]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1108) raw20_compact_checked_57 (by simp [raw20CompactGroup57]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1111) raw20_compact_checked_57 (by simp [raw20CompactGroup57]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1114) raw20_compact_checked_57 (by simp [raw20CompactGroup57]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1117) raw20_compact_checked_58 (by simp [raw20CompactGroup58]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1120) raw20_compact_checked_58 (by simp [raw20CompactGroup58]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1123) raw20_compact_checked_58 (by simp [raw20CompactGroup58]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1126) raw20_compact_checked_58 (by simp [raw20CompactGroup58]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1129) raw20_compact_checked_59 (by simp [raw20CompactGroup59]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1132) raw20_compact_checked_59 (by simp [raw20CompactGroup59]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1135) raw20_compact_checked_59 (by simp [raw20CompactGroup59]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1138) raw20_compact_checked_59 (by simp [raw20CompactGroup59]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1141) raw20_compact_checked_60 (by simp [raw20CompactGroup60]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1144) raw20_compact_checked_60 (by simp [raw20CompactGroup60]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1147) raw20_compact_checked_60 (by simp [raw20CompactGroup60]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1150) raw20_compact_checked_60 (by simp [raw20CompactGroup60]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1153) raw20_compact_checked_61 (by simp [raw20CompactGroup61]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1156) raw20_compact_checked_61 (by simp [raw20CompactGroup61]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1159) raw20_compact_checked_61 (by simp [raw20CompactGroup61]))

theorem raw20_chunk_evidence_1060 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode1060 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode1060 raw20_chunk_children_1060
  intro child hc
  change child∈[raw20ChunkNode1061] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw20_chunk_evidence_1061

theorem raw20_chunk_evidence_950 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode950 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode950 raw20_chunk_children_950
  intro child hc
  change child∈[raw20CompactJob951.tree,raw20CompactJob954.tree,raw20CompactJob956.tree,raw20CompactJob958.tree,raw20CompactJob960.tree,raw20CompactJob962.tree,raw20CompactJob964.tree,raw20CompactJob966.tree,raw20CompactJob968.tree,raw20CompactJob970.tree,raw20CompactJob972.tree,raw20CompactJob974.tree,raw20CompactJob976.tree,raw20CompactJob979.tree,raw20CompactJob982.tree,raw20CompactJob985.tree,raw20CompactJob988.tree,raw20CompactJob991.tree,raw20CompactJob994.tree,raw20CompactJob997.tree,raw20CompactJob1000.tree,raw20CompactJob1003.tree,raw20CompactJob1006.tree,raw20CompactJob1009.tree,raw20CompactJob1012.tree,raw20CompactJob1015.tree,raw20CompactJob1018.tree,raw20CompactJob1021.tree,raw20CompactJob1024.tree,raw20CompactJob1027.tree,raw20CompactJob1030.tree,raw20CompactJob1033.tree,raw20CompactJob1036.tree,raw20CompactJob1039.tree,raw20CompactJob1042.tree,raw20CompactJob1045.tree,raw20CompactJob1048.tree,raw20CompactJob1051.tree,raw20CompactJob1054.tree,raw20CompactJob1057.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob951) raw20_compact_checked_42 (by simp [raw20CompactGroup42]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob954) raw20_compact_checked_42 (by simp [raw20CompactGroup42]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob956) raw20_compact_checked_43 (by simp [raw20CompactGroup43]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob958) raw20_compact_checked_43 (by simp [raw20CompactGroup43]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob960) raw20_compact_checked_43 (by simp [raw20CompactGroup43]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob962) raw20_compact_checked_43 (by simp [raw20CompactGroup43]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob964) raw20_compact_checked_44 (by simp [raw20CompactGroup44]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob966) raw20_compact_checked_44 (by simp [raw20CompactGroup44]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob968) raw20_compact_checked_44 (by simp [raw20CompactGroup44]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob970) raw20_compact_checked_44 (by simp [raw20CompactGroup44]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob972) raw20_compact_checked_45 (by simp [raw20CompactGroup45]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob974) raw20_compact_checked_45 (by simp [raw20CompactGroup45]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob976) raw20_compact_checked_45 (by simp [raw20CompactGroup45]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob979) raw20_compact_checked_45 (by simp [raw20CompactGroup45]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob982) raw20_compact_checked_46 (by simp [raw20CompactGroup46]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob985) raw20_compact_checked_46 (by simp [raw20CompactGroup46]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob988) raw20_compact_checked_46 (by simp [raw20CompactGroup46]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob991) raw20_compact_checked_46 (by simp [raw20CompactGroup46]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob994) raw20_compact_checked_47 (by simp [raw20CompactGroup47]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob997) raw20_compact_checked_47 (by simp [raw20CompactGroup47]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1000) raw20_compact_checked_47 (by simp [raw20CompactGroup47]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1003) raw20_compact_checked_47 (by simp [raw20CompactGroup47]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1006) raw20_compact_checked_48 (by simp [raw20CompactGroup48]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1009) raw20_compact_checked_48 (by simp [raw20CompactGroup48]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1012) raw20_compact_checked_48 (by simp [raw20CompactGroup48]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1015) raw20_compact_checked_48 (by simp [raw20CompactGroup48]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1018) raw20_compact_checked_49 (by simp [raw20CompactGroup49]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1021) raw20_compact_checked_49 (by simp [raw20CompactGroup49]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1024) raw20_compact_checked_49 (by simp [raw20CompactGroup49]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1027) raw20_compact_checked_49 (by simp [raw20CompactGroup49]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1030) raw20_compact_checked_50 (by simp [raw20CompactGroup50]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1033) raw20_compact_checked_50 (by simp [raw20CompactGroup50]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1036) raw20_compact_checked_50 (by simp [raw20CompactGroup50]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1039) raw20_compact_checked_50 (by simp [raw20CompactGroup50]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1042) raw20_compact_checked_51 (by simp [raw20CompactGroup51]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1045) raw20_compact_checked_51 (by simp [raw20CompactGroup51]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1048) raw20_compact_checked_51 (by simp [raw20CompactGroup51]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1051) raw20_compact_checked_51 (by simp [raw20CompactGroup51]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1054) raw20_compact_checked_52 (by simp [raw20CompactGroup52]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1057) raw20_compact_checked_52 (by simp [raw20CompactGroup52]))

theorem raw20_chunk_evidence_949 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode949 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode949 raw20_chunk_children_949
  intro child hc
  change child∈[raw20ChunkNode950] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw20_chunk_evidence_950

theorem raw20_chunk_evidence_833 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode833 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode833 raw20_chunk_children_833
  intro child hc
  change child∈[raw20CompactJob834.tree,raw20CompactJob837.tree,raw20CompactJob839.tree,raw20CompactJob841.tree,raw20CompactJob843.tree,raw20CompactJob845.tree,raw20CompactJob847.tree,raw20CompactJob849.tree,raw20CompactJob851.tree,raw20CompactJob853.tree,raw20CompactJob855.tree,raw20CompactJob857.tree,raw20CompactJob859.tree,raw20CompactJob862.tree,raw20CompactJob865.tree,raw20CompactJob868.tree,raw20CompactJob871.tree,raw20CompactJob874.tree,raw20CompactJob877.tree,raw20CompactJob880.tree,raw20CompactJob883.tree,raw20CompactJob886.tree,raw20CompactJob889.tree,raw20CompactJob892.tree,raw20CompactJob895.tree,raw20CompactJob898.tree,raw20CompactJob901.tree,raw20CompactJob904.tree,raw20CompactJob907.tree,raw20CompactJob910.tree,raw20CompactJob913.tree,raw20CompactJob916.tree,raw20CompactJob919.tree,raw20CompactJob922.tree,raw20CompactJob925.tree,raw20CompactJob928.tree,raw20CompactJob931.tree,raw20CompactJob934.tree,raw20CompactJob937.tree,raw20CompactJob940.tree,raw20CompactJob943.tree,raw20CompactJob946.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob834) raw20_compact_checked_32 (by simp [raw20CompactGroup32]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob837) raw20_compact_checked_32 (by simp [raw20CompactGroup32]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob839) raw20_compact_checked_32 (by simp [raw20CompactGroup32]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob841) raw20_compact_checked_32 (by simp [raw20CompactGroup32]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob843) raw20_compact_checked_33 (by simp [raw20CompactGroup33]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob845) raw20_compact_checked_33 (by simp [raw20CompactGroup33]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob847) raw20_compact_checked_33 (by simp [raw20CompactGroup33]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob849) raw20_compact_checked_33 (by simp [raw20CompactGroup33]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob851) raw20_compact_checked_34 (by simp [raw20CompactGroup34]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob853) raw20_compact_checked_34 (by simp [raw20CompactGroup34]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob855) raw20_compact_checked_34 (by simp [raw20CompactGroup34]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob857) raw20_compact_checked_34 (by simp [raw20CompactGroup34]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob859) raw20_compact_checked_35 (by simp [raw20CompactGroup35]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob862) raw20_compact_checked_35 (by simp [raw20CompactGroup35]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob865) raw20_compact_checked_35 (by simp [raw20CompactGroup35]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob868) raw20_compact_checked_35 (by simp [raw20CompactGroup35]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob871) raw20_compact_checked_36 (by simp [raw20CompactGroup36]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob874) raw20_compact_checked_36 (by simp [raw20CompactGroup36]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob877) raw20_compact_checked_36 (by simp [raw20CompactGroup36]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob880) raw20_compact_checked_36 (by simp [raw20CompactGroup36]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob883) raw20_compact_checked_37 (by simp [raw20CompactGroup37]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob886) raw20_compact_checked_37 (by simp [raw20CompactGroup37]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob889) raw20_compact_checked_37 (by simp [raw20CompactGroup37]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob892) raw20_compact_checked_37 (by simp [raw20CompactGroup37]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob895) raw20_compact_checked_38 (by simp [raw20CompactGroup38]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob898) raw20_compact_checked_38 (by simp [raw20CompactGroup38]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob901) raw20_compact_checked_38 (by simp [raw20CompactGroup38]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob904) raw20_compact_checked_38 (by simp [raw20CompactGroup38]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob907) raw20_compact_checked_39 (by simp [raw20CompactGroup39]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob910) raw20_compact_checked_39 (by simp [raw20CompactGroup39]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob913) raw20_compact_checked_39 (by simp [raw20CompactGroup39]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob916) raw20_compact_checked_39 (by simp [raw20CompactGroup39]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob919) raw20_compact_checked_40 (by simp [raw20CompactGroup40]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob922) raw20_compact_checked_40 (by simp [raw20CompactGroup40]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob925) raw20_compact_checked_40 (by simp [raw20CompactGroup40]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob928) raw20_compact_checked_40 (by simp [raw20CompactGroup40]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob931) raw20_compact_checked_41 (by simp [raw20CompactGroup41]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob934) raw20_compact_checked_41 (by simp [raw20CompactGroup41]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob937) raw20_compact_checked_41 (by simp [raw20CompactGroup41]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob940) raw20_compact_checked_41 (by simp [raw20CompactGroup41]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob943) raw20_compact_checked_42 (by simp [raw20CompactGroup42]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob946) raw20_compact_checked_42 (by simp [raw20CompactGroup42]))

theorem raw20_chunk_evidence_832 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode832 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode832 raw20_chunk_children_832
  intro child hc
  change child∈[raw20ChunkNode833] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw20_chunk_evidence_833

theorem raw20_chunk_evidence_343 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode343 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode343 raw20_chunk_children_343
  intro child hc
  change child∈[raw20CompactJob344.tree,raw20CompactJob347.tree,raw20CompactJob349.tree,raw20CompactJob351.tree,raw20CompactJob353.tree,raw20CompactJob355.tree,raw20CompactJob358.tree,raw20CompactJob361.tree,raw20CompactJob364.tree,raw20CompactJob367.tree,raw20CompactJob370.tree,raw20CompactJob373.tree,raw20CompactJob376.tree,raw20CompactJob379.tree,raw20CompactJob382.tree,raw20CompactJob385.tree,raw20CompactJob388.tree,raw20CompactJob391.tree,raw20CompactJob394.tree,raw20CompactJob397.tree,raw20CompactJob400.tree,raw20CompactJob403.tree,raw20CompactJob406.tree,raw20CompactJob409.tree,raw20CompactJob412.tree,raw20CompactJob415.tree,raw20CompactJob418.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob344) raw20_compact_checked_23 (by simp [raw20CompactGroup23]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob347) raw20_compact_checked_23 (by simp [raw20CompactGroup23]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob349) raw20_compact_checked_23 (by simp [raw20CompactGroup23]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob351) raw20_compact_checked_24 (by simp [raw20CompactGroup24]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob353) raw20_compact_checked_24 (by simp [raw20CompactGroup24]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob355) raw20_compact_checked_24 (by simp [raw20CompactGroup24]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob358) raw20_compact_checked_24 (by simp [raw20CompactGroup24]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob361) raw20_compact_checked_25 (by simp [raw20CompactGroup25]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob364) raw20_compact_checked_25 (by simp [raw20CompactGroup25]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob367) raw20_compact_checked_25 (by simp [raw20CompactGroup25]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob370) raw20_compact_checked_25 (by simp [raw20CompactGroup25]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob373) raw20_compact_checked_26 (by simp [raw20CompactGroup26]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob376) raw20_compact_checked_26 (by simp [raw20CompactGroup26]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob379) raw20_compact_checked_26 (by simp [raw20CompactGroup26]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob382) raw20_compact_checked_26 (by simp [raw20CompactGroup26]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob385) raw20_compact_checked_27 (by simp [raw20CompactGroup27]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob388) raw20_compact_checked_27 (by simp [raw20CompactGroup27]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob391) raw20_compact_checked_27 (by simp [raw20CompactGroup27]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob394) raw20_compact_checked_27 (by simp [raw20CompactGroup27]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob397) raw20_compact_checked_28 (by simp [raw20CompactGroup28]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob400) raw20_compact_checked_28 (by simp [raw20CompactGroup28]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob403) raw20_compact_checked_28 (by simp [raw20CompactGroup28]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob406) raw20_compact_checked_28 (by simp [raw20CompactGroup28]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob409) raw20_compact_checked_29 (by simp [raw20CompactGroup29]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob412) raw20_compact_checked_29 (by simp [raw20CompactGroup29]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob415) raw20_compact_checked_29 (by simp [raw20CompactGroup29]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob418) raw20_compact_checked_29 (by simp [raw20CompactGroup29]))

theorem raw20_chunk_evidence_342 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode342 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode342 raw20_chunk_children_342
  intro child hc
  change child∈[raw20ChunkNode343] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw20_chunk_evidence_343

theorem raw20_chunk_evidence_25 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode25 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode25 raw20_chunk_children_25
  intro child hc
  change child∈[raw20CompactJob26.tree,raw20CompactJob30.tree,raw20CompactJob32.tree,raw20CompactJob34.tree,raw20CompactJob36.tree,raw20CompactJob38.tree,raw20CompactJob40.tree,raw20CompactJob42.tree,raw20CompactJob44.tree,raw20CompactJob46.tree,raw20CompactJob48.tree,raw20CompactJob50.tree,raw20CompactJob52.tree,raw20CompactJob55.tree,raw20CompactJob58.tree,raw20CompactJob61.tree,raw20CompactJob64.tree,raw20CompactJob67.tree,raw20CompactJob70.tree,raw20CompactJob73.tree,raw20CompactJob76.tree,raw20CompactJob79.tree,raw20CompactJob82.tree,raw20CompactJob85.tree,raw20CompactJob88.tree,raw20CompactJob91.tree,raw20CompactJob94.tree,raw20CompactJob97.tree,raw20CompactJob100.tree,raw20CompactJob103.tree,raw20CompactJob106.tree,raw20CompactJob109.tree,raw20CompactJob112.tree,raw20CompactJob115.tree,raw20CompactJob118.tree,raw20CompactJob121.tree,raw20CompactJob124.tree,raw20CompactJob127.tree,raw20CompactJob130.tree,raw20CompactJob133.tree,raw20CompactJob136.tree,raw20CompactJob139.tree,raw20CompactJob142.tree,raw20CompactJob145.tree,raw20CompactJob148.tree,raw20CompactJob151.tree,raw20CompactJob154.tree,raw20CompactJob157.tree,raw20CompactJob160.tree,raw20CompactJob163.tree,raw20CompactJob166.tree,raw20CompactJob169.tree,raw20CompactJob172.tree,raw20CompactJob175.tree,raw20CompactJob178.tree,raw20CompactJob181.tree,raw20CompactJob184.tree,raw20CompactJob187.tree,raw20CompactJob190.tree,raw20CompactJob193.tree,raw20CompactJob196.tree,raw20CompactJob199.tree,raw20CompactJob202.tree,raw20CompactJob205.tree,raw20CompactJob208.tree,raw20CompactJob211.tree,raw20CompactJob214.tree,raw20CompactJob217.tree,raw20CompactJob220.tree,raw20CompactJob223.tree,raw20CompactJob226.tree,raw20CompactJob229.tree,raw20CompactJob232.tree,raw20CompactJob235.tree,raw20CompactJob238.tree,raw20CompactJob241.tree,raw20CompactJob244.tree,raw20CompactJob247.tree,raw20CompactJob250.tree,raw20CompactJob253.tree,raw20CompactJob256.tree,raw20CompactJob259.tree,raw20CompactJob263.tree,raw20CompactJob267.tree,raw20CompactJob271.tree,raw20CompactJob275.tree,raw20CompactJob279.tree,raw20CompactJob283.tree,raw20CompactJob287.tree,raw20CompactJob291.tree,raw20CompactJob295.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob26) raw20_compact_checked_0 (by simp [raw20CompactGroup0]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob30) raw20_compact_checked_0 (by simp [raw20CompactGroup0]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob32) raw20_compact_checked_0 (by simp [raw20CompactGroup0]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob34) raw20_compact_checked_1 (by simp [raw20CompactGroup1]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob36) raw20_compact_checked_1 (by simp [raw20CompactGroup1]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob38) raw20_compact_checked_1 (by simp [raw20CompactGroup1]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob40) raw20_compact_checked_1 (by simp [raw20CompactGroup1]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob42) raw20_compact_checked_2 (by simp [raw20CompactGroup2]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob44) raw20_compact_checked_2 (by simp [raw20CompactGroup2]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob46) raw20_compact_checked_2 (by simp [raw20CompactGroup2]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob48) raw20_compact_checked_2 (by simp [raw20CompactGroup2]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob50) raw20_compact_checked_3 (by simp [raw20CompactGroup3]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob52) raw20_compact_checked_3 (by simp [raw20CompactGroup3]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob55) raw20_compact_checked_3 (by simp [raw20CompactGroup3]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob58) raw20_compact_checked_3 (by simp [raw20CompactGroup3]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob61) raw20_compact_checked_4 (by simp [raw20CompactGroup4]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob64) raw20_compact_checked_4 (by simp [raw20CompactGroup4]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob67) raw20_compact_checked_4 (by simp [raw20CompactGroup4]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob70) raw20_compact_checked_4 (by simp [raw20CompactGroup4]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob73) raw20_compact_checked_5 (by simp [raw20CompactGroup5]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob76) raw20_compact_checked_5 (by simp [raw20CompactGroup5]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob79) raw20_compact_checked_5 (by simp [raw20CompactGroup5]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob82) raw20_compact_checked_5 (by simp [raw20CompactGroup5]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob85) raw20_compact_checked_6 (by simp [raw20CompactGroup6]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob88) raw20_compact_checked_6 (by simp [raw20CompactGroup6]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob91) raw20_compact_checked_6 (by simp [raw20CompactGroup6]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob94) raw20_compact_checked_6 (by simp [raw20CompactGroup6]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob97) raw20_compact_checked_7 (by simp [raw20CompactGroup7]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob100) raw20_compact_checked_7 (by simp [raw20CompactGroup7]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob103) raw20_compact_checked_7 (by simp [raw20CompactGroup7]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob106) raw20_compact_checked_7 (by simp [raw20CompactGroup7]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob109) raw20_compact_checked_8 (by simp [raw20CompactGroup8]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob112) raw20_compact_checked_8 (by simp [raw20CompactGroup8]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob115) raw20_compact_checked_8 (by simp [raw20CompactGroup8]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob118) raw20_compact_checked_8 (by simp [raw20CompactGroup8]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob121) raw20_compact_checked_9 (by simp [raw20CompactGroup9]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob124) raw20_compact_checked_9 (by simp [raw20CompactGroup9]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob127) raw20_compact_checked_9 (by simp [raw20CompactGroup9]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob130) raw20_compact_checked_9 (by simp [raw20CompactGroup9]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob133) raw20_compact_checked_10 (by simp [raw20CompactGroup10]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob136) raw20_compact_checked_10 (by simp [raw20CompactGroup10]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob139) raw20_compact_checked_10 (by simp [raw20CompactGroup10]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob142) raw20_compact_checked_10 (by simp [raw20CompactGroup10]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob145) raw20_compact_checked_11 (by simp [raw20CompactGroup11]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob148) raw20_compact_checked_11 (by simp [raw20CompactGroup11]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob151) raw20_compact_checked_11 (by simp [raw20CompactGroup11]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob154) raw20_compact_checked_11 (by simp [raw20CompactGroup11]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob157) raw20_compact_checked_12 (by simp [raw20CompactGroup12]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob160) raw20_compact_checked_12 (by simp [raw20CompactGroup12]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob163) raw20_compact_checked_12 (by simp [raw20CompactGroup12]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob166) raw20_compact_checked_12 (by simp [raw20CompactGroup12]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob169) raw20_compact_checked_13 (by simp [raw20CompactGroup13]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob172) raw20_compact_checked_13 (by simp [raw20CompactGroup13]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob175) raw20_compact_checked_13 (by simp [raw20CompactGroup13]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob178) raw20_compact_checked_13 (by simp [raw20CompactGroup13]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob181) raw20_compact_checked_14 (by simp [raw20CompactGroup14]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob184) raw20_compact_checked_14 (by simp [raw20CompactGroup14]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob187) raw20_compact_checked_14 (by simp [raw20CompactGroup14]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob190) raw20_compact_checked_14 (by simp [raw20CompactGroup14]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob193) raw20_compact_checked_15 (by simp [raw20CompactGroup15]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob196) raw20_compact_checked_15 (by simp [raw20CompactGroup15]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob199) raw20_compact_checked_15 (by simp [raw20CompactGroup15]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob202) raw20_compact_checked_15 (by simp [raw20CompactGroup15]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob205) raw20_compact_checked_16 (by simp [raw20CompactGroup16]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob208) raw20_compact_checked_16 (by simp [raw20CompactGroup16]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob211) raw20_compact_checked_16 (by simp [raw20CompactGroup16]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob214) raw20_compact_checked_16 (by simp [raw20CompactGroup16]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob217) raw20_compact_checked_17 (by simp [raw20CompactGroup17]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob220) raw20_compact_checked_17 (by simp [raw20CompactGroup17]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob223) raw20_compact_checked_17 (by simp [raw20CompactGroup17]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob226) raw20_compact_checked_17 (by simp [raw20CompactGroup17]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob229) raw20_compact_checked_18 (by simp [raw20CompactGroup18]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob232) raw20_compact_checked_18 (by simp [raw20CompactGroup18]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob235) raw20_compact_checked_18 (by simp [raw20CompactGroup18]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob238) raw20_compact_checked_18 (by simp [raw20CompactGroup18]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob241) raw20_compact_checked_19 (by simp [raw20CompactGroup19]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob244) raw20_compact_checked_19 (by simp [raw20CompactGroup19]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob247) raw20_compact_checked_19 (by simp [raw20CompactGroup19]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob250) raw20_compact_checked_19 (by simp [raw20CompactGroup19]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob253) raw20_compact_checked_20 (by simp [raw20CompactGroup20]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob256) raw20_compact_checked_20 (by simp [raw20CompactGroup20]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob259) raw20_compact_checked_20 (by simp [raw20CompactGroup20]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob263) raw20_compact_checked_20 (by simp [raw20CompactGroup20]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob267) raw20_compact_checked_21 (by simp [raw20CompactGroup21]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob271) raw20_compact_checked_21 (by simp [raw20CompactGroup21]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob275) raw20_compact_checked_21 (by simp [raw20CompactGroup21]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob279) raw20_compact_checked_21 (by simp [raw20CompactGroup21]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob283) raw20_compact_checked_22 (by simp [raw20CompactGroup22]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob287) raw20_compact_checked_22 (by simp [raw20CompactGroup22]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob291) raw20_compact_checked_22 (by simp [raw20CompactGroup22]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob295) raw20_compact_checked_22 (by simp [raw20CompactGroup22]))

theorem raw20_chunk_evidence_24 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode24 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode24 raw20_chunk_children_24
  intro child hc
  change child∈[raw20ChunkNode25] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact raw20_chunk_evidence_25

theorem raw20_chunk_evidence_23 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport3 raw20ChunkPlan3 raw20ChunkNode23 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace3 raw20ChunkPlan4
    raw20ChunkNode23 raw20_chunk_children_23
  intro child hc
  change child∈[raw20ChunkNode24,raw20CompactJob299.tree,raw20ChunkNode342,raw20CompactJob421.tree,raw20CompactJob464.tree,raw20CompactJob534.tree,raw20CompactJob586.tree,raw20CompactJob665.tree,raw20CompactJob705.tree,raw20CompactJob763.tree,raw20CompactJob805.tree,raw20ChunkNode832,raw20ChunkNode949,raw20ChunkNode1060,raw20ChunkNode1162,raw20ChunkNode1244,raw20CompactJob1329.tree,raw20ChunkNode1375,raw20ChunkNode1537] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw20_chunk_evidence_24
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob299) raw20_compact_checked_23 (by simp [raw20CompactGroup23]))
  · exact raw20_chunk_evidence_342
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob421) raw20_compact_checked_30 (by simp [raw20CompactGroup30]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob464) raw20_compact_checked_30 (by simp [raw20CompactGroup30]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob534) raw20_compact_checked_30 (by simp [raw20CompactGroup30]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob586) raw20_compact_checked_30 (by simp [raw20CompactGroup30]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob665) raw20_compact_checked_31 (by simp [raw20CompactGroup31]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob705) raw20_compact_checked_31 (by simp [raw20CompactGroup31]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob763) raw20_compact_checked_31 (by simp [raw20CompactGroup31]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob805) raw20_compact_checked_31 (by simp [raw20CompactGroup31]))
  · exact raw20_chunk_evidence_832
  · exact raw20_chunk_evidence_949
  · exact raw20_chunk_evidence_1060
  · exact raw20_chunk_evidence_1162
  · exact raw20_chunk_evidence_1244
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1329) raw20_compact_checked_77 (by simp [raw20CompactGroup77]))
  · exact raw20_chunk_evidence_1375
  · exact raw20_chunk_evidence_1537

theorem raw20_chunk_evidence_2 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace2 raw20ChunkPlan3
    raw20ChunkNode2 raw20_chunk_children_2
  intro child hc
  change child∈[raw20CompactJob3.tree,raw20ChunkNode23,raw20CompactJob1628.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob3) raw20_compact_checked_0 (by simp [raw20CompactGroup0]))
  · exact raw20_chunk_evidence_23
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1628) raw20_compact_checked_99 (by simp [raw20CompactGroup99]))

theorem raw20_chunk_evidence_1 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport1 raw20ChunkPlan1 raw20ChunkNode1 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace1 raw20ChunkPlan2
    raw20ChunkNode1 raw20_chunk_children_1
  intro child hc
  change child∈[raw20ChunkNode2,raw20CompactJob1630.tree,raw20CompactJob1653.tree,raw20CompactJob1676.tree,raw20CompactJob1711.tree,raw20CompactJob1738.tree,raw20CompactJob1747.tree,raw20CompactJob1756.tree,raw20CompactJob1789.tree,raw20CompactJob1798.tree,raw20CompactJob1807.tree,raw20CompactJob1816.tree,raw20CompactJob1834.tree,raw20CompactJob1846.tree,raw20CompactJob1876.tree,raw20CompactJob1900.tree,raw20CompactJob1918.tree,raw20CompactJob1936.tree,raw20CompactJob1947.tree,raw20CompactJob1958.tree,raw20CompactJob1970.tree,raw20CompactJob1979.tree,raw20CompactJob1988.tree,raw20CompactJob2000.tree,raw20CompactJob2009.tree,raw20CompactJob2018.tree,raw20CompactJob2036.tree,raw20CompactJob2048.tree,raw20CompactJob2057.tree,raw20CompactJob2066.tree,raw20CompactJob2075.tree,raw20CompactJob2084.tree,raw20CompactJob2108.tree,raw20CompactJob2126.tree,raw20CompactJob2135.tree,raw20CompactJob2144.tree,raw20CompactJob2156.tree,raw20CompactJob2165.tree,raw20CompactJob2177.tree,raw20CompactJob2189.tree,raw20CompactJob2200.tree,raw20CompactJob2211.tree,raw20CompactJob2223.tree,raw20CompactJob2232.tree,raw20CompactJob2241.tree,raw20CompactJob2250.tree,raw20CompactJob2259.tree,raw20CompactJob2268.tree,raw20CompactJob2277.tree,raw20CompactJob2286.tree,raw20CompactJob2295.tree,raw20CompactJob2304.tree,raw20CompactJob2313.tree,raw20CompactJob2335.tree,raw20CompactJob2346.tree,raw20CompactJob2357.tree,raw20CompactJob2369.tree,raw20CompactJob2381.tree,raw20CompactJob2397.tree,raw20CompactJob2413.tree,raw20CompactJob2424.tree,raw20CompactJob2435.tree,raw20CompactJob2444.tree,raw20CompactJob2453.tree,raw20CompactJob2462.tree,raw20CompactJob2478.tree,raw20CompactJob2494.tree,raw20CompactJob2510.tree,raw20CompactJob2528.tree,raw20CompactJob2546.tree,raw20CompactJob2585.tree,raw20CompactJob2624.tree,raw20CompactJob2647.tree,raw20CompactJob2670.tree,raw20CompactJob2687.tree,raw20CompactJob2706.tree,raw20CompactJob2723.tree,raw20CompactJob2752.tree,raw20CompactJob2810.tree,raw20CompactJob2862.tree,raw20CompactJob2892.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw20_chunk_evidence_2
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1630) raw20_compact_checked_100 (by simp [raw20CompactGroup100]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1653) raw20_compact_checked_100 (by simp [raw20CompactGroup100]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1676) raw20_compact_checked_100 (by simp [raw20CompactGroup100]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1711) raw20_compact_checked_100 (by simp [raw20CompactGroup100]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1738) raw20_compact_checked_101 (by simp [raw20CompactGroup101]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1747) raw20_compact_checked_101 (by simp [raw20CompactGroup101]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1756) raw20_compact_checked_101 (by simp [raw20CompactGroup101]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1789) raw20_compact_checked_101 (by simp [raw20CompactGroup101]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1798) raw20_compact_checked_102 (by simp [raw20CompactGroup102]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1807) raw20_compact_checked_102 (by simp [raw20CompactGroup102]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1816) raw20_compact_checked_102 (by simp [raw20CompactGroup102]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1834) raw20_compact_checked_102 (by simp [raw20CompactGroup102]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1846) raw20_compact_checked_103 (by simp [raw20CompactGroup103]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1876) raw20_compact_checked_103 (by simp [raw20CompactGroup103]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1900) raw20_compact_checked_103 (by simp [raw20CompactGroup103]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1918) raw20_compact_checked_103 (by simp [raw20CompactGroup103]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1936) raw20_compact_checked_104 (by simp [raw20CompactGroup104]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1947) raw20_compact_checked_104 (by simp [raw20CompactGroup104]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1958) raw20_compact_checked_104 (by simp [raw20CompactGroup104]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1970) raw20_compact_checked_104 (by simp [raw20CompactGroup104]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1979) raw20_compact_checked_105 (by simp [raw20CompactGroup105]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob1988) raw20_compact_checked_105 (by simp [raw20CompactGroup105]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2000) raw20_compact_checked_105 (by simp [raw20CompactGroup105]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2009) raw20_compact_checked_105 (by simp [raw20CompactGroup105]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2018) raw20_compact_checked_106 (by simp [raw20CompactGroup106]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2036) raw20_compact_checked_106 (by simp [raw20CompactGroup106]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2048) raw20_compact_checked_106 (by simp [raw20CompactGroup106]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2057) raw20_compact_checked_106 (by simp [raw20CompactGroup106]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2066) raw20_compact_checked_107 (by simp [raw20CompactGroup107]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2075) raw20_compact_checked_107 (by simp [raw20CompactGroup107]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2084) raw20_compact_checked_107 (by simp [raw20CompactGroup107]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2108) raw20_compact_checked_107 (by simp [raw20CompactGroup107]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2126) raw20_compact_checked_108 (by simp [raw20CompactGroup108]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2135) raw20_compact_checked_108 (by simp [raw20CompactGroup108]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2144) raw20_compact_checked_108 (by simp [raw20CompactGroup108]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2156) raw20_compact_checked_108 (by simp [raw20CompactGroup108]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2165) raw20_compact_checked_109 (by simp [raw20CompactGroup109]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2177) raw20_compact_checked_109 (by simp [raw20CompactGroup109]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2189) raw20_compact_checked_109 (by simp [raw20CompactGroup109]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2200) raw20_compact_checked_109 (by simp [raw20CompactGroup109]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2211) raw20_compact_checked_110 (by simp [raw20CompactGroup110]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2223) raw20_compact_checked_110 (by simp [raw20CompactGroup110]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2232) raw20_compact_checked_110 (by simp [raw20CompactGroup110]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2241) raw20_compact_checked_110 (by simp [raw20CompactGroup110]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2250) raw20_compact_checked_111 (by simp [raw20CompactGroup111]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2259) raw20_compact_checked_111 (by simp [raw20CompactGroup111]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2268) raw20_compact_checked_111 (by simp [raw20CompactGroup111]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2277) raw20_compact_checked_111 (by simp [raw20CompactGroup111]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2286) raw20_compact_checked_112 (by simp [raw20CompactGroup112]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2295) raw20_compact_checked_112 (by simp [raw20CompactGroup112]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2304) raw20_compact_checked_112 (by simp [raw20CompactGroup112]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2313) raw20_compact_checked_112 (by simp [raw20CompactGroup112]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2335) raw20_compact_checked_113 (by simp [raw20CompactGroup113]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2346) raw20_compact_checked_113 (by simp [raw20CompactGroup113]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2357) raw20_compact_checked_113 (by simp [raw20CompactGroup113]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2369) raw20_compact_checked_113 (by simp [raw20CompactGroup113]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2381) raw20_compact_checked_114 (by simp [raw20CompactGroup114]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2397) raw20_compact_checked_114 (by simp [raw20CompactGroup114]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2413) raw20_compact_checked_114 (by simp [raw20CompactGroup114]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2424) raw20_compact_checked_114 (by simp [raw20CompactGroup114]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2435) raw20_compact_checked_115 (by simp [raw20CompactGroup115]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2444) raw20_compact_checked_115 (by simp [raw20CompactGroup115]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2453) raw20_compact_checked_115 (by simp [raw20CompactGroup115]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2462) raw20_compact_checked_115 (by simp [raw20CompactGroup115]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2478) raw20_compact_checked_116 (by simp [raw20CompactGroup116]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2494) raw20_compact_checked_116 (by simp [raw20CompactGroup116]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2510) raw20_compact_checked_116 (by simp [raw20CompactGroup116]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2528) raw20_compact_checked_116 (by simp [raw20CompactGroup116]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2546) raw20_compact_checked_117 (by simp [raw20CompactGroup117]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2585) raw20_compact_checked_117 (by simp [raw20CompactGroup117]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2624) raw20_compact_checked_117 (by simp [raw20CompactGroup117]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2647) raw20_compact_checked_117 (by simp [raw20CompactGroup117]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2670) raw20_compact_checked_118 (by simp [raw20CompactGroup118]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2687) raw20_compact_checked_118 (by simp [raw20CompactGroup118]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2706) raw20_compact_checked_118 (by simp [raw20CompactGroup118]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2723) raw20_compact_checked_118 (by simp [raw20CompactGroup118]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2752) raw20_compact_checked_119 (by simp [raw20CompactGroup119]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2810) raw20_compact_checked_119 (by simp [raw20CompactGroup119]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2862) raw20_compact_checked_119 (by simp [raw20CompactGroup119]))
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob2892) raw20_compact_checked_119 (by simp [raw20CompactGroup119]))

theorem raw20_chunk_evidence_0 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport0 raw20ChunkPlan0 raw20ChunkNode0 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace0 raw20ChunkPlan1
    raw20ChunkNode0 raw20_chunk_children_0
  intro child hc
  change child∈[raw20ChunkNode1,raw20ChunkNode2966,raw20CompactJob4776.tree] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact raw20_chunk_evidence_1
  · exact raw20_chunk_evidence_2966
  · exact (pooledRefinementJob_evidence (job:=raw20CompactJob4776) raw20_compact_checked_198 (by simp [raw20CompactGroup198]))

theorem raw20_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch20.target.vertexCount rawPatch20.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw20ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert := raw20_chunk_evidence_0
  rw [←raw20_edge_values] at hcert
  exact rawPatch_transition_of_lengthEvidence avoid cover rawPatch20 rawPatch20_positive
    raw20FastNeighbors raw20FastOracle raw20CompactLengthOracle
    raw20_fast_neighbors_valid raw20_fast_oracle_valid raw20_compact_length_summary
    raw20ChunkTargets raw20ChunkSupport0 raw20ChunkPlan0 raw20ChunkNode0
    raw20_chunk_root_support raw20_chunk_root_eq raw20_chunk_plan_valid raw20_chunk_plan_faces hcert f

#print axioms raw20_chunked_transition
end FullTurnCertificate
