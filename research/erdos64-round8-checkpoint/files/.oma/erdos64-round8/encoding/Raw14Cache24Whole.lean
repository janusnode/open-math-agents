import RankInputs14
import ArcPruneLiteral
import PackedCachedHybrid

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
abbrev raw14EdgeValues : List (ℕ×ℕ) := rawPatch14.target.edges
theorem raw14_edge_values : rawPatch14.target.edges=raw14EdgeValues := rfl

def raw14ChunkTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw14ChunkPrune : PartialState (Fin 51) → Bool :=
  literalArcPrune raw14CompactLengthOracle
def raw14ChunkRoot : Fin 12 → Option (Fin 51) := patchRootAssignment rawPatch14 rawPatch14_positive

def raw14ChunkSupport0 : Finset (Fin 51) := {3,4,36}
def raw14ChunkSupport1 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,36}
def raw14ChunkSupport2 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,36}
def raw14ChunkSupport3 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,36}
def raw14ChunkSupport4 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,36,37,38,39,40,41,42,43}
def raw14ChunkSupport5 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43}
def raw14ChunkSupport6 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50}

def raw14ChunkFace0 : Fin 12 → Fin 51 := ![0,1,2,3,4,5,6,7,8,9,10,11]
theorem raw14_chunk_face0_eq :
    patchFaceFunction rawPatch14 rawPatch14_positive [0,1,2,3,4,5,6,7,8,9,10,11]=raw14ChunkFace0 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch14 rawPatch14_positive [0,1,2,3,4,5,6,7,8,9,10,11] i).val=(raw14ChunkFace0 i).val) i
def raw14ChunkRefFace0 : RefinementFace 51 :=
  ⟨{0,1,2,3,4,5,6,7,8,9,10,11},raw14ChunkSupport1,raw14ChunkFace0⟩

def raw14ChunkFace1 : Fin 12 → Fin 51 := ![0,1,2,12,13,14,15,16,17,18,19,20]
theorem raw14_chunk_face1_eq :
    patchFaceFunction rawPatch14 rawPatch14_positive [0,1,2,12,13,14,15,16,17,18,19,20]=raw14ChunkFace1 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch14 rawPatch14_positive [0,1,2,12,13,14,15,16,17,18,19,20] i).val=(raw14ChunkFace1 i).val) i
def raw14ChunkRefFace1 : RefinementFace 51 :=
  ⟨{0,1,2,12,13,14,15,16,17,18,19,20},raw14ChunkSupport2,raw14ChunkFace1⟩

def raw14ChunkFace2 : Fin 12 → Fin 51 := ![0,1,21,22,23,24,25,26,27,28,29,11]
theorem raw14_chunk_face2_eq :
    patchFaceFunction rawPatch14 rawPatch14_positive [0,1,21,22,23,24,25,26,27,28,29,11]=raw14ChunkFace2 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch14 rawPatch14_positive [0,1,21,22,23,24,25,26,27,28,29,11] i).val=(raw14ChunkFace2 i).val) i
def raw14ChunkRefFace2 : RefinementFace 51 :=
  ⟨{0,1,11,21,22,23,24,25,26,27,28,29},raw14ChunkSupport3,raw14ChunkFace2⟩

def raw14ChunkFace3 : Fin 12 → Fin 51 := ![0,11,10,43,42,41,40,39,38,37,19,20]
theorem raw14_chunk_face3_eq :
    patchFaceFunction rawPatch14 rawPatch14_positive [0,11,10,43,42,41,40,39,38,37,19,20]=raw14ChunkFace3 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch14 rawPatch14_positive [0,11,10,43,42,41,40,39,38,37,19,20] i).val=(raw14ChunkFace3 i).val) i
def raw14ChunkRefFace3 : RefinementFace 51 :=
  ⟨{0,10,11,19,20,37,38,39,40,41,42,43},raw14ChunkSupport4,raw14ChunkFace3⟩

def raw14ChunkFace4 : Fin 12 → Fin 51 := ![1,2,3,36,35,34,33,32,31,30,22,21]
theorem raw14_chunk_face4_eq :
    patchFaceFunction rawPatch14 rawPatch14_positive [1,2,3,36,35,34,33,32,31,30,22,21]=raw14ChunkFace4 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch14 rawPatch14_positive [1,2,3,36,35,34,33,32,31,30,22,21] i).val=(raw14ChunkFace4 i).val) i
def raw14ChunkRefFace4 : RefinementFace 51 :=
  ⟨{1,2,3,21,22,30,31,32,33,34,35,36},raw14ChunkSupport5,raw14ChunkFace4⟩

def raw14ChunkFace5 : Fin 12 → Fin 51 := ![2,3,4,50,49,48,47,46,45,44,13,12]
theorem raw14_chunk_face5_eq :
    patchFaceFunction rawPatch14 rawPatch14_positive [2,3,4,50,49,48,47,46,45,44,13,12]=raw14ChunkFace5 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch14 rawPatch14_positive [2,3,4,50,49,48,47,46,45,44,13,12] i).val=(raw14ChunkFace5 i).val) i
def raw14ChunkRefFace5 : RefinementFace 51 :=
  ⟨{2,3,4,12,13,44,45,46,47,48,49,50},raw14ChunkSupport6,raw14ChunkFace5⟩

def raw14ChunkPlan6 : List (RefinementFace 51) := []
def raw14ChunkPlan5 : List (RefinementFace 51) := raw14ChunkRefFace5::raw14ChunkPlan6
def raw14ChunkPlan4 : List (RefinementFace 51) := raw14ChunkRefFace4::raw14ChunkPlan5
def raw14ChunkPlan3 : List (RefinementFace 51) := raw14ChunkRefFace3::raw14ChunkPlan4
def raw14ChunkPlan2 : List (RefinementFace 51) := raw14ChunkRefFace2::raw14ChunkPlan3
def raw14ChunkPlan1 : List (RefinementFace 51) := raw14ChunkRefFace1::raw14ChunkPlan2
def raw14ChunkPlan0 : List (RefinementFace 51) := raw14ChunkRefFace0::raw14ChunkPlan1

theorem raw14_chunk_root_support :
    raw14ChunkSupport0=assignmentSupport raw14ChunkRoot := by decide +kernel
theorem raw14_chunk_plan_valid : SupportPlanValid raw14ChunkSupport0 raw14ChunkPlan0 := by
  decide +kernel
theorem raw14_chunk_plan_faces :
    raw14ChunkPlan0.map RefinementFace.face=patchFaceFunctions rawPatch14 rawPatch14_positive := by
  change [raw14ChunkFace0,raw14ChunkFace1,raw14ChunkFace2,raw14ChunkFace3,raw14ChunkFace4,raw14ChunkFace5] = [patchFaceFunction rawPatch14 rawPatch14_positive [0,1,2,3,4,5,6,7,8,9,10,11],patchFaceFunction rawPatch14 rawPatch14_positive [0,1,2,12,13,14,15,16,17,18,19,20],patchFaceFunction rawPatch14 rawPatch14_positive [0,1,21,22,23,24,25,26,27,28,29,11],patchFaceFunction rawPatch14 rawPatch14_positive [0,11,10,43,42,41,40,39,38,37,19,20],patchFaceFunction rawPatch14 rawPatch14_positive [1,2,3,36,35,34,33,32,31,30,22,21],patchFaceFunction rawPatch14 rawPatch14_positive [2,3,4,50,49,48,47,46,45,44,13,12]]
  simp only [raw14_chunk_face0_eq,raw14_chunk_face1_eq,raw14_chunk_face2_eq,raw14_chunk_face3_eq,raw14_chunk_face4_eq,raw14_chunk_face5_eq]
  rfl

def raw14PooledWords : List (List ℕ) := [[0x3ffb214310d,0xfeaa68f7210308100b2ab358,0xfeaa68de390308100b2ab358,0xfeaa68df690308100b2ab358,0x3f2caaeaa689d96bd1440c204040c,0x3f2caaeaa689e6f3d1440c204040c,0x3f2dd71b69963bf3d1440c204040c,0x3f2caaeaa689fbf3d1440c204040c,0x3f5139669e8a7bf3d1440c204040c,0x3f2caaeaa689d96bdc840c204040c,0x3f2caaeaa689e6f3dc840c204040c,0x3f5139669e8a6af3dc840c204040c,0x3f2dd71b69963bf3dc840c204040c,0x3f2caaeaa689fbf3dc840c204040c,0x3f5139669e8a7bf3dc840c204040c,0xfeaa7cf7210308100b2ab358],[0x3f2dd71b699639e378e40c204040c,0x3f2dd71b699639e37da40c204040c,0x3f2dd71b6b78e28607de59504040c,0x3f2dd71be378e28607de59504040c,0xfdb6bcf7210308100b75c358,0x3f5139669e86196bd1440c204040c,0x3f5139669e8e996bd1440c204040c,0x3f2dd71b6996289fd1440c204040c,0x3f5139669e8619f3d1440c204040c,0x3f5139669e8ebbf3d1440c204040c,0x3f2dd71b69963b9e8c840c204040c,0x3f2dd71b69963ba68c840c204040c,0x3f5139669e8bafc31c840c204040c,0x3f5139669e86196bdc840c204040c,0x3f5139669e8e996bdc840c204040c,0x3f2dd71b6996289fdc840c204040c],[0x3f2dd71b699628a7dc840c204040c,0x3f5139669e8619f3dc840c204040c,0x3f5139669e8ebbf3dc840c204040c,0x3f2caaeaa689e6e378e40c204040c,0x3f5139669e8a79e378e40c204040c,0x3f2caaeaa689e6e37da40c204040c,0x3f5139669e8a79e37da40c204040c,0x3f2caaeaa689e6badb0d30204040c,0x3f5139669e8a6abadb0d30204040c,0x3f2ca2481c617d69961759504040c,0x3f2ca2481c617df1961759504040c,0x3f5139669e88e28607de59504040c,0x3f5139669f78e28607de59504040c,0x3f513491e378e28607de59504040c,0x3f5139669e8c841461c824a2c040c,0xfe69fcf721030810144e5358],[0xfeaefcf7210308100b2ab358,0xfeaa78de390308100b2ab358,0x3f5139669e87e08628e40c204040c,0x3f5139669e8a6ae378e40c204040c,0x3f2caaeaa689f9e378e40c204040c,0x3f5139669e8eb9e378e40c204040c,0x3f5139669e8a6ae37da40c204040c,0x3f2caaeaa689f9e37da40c204040c,0x3f5139669e8eb9e37da40c204040c,0x3f2caaeaa778e28607de59504040c,0x3f2dd739e378e28607de59504040c,0x3f5139669fdc841461c824a2c040c,0x3f513491f3dc841461c824a2c040c,0x3f5565d865a6dce78df690308140c,0x3f30d38f4114939669fd1440c240c,0x3f30d38f4114939669e8da40c240c],[0x3f936df86dc74b28920718510340c,0x3fcb1c2fbadb0d38f411f3d14440c,0x3f51349140f38db2dbafc31cbdf1b71d2ca2481c61440c204080c,0x3f2dd71b69961759e7e08628e4db7a6aaca2481c61440c204080c,0x3f2caaeaa689e695349140f38d3020c417df1b69961759504080c,0xfdb6bcf4510308100b75c358,0xfdb6b8de390308100b75c358,0xfeaa78df690308100b2ab358,0x3f5139669f96196bd1440c204040c,0x3f2caaeaa796196bd1440c204040c,0x3f5139669f9e996bd1440c204040c,0x3f2caaeaa79e996bd1440c204040c,0x3f5139669f9e9b6bd1440c204040c,0x3f2dd71b699ea69fd1440c204040c,0x3f2dd71b699ea89fd1440c204040c,0x3f2dd71b699411f3d1440c204040c],[0x3f5139669f9619f3d1440c204040c,0x3f2caaeaa79619f3d1440c204040c,0x3f5139669f9699f3d1440c204040c,0x3f5139669d969bf3d1440c204040c,0x3f5139669f969bf3d1440c204040c,0x3f2dd71b6999e6f3d1440c204040c,0x3f2dd71b6999e8f3d1440c204040c,0x3f5139669d96bbf3d1440c204040c,0x3f2dd71b699ebbf3d1440c204040c,0x3f5139669f9ebbf3d1440c204040c,0x3f2caaeaa79ebbf3d1440c204040c,0x3f2dd71b699ea69e8c840c204040c,0x3f2dd71b699ebb9e8c840c204040c,0x3f2dd71b699ebba68c840c204040c,0x3f2dd71b699bafc31c840c204040c,0x3f5139669f9bafc31c840c204040c],[0x3f2caaeaa79bafc31c840c204040c,0x3f5139669f96196bdc840c204040c,0x3f2caaeaa796196bdc840c204040c,0x3f5139669f9e996bdc840c204040c,0x3f2caaeaa79e996bdc840c204040c,0x3f5139669f9e9b6bdc840c204040c,0x3f2dd71b699ea69fdc840c204040c,0x3f2dd71b699ea89fdc840c204040c,0x3f2dd71b6999e8a7dc840c204040c,0x3f2dd71b699ea8a7dc840c204040c,0x3f2dd71b699411f3dc840c204040c,0x3f5139669f9619f3dc840c204040c,0x3f2caaeaa79619f3dc840c204040c,0x3f5139669f9699f3dc840c204040c,0x3f5139669d969bf3dc840c204040c,0x3f5139669f969bf3dc840c204040c],[0x3f2dd71b6999e6f3dc840c204040c,0x3f2dd71b6999e8f3dc840c204040c,0x3f5139669d96bbf3dc840c204040c,0x3f2dd71b699ebbf3dc840c204040c,0x3f5139669f9ebbf3dc840c204040c,0x3f2caaeaa79ebbf3dc840c204040c,0x3f2dd71b699ea69e88e40c204040c,0x3f2dd71b699ea69f78e40c204040c,0x3f2dd71b699411e378e40c204040c,0x3f2dd71b699eb9e378e40c204040c,0x3f2dd71b699ea69e8da40c204040c,0x3f2dd71b699ea69f7da40c204040c,0x3f2dd71b699411e37da40c204040c,0x3f2dd71b699eb9e37da40c204040c,0x3f5134b9e378e28607de59504040c,0x3f513979e378e28607de59504040c],[0x3f513966ebbf3d1461c824a2c040c,0x3f5565d865a6dcefcf4510308140c,0x3f5565d865a6dcefcf7210308140c,0x3f9238a181f7965d867cf7210340c,0x3fcbdf3b69b71d2ca2481c614440c,0x3f79f8218a3936df8e5a6585d640c,0x3f2dd71b6bbf3d1461c824aaeaa689e695349140f38d30204080c,0xfc20402dd71b6b8de3903358,0xfd6541083105f7c699617358,0xfdb6b8df690308100b75c358,0xfe69fcf451030810144e5358,0xfe6efcf721030810144e5358,0xfe69f8de39030810144e5358,0xfeb289207185f7c9e8a6a358,0xfeb289207185f7cee8a6a358,0x3f5139669fb7e08628e40c204040c],[0x3f2caaeaa7b7e08628e40c204040c,0x3f5139669fbe9b6b78e40c204040c,0x3f5139669fb699e378e40c204040c,0x3f5139669d969be378e40c204040c,0x3f5139669fb69be378e40c204040c,0x3f5139669d96b9e378e40c204040c,0x3f5139669fbeb9e378e40c204040c,0x3f2caaeaa7beb9e378e40c204040c,0x3f5139669fbe9b6b7da40c204040c,0x3f5139669fb699e37da40c204040c,0x3f5139669d969be37da40c204040c,0x3f5139669fb69be37da40c204040c,0x3f5139669d96b9e37da40c204040c,0x3f5139669fbeb9e37da40c204040c,0x3f2caaeaa7beb9e37da40c204040c,0x3f2ca279e378e28607de59504040c],[0x3f2caaf9e378e28607de59504040c,0x3f2ca2481c617df3b7de59504040c,0x3f5134bbf3dc841461c824a2c040c,0x3f51397bf3dc841461c824a2c040c,0x3f51349143bf3d1461c824a2c040c,0x3f51349140f38db2db9b71d2c040c,0x3f5565d865a6faefcf4510308140c,0x3f5565d865a6faefcf7210308140c,0x3f5565d865a6fae78de390308140c,0x3f5565d865a6fae78df690308140c,0x3f30d38f41149397bf3d1440c240c,0x3f30d38f4114939669f7da40c240c,0x3f923df8e7aaab28920718510340c,0x3f936df8e7aaab28920718510340c,0x3f2dd71b69961759e7e08628e4db7e39aca2481c61440c204080c,0x3f5134bbf3d1461c824a2dd71b69961759e7e08628e40c204080c],[0x3f51349140f38d3020c41461c8279e37da48e28607de59504080c,0x3f51349140f38d3020c4cb1c2fbb9e37da48e28607de59504080c,0x3f51349140f38d3020c417df3beb9e37da48e28607de59504080c,0x3f51349140f38d3020c4cbdf3beb9e37da48e28607de59504080c,0x3f2caaeaa689e695349140f38db2dbb9e378e28607de59504080c,0x3f5139669e8a6aaca2481c617df3beb9e378e28607de59504080c,0x3f51349140f38db2dbafc31cbdf3beb9e378e28607de59504080c,0x3f2caaeaa689e695349140f38db2dbafc31cbdf3b7de59504080c,0x3f513491e37da40c4cbdf3b40f38d30205559761969b71d2c080c,0xfc20402dd71b6bcf45103358,0xfc20402dd71b6bcf72103358,0xfd4001083105f7cee6953358,0xfd6541083105f7ced9617358,0xfdbefcf7210308100b75c358,0xfcb001083105f7cedb71d358,0xfe6efcf451030810144e5358],[0xfe69f8df69030810144e5358,0xfeb289207185f7cefaa6a358,0xfeaaca2481c617df3bea7a293d8]]
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw14_pool_checked : checkCachedPool raw14PooledWords=true := by decide +kernel
def raw14Word24Stage : HybridStage 51 := ⟨raw14EdgeValues,raw14ChunkTargets,raw14PooledWords,raw14_pool_checked,raw14ChunkPrune,8⟩
def raw14Word24Context0 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport0,raw14ChunkRefFace0,raw14ChunkPlan1,packedAssignment 0xfffffffffffffe40c4⟩
def raw14Word24Context1 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport1,raw14ChunkRefFace1,raw14ChunkPlan2,packedAssignment 0xfffffffffffffe40c4⟩
def raw14Word24Context2 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport2,raw14ChunkRefFace2,raw14ChunkPlan3,packedAssignment 0xfffffffffffffe40c4⟩
def raw14Word24Context3 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport3,raw14ChunkRefFace3,raw14ChunkPlan4,packedAssignment 0xfffffffffffffe40c4⟩
def raw14Word24Context1050 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport1,raw14ChunkRefFace1,raw14ChunkPlan2,packedAssignment 0x17fffffffffffe40c4⟩
def raw14Word24Context1051 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport2,raw14ChunkRefFace2,raw14ChunkPlan3,packedAssignment 0x17fffffffffffe40c4⟩
def raw14Word24Context1052 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport3,raw14ChunkRefFace3,raw14ChunkPlan4,packedAssignment 0x17fffffffffffe40c4⟩
def raw14Word24Jobs0 : List ℕ := [0x9fb00a34]
def raw14Word24Jobs1 : List ℕ := [0x2d00a20011e1,0x78007c002d00b80021e4,0x6a006a003c003c002223,0x7e003c001232]
def raw14Word24Jobs2 : List ℕ := [0x91009800121200a5a7002993,0x120082001194]
def raw14Word24Jobs3 : List ℕ := [0x5c005c005d005d005b005b00660066000100010069006900670067006800680071007100700070005e73005e7300b996]
def raw14Word24Jobs4 : List ℕ := [0x1a001a001b001b00200020001f001f000c000c005197]
def raw14Word24Jobs5 : List ℕ := [0x92009900720072008400840031d5,0x6e006e004200420021d6]
def raw14Word24Jobs6 : List ℕ := [0x1a001a001b001b00200020001f001f000c000c000c000c0061d8]
def raw14Word24Jobs7 : List ℕ := [0x8700bd0011db,0x46008900010001004600890031de,0x1300820011e1]
def raw14Word24Jobs8 : List ℕ := [0x94009b001300400021e4,0x93009a001300400021e5]
def raw14Word24Jobs9 : List ℕ := [0x1000110021002100210021006c006c006b006b00100011006217]
def raw14Word24Jobs10 : List ℕ := [0x1d001d001d001d006200620061006100100011005218]
def raw14Word24Jobs11 : List ℕ := [0x20003001400140014001400321d,0x6f006f00420085002223]
def raw14Word24Jobs12 : List ℕ := [0x95009c006d006d00830083003226,0xba001400122c,0x3a003d001232,0x3a003d001233]
def raw14Word24Jobs13 : List ℕ := [0x9000900090009001e001e0077007b0002000300090009001e001e006400640076007a006300630079007d00b265]
def raw14Word24Jobs14 : List ℕ := [0x65006500a800a9002274]
def raw14Word24Jobs15 : List ℕ := [0xb700b4b600b1b3002000,0x5f74005f74001945,0x272b00273f001946]
def raw14Word24Jobs16 : List ℕ := [0x6075006075001948,0x282b00283f001949,0x1c22001c22001987,0xd000d001188]
def raw14Word24Jobs17 : List ℕ := [0x283900284300198a,0x39004300118b,0x20200030300198d,0x2000300118e]
def raw14Word24Jobs18 : List ℕ := [0x202000303001990,0x300030001191,0x272c0027ab001993,0x2c00a3001194]
def raw14Word24Jobs19 : List ℕ := [0x1c22001c22001996,0xe000e001197,0xe000e0011c9,0x3300360011ca,0x3300360011cc]
def raw14Word24Jobs20 : List ℕ := [0x3100470011cf,0x3100470011d0,0x3000300011d2,0xd000d0011d5,0xa000a0011d6,0xe000e0011d8]
def raw14Word24Jobs21 : List ℕ := [0xb000b0011d9,0x8b008b0011db,0x8c00c00011de,0xf000f0011df,0x2300250011e1,0xd000d0011e4]
def raw14Word24Jobs22 : List ℕ := [0x2300250011e5,0xb000b00120b,0xa000ae00120c,0xf000f001211,0x10001001212,0x240026001217]
def raw14Word24Jobs23 : List ℕ := [0x240026001218,0xb000b00121a,0x2f002f00121d,0xf000f001220,0xa000a001223,0x340037001226]
def raw14Word24Jobs24 : List ℕ := [0x340037001227,0x2f002f00122c,0x1000100122d,0xa000a001232,0x7f003b001233,0xac00ad001259]
def raw14Word24Jobs25 : List ℕ := [0x2e002e00125a,0x1000100125f,0x3200350038001a65,0x3200350038001a68,0x1000100126e]
def raw14Word24Jobs26 : List ℕ := [0x3b003b001274,0x2e002e001275,0x900097009e001aa7,0x8f0096009d001ab6]
def raw14Word24Jobs27 : List ℕ := [0x2daf09e1,0x787c2da411e4,0x4f4f41411223,0x7e410a32]
def raw14Word24Jobs28 : List ℕ := [0x12a60993,0x12810994,0x4d4d4e4e5656555558582996,0x171706061197,0x5757868611d5]
def raw14Word24Jobs29 : List ℕ := [0x5353444411d6,0x17170606060619d8,0x87be09db,0x46bc09de,0x138109e1,0x134009e4,0x2a2a09e5]
def raw14Word24Jobs30 : List ℕ := [0x181818185151505010112a17,0x151515154949484810112a18]
def raw14Word24Jobs31 : List ℕ := [0x203454545881a1d,0x545444851223,0x52522a2a1226,0xb9880a2c,0x3a3d0a32,0x29290a33]
def raw14Word24Jobs32 : List ℕ := [0x40404041616777b0203040416164b4b767a4a4a797d5a65]
def raw14Word24Jobs33 : List ℕ := [0x4c4c29291274]
def raw14Word24Jobs34 : List ℕ := [0xa1b5b20c00,0x59590945,0x2b800946,0x5a5a0948,0x2b3f0949,0x19190987,0x7070988,0x3943098a,0x2c2098d,0x203098e,0x2c10990]
def raw14Word24Jobs35 : List ℕ := [0x2c800993,0x2caa0994,0x19190996,0x8080997,0x80809c9,0x333609ca,0x318e09cf,0x314709d0,0x70709d5,0x50509d6,0x80809d8,0xbfbb09db]
def raw14Word24Jobs36 : List ℕ := [0x8c8e09de,0x232509e1,0x70709e4,0x232509e5,0x24260a17,0x24260a18,0x8a8d0a1d,0x5050a23,0x34370a26,0x8a8d0a2c,0x5050a32,0x7f3e0a33]
def raw14Word24Jobs37 : List ℕ := [0x3235380e65,0x3e3e0a74]
def raw14ChunkNode1052 : AssignmentTree 51 := raw14Word24Context1052.node (((raw14Word24Jobs34.map raw14Word24Context1052.tree)++(raw14Word24Jobs35.map raw14Word24Context1052.tree))++((raw14Word24Jobs36.map raw14Word24Context1052.tree)++(raw14Word24Jobs37.map raw14Word24Context1052.tree)))
def raw14ChunkNode1051 : AssignmentTree 51 := raw14Word24Context1051.node (([raw14ChunkNode1052]++((raw14Word24Jobs28.map raw14Word24Context1051.tree)++(raw14Word24Jobs29.map raw14Word24Context1051.tree)))++(((raw14Word24Jobs30.map raw14Word24Context1051.tree)++(raw14Word24Jobs31.map raw14Word24Context1051.tree))++((raw14Word24Jobs32.map raw14Word24Context1051.tree)++(raw14Word24Jobs33.map raw14Word24Context1051.tree))))
def raw14ChunkNode1050 : AssignmentTree 51 := raw14Word24Context1050.node ([raw14ChunkNode1051]++(raw14Word24Jobs27.map raw14Word24Context1050.tree))
def raw14ChunkNode3 : AssignmentTree 51 := raw14Word24Context3.node ((((raw14Word24Jobs15.map raw14Word24Context3.tree)++((raw14Word24Jobs16.map raw14Word24Context3.tree)++(raw14Word24Jobs17.map raw14Word24Context3.tree)))++((raw14Word24Jobs18.map raw14Word24Context3.tree)++((raw14Word24Jobs19.map raw14Word24Context3.tree)++(raw14Word24Jobs20.map raw14Word24Context3.tree))))++(((raw14Word24Jobs21.map raw14Word24Context3.tree)++((raw14Word24Jobs22.map raw14Word24Context3.tree)++(raw14Word24Jobs23.map raw14Word24Context3.tree)))++((raw14Word24Jobs24.map raw14Word24Context3.tree)++((raw14Word24Jobs25.map raw14Word24Context3.tree)++(raw14Word24Jobs26.map raw14Word24Context3.tree)))))
def raw14ChunkNode2 : AssignmentTree 51 := raw14Word24Context2.node ((([raw14ChunkNode3]++((raw14Word24Jobs2.map raw14Word24Context2.tree)++(raw14Word24Jobs3.map raw14Word24Context2.tree)))++(((raw14Word24Jobs4.map raw14Word24Context2.tree)++(raw14Word24Jobs5.map raw14Word24Context2.tree))++((raw14Word24Jobs6.map raw14Word24Context2.tree)++(raw14Word24Jobs7.map raw14Word24Context2.tree))))++(((raw14Word24Jobs8.map raw14Word24Context2.tree)++((raw14Word24Jobs9.map raw14Word24Context2.tree)++(raw14Word24Jobs10.map raw14Word24Context2.tree)))++(((raw14Word24Jobs11.map raw14Word24Context2.tree)++(raw14Word24Jobs12.map raw14Word24Context2.tree))++((raw14Word24Jobs13.map raw14Word24Context2.tree)++(raw14Word24Jobs14.map raw14Word24Context2.tree)))))
def raw14ChunkNode1 : AssignmentTree 51 := raw14Word24Context1.node ([raw14ChunkNode2]++(raw14Word24Jobs1.map raw14Word24Context1.tree))
def raw14ChunkNode0 : AssignmentTree 51 := raw14Word24Context0.node ([raw14ChunkNode1]++([raw14ChunkNode1050]++(raw14Word24Jobs0.map raw14Word24Context0.tree)))
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw14_chunk_root_eq : raw14ChunkNode0.assignment=raw14ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw14_chunk_children_0 : raw14Word24Context0.c raw14ChunkNode0.children=true := by decide +kernel
theorem raw14_chunk_children_1 : raw14Word24Context1.c raw14ChunkNode1.children=true := by decide +kernel
theorem raw14_chunk_children_2 : raw14Word24Context2.c raw14ChunkNode2.children=true := by decide +kernel
theorem raw14_chunk_children_3 : raw14Word24Context3.c raw14ChunkNode3.children=true := by decide +kernel
theorem raw14_chunk_children_1050 : raw14Word24Context1050.c raw14ChunkNode1050.children=true := by decide +kernel
theorem raw14_chunk_children_1051 : raw14Word24Context1051.c raw14ChunkNode1051.children=true := by decide +kernel
theorem raw14_chunk_children_1052 : raw14Word24Context1052.c raw14ChunkNode1052.children=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw14_word_checked_0 : raw14Word24Context0.check raw14Word24Jobs0=true := by decide +kernel
theorem raw14_word_checked_1 : raw14Word24Context1.check raw14Word24Jobs1=true := by decide +kernel
theorem raw14_word_checked_2 : raw14Word24Context2.check raw14Word24Jobs2=true := by decide +kernel
theorem raw14_word_checked_3 : raw14Word24Context2.check raw14Word24Jobs3=true := by decide +kernel
theorem raw14_word_checked_4 : raw14Word24Context2.check raw14Word24Jobs4=true := by decide +kernel
theorem raw14_word_checked_5 : raw14Word24Context2.check raw14Word24Jobs5=true := by decide +kernel
theorem raw14_word_checked_6 : raw14Word24Context2.check raw14Word24Jobs6=true := by decide +kernel
theorem raw14_word_checked_7 : raw14Word24Context2.check raw14Word24Jobs7=true := by decide +kernel
theorem raw14_word_checked_8 : raw14Word24Context2.check raw14Word24Jobs8=true := by decide +kernel
theorem raw14_word_checked_9 : raw14Word24Context2.check raw14Word24Jobs9=true := by decide +kernel
theorem raw14_word_checked_10 : raw14Word24Context2.check raw14Word24Jobs10=true := by decide +kernel
theorem raw14_word_checked_11 : raw14Word24Context2.check raw14Word24Jobs11=true := by decide +kernel
theorem raw14_word_checked_12 : raw14Word24Context2.check raw14Word24Jobs12=true := by decide +kernel
theorem raw14_word_checked_13 : raw14Word24Context2.check raw14Word24Jobs13=true := by decide +kernel
theorem raw14_word_checked_14 : raw14Word24Context2.check raw14Word24Jobs14=true := by decide +kernel
theorem raw14_word_checked_15 : raw14Word24Context3.check raw14Word24Jobs15=true := by decide +kernel
theorem raw14_word_checked_16 : raw14Word24Context3.check raw14Word24Jobs16=true := by decide +kernel
theorem raw14_word_checked_17 : raw14Word24Context3.check raw14Word24Jobs17=true := by decide +kernel
theorem raw14_word_checked_18 : raw14Word24Context3.check raw14Word24Jobs18=true := by decide +kernel
theorem raw14_word_checked_19 : raw14Word24Context3.check raw14Word24Jobs19=true := by decide +kernel
theorem raw14_word_checked_20 : raw14Word24Context3.check raw14Word24Jobs20=true := by decide +kernel
theorem raw14_word_checked_21 : raw14Word24Context3.check raw14Word24Jobs21=true := by decide +kernel
theorem raw14_word_checked_22 : raw14Word24Context3.check raw14Word24Jobs22=true := by decide +kernel
theorem raw14_word_checked_23 : raw14Word24Context3.check raw14Word24Jobs23=true := by decide +kernel
theorem raw14_word_checked_24 : raw14Word24Context3.check raw14Word24Jobs24=true := by decide +kernel
theorem raw14_word_checked_25 : raw14Word24Context3.check raw14Word24Jobs25=true := by decide +kernel
theorem raw14_word_checked_26 : raw14Word24Context3.check raw14Word24Jobs26=true := by decide +kernel
theorem raw14_word_checked_27 : raw14Word24Context1050.check raw14Word24Jobs27=true := by decide +kernel
theorem raw14_word_checked_28 : raw14Word24Context1051.check raw14Word24Jobs28=true := by decide +kernel
theorem raw14_word_checked_29 : raw14Word24Context1051.check raw14Word24Jobs29=true := by decide +kernel
theorem raw14_word_checked_30 : raw14Word24Context1051.check raw14Word24Jobs30=true := by decide +kernel
theorem raw14_word_checked_31 : raw14Word24Context1051.check raw14Word24Jobs31=true := by decide +kernel
theorem raw14_word_checked_32 : raw14Word24Context1051.check raw14Word24Jobs32=true := by decide +kernel
theorem raw14_word_checked_33 : raw14Word24Context1051.check raw14Word24Jobs33=true := by decide +kernel
theorem raw14_word_checked_34 : raw14Word24Context1052.check raw14Word24Jobs34=true := by decide +kernel
theorem raw14_word_checked_35 : raw14Word24Context1052.check raw14Word24Jobs35=true := by decide +kernel
theorem raw14_word_checked_36 : raw14Word24Context1052.check raw14Word24Jobs36=true := by decide +kernel
theorem raw14_word_checked_37 : raw14Word24Context1052.check raw14Word24Jobs37=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw14_chunk_evidence_1052 : raw14Word24Context1052.E raw14ChunkNode1052 :=
  PatternContext.step (ctx:=raw14Word24Context1052) raw14_chunk_children_1052 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_word_checked_34) (PatternContext.evidence raw14_word_checked_35)) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_36) (PatternContext.evidence raw14_word_checked_37)))
theorem raw14_chunk_evidence_1051 : raw14Word24Context1051.E raw14ChunkNode1051 :=
  PatternContext.step (ctx:=raw14Word24Context1051) raw14_chunk_children_1051 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1052) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_28) (PatternContext.evidence raw14_word_checked_29))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_word_checked_30) (PatternContext.evidence raw14_word_checked_31)) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_32) (PatternContext.evidence raw14_word_checked_33))))
theorem raw14_chunk_evidence_1050 : raw14Word24Context1050.E raw14ChunkNode1050 :=
  PatternContext.step (ctx:=raw14Word24Context1050) raw14_chunk_children_1050 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1051) (PatternContext.evidence raw14_word_checked_27))
theorem raw14_chunk_evidence_3 : raw14Word24Context3.E raw14ChunkNode3 :=
  PatternContext.step (ctx:=raw14Word24Context3) raw14_chunk_children_3 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_word_checked_15) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_16) (PatternContext.evidence raw14_word_checked_17))) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_18) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_19) (PatternContext.evidence raw14_word_checked_20)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_word_checked_21) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_22) (PatternContext.evidence raw14_word_checked_23))) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_24) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_25) (PatternContext.evidence raw14_word_checked_26)))))
theorem raw14_chunk_evidence_2 : raw14Word24Context2.E raw14ChunkNode2 :=
  PatternContext.step (ctx:=raw14Word24Context2) raw14_chunk_children_2 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_3) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_2) (PatternContext.evidence raw14_word_checked_3))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_word_checked_4) (PatternContext.evidence raw14_word_checked_5)) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_6) (PatternContext.evidence raw14_word_checked_7)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_word_checked_8) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_9) (PatternContext.evidence raw14_word_checked_10))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_word_checked_11) (PatternContext.evidence raw14_word_checked_12)) (refinementEvidence_append (PatternContext.evidence raw14_word_checked_13) (PatternContext.evidence raw14_word_checked_14)))))
theorem raw14_chunk_evidence_1 : raw14Word24Context1.E raw14ChunkNode1 :=
  PatternContext.step (ctx:=raw14Word24Context1) raw14_chunk_children_1 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_2) (PatternContext.evidence raw14_word_checked_1))
theorem raw14_chunk_evidence_0 : raw14Word24Context0.E raw14ChunkNode0 :=
  PatternContext.step (ctx:=raw14Word24Context0) raw14_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1050) (PatternContext.evidence raw14_word_checked_0)))
theorem raw14_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch14.target.vertexCount rawPatch14.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw14ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune raw14ChunkSupport0 raw14ChunkPlan0 raw14ChunkNode0 := raw14_chunk_evidence_0
  rw [←raw14_edge_values] at hcert
  exact rawPatch_transition_of_literalArcEvidence avoid cover rawPatch14 rawPatch14_positive
    raw14FastOracle raw14CompactLengthOracle
    raw14_fast_oracle_valid raw14_compact_length_summary
    raw14ChunkTargets raw14ChunkSupport0 raw14ChunkPlan0 raw14ChunkNode0
    raw14_chunk_root_support raw14_chunk_root_eq raw14_chunk_plan_valid raw14_chunk_plan_faces hcert f

#print axioms raw14_chunked_transition
end FullTurnCertificate
