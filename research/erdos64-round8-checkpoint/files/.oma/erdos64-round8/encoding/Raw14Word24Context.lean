import Raw14FastInputs
import Raw14CompactLengthInputs
import PackedWordHybrid

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw14ChunkTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw14ChunkPrune : PartialState (Fin 51) → Bool :=
  lengthDegreePrune raw14FastNeighbors raw14CompactLengthOracle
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
