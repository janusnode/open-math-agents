import RankInputs14
import ArcPrune
import PackedSixHybrid

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
abbrev raw14EdgeValues : List (ℕ×ℕ) := rawPatch14.target.edges
theorem raw14_edge_values : rawPatch14.target.edges=raw14EdgeValues := rfl

def raw14ChunkTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw14ChunkPrune : PartialState (Fin 51) → Bool :=
  arcPrune raw14CompactLengthOracle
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

def raw14PooledWords : List (List ℕ) := [[0x3f3440c5cbe,0xfd836b28b001083132f68a6a,0xfd836b28b001083923de8a6a,0xfd836b28b001083936de8a6a,0x3f310001083105f5a667a29aab28b,0x3f310001083105f7c9a7a29aab28b,0x3f310001083105f7ced865a6dc74b,0x3f310001083105f7cee7a29aab28b,0x3f310001083105f7cee9a279a54d4,0x3f310001083132f5a667a29aab28b,0x3f310001083132f7c9a7a29aab28b,0x3f310001083132f7caa9a279a54d4,0x3f310001083132f7ced865a6dc74b,0x3f310001083132f7cee7a29aab28b,0x3f310001083132f7cee9a279a54d4,0xfd836b28b001083132f7ca6a],[0x3f310001083923df8e5865a6dc74b,0x3f310001083936df8e5865a6dc74b,0x3f31000155679f8218a3dda6dc74b,0x3f31000155679f8218a3df86dc74b,0xfd835c74b001083132f7c69b,0x3f310001083105f5a658a279a54d4,0x3f310001083105f5a67aa279a54d4,0x3f310001083105f67a1865a6dc74b,0x3f310001083105f7c658a279a54d4,0x3f310001083105f7cefaa279a54d4,0x3f310001083132a27ed865a6dc74b,0x3f310001083132a29ed865a6dc74b,0x3f310001083132c70beea279a54d4,0x3f310001083132f5a658a279a54d4,0x3f310001083132f5a67aa279a54d4,0x3f310001083132f67a1865a6dc74b],[0x3f310001083132f69a1865a6dc74b,0x3f310001083132f7c658a279a54d4,0x3f310001083132f7cefaa279a54d4,0x3f310001083923df89a7a29aab28b,0x3f310001083923df8e69a279a54d4,0x3f310001083936df89a7a29aab28b,0x3f310001083936df8e69a279a54d4,0x3f31000108c36cb6e9a7a29aab28b,0x3f31000108c36cb6eaa9a279a54d4,0x3f3100015565d865af4518720928b,0x3f3100015565d867cf4518720928b,0x3f31000155679f8218a3a279a54d4,0x3f31000155679f8218a3de79a54d4,0x3f31000155679f8218a3df84524d4,0x3f31000b289207185132a279a54d4,0xfd83654d4001083132f7c9e6],[0xfd836b28b001083132f7ceea,0xfd836b28b001083923df8a6a,0x3f3100010839238a181fa279a54d4,0x3f310001083923df8aa9a279a54d4,0x3f310001083923df8e67a29aab28b,0x3f310001083923df8e7aa279a54d4,0x3f310001083936df8aa9a279a54d4,0x3f310001083936df8e67a29aab28b,0x3f310001083936df8e7aa279a54d4,0x3f31000155679f8218a3de9aab28b,0x3f31000155679f8218a3df8e5c74b,0x3f31000b289207185132f679a54d4,0x3f31000b289207185132f7c4524d4,0x3f3100420e4db7e3971b699617595,0x3f310083105f679a54d24503ce34c,0x3f310083936a279a54d24503ce34c],[0x3f3100c41461c824a2dd71be37da4,0x3f310105f7c4503ce36cb6ebf0c72,0x3f32000108310518720928b75c6fcf72c70beeb6c34e3d04524d4,0x3f3200010831051872092abaa9df69238a181f7965d865a6dc74b,0x3f3200015565d865a6fcf4510308c34e3d04524e59a7a29aab28b,0xfd835c74b001083105f7c69b,0xfd835c74b001083923df869b,0xfd836b28b001083936df8a6a,0x3f310001083105f5a658e679a54d4,0x3f310001083105f5a658e69aab28b,0x3f310001083105f5a67ae679a54d4,0x3f310001083105f5a67ae69aab28b,0x3f310001083105f5a6fae679a54d4,0x3f310001083105f679ba65a6dc74b,0x3f310001083105f67a3a65a6dc74b,0x3f310001083105f7c45065a6dc74b],[0x3f310001083105f7c658e679a54d4,0x3f310001083105f7c658e69aab28b,0x3f310001083105f7c65ae679a54d4,0x3f310001083105f7c6da6679a54d4,0x3f310001083105f7c6dae679a54d4,0x3f310001083105f7c9a765a6dc74b,0x3f310001083105f7ca2765a6dc74b,0x3f310001083105f7ceda6679a54d4,0x3f310001083105f7cefa65a6dc74b,0x3f310001083105f7cefae679a54d4,0x3f310001083105f7cefae69aab28b,0x3f310001083132a279ba65a6dc74b,0x3f310001083132a27efa65a6dc74b,0x3f310001083132a29efa65a6dc74b,0x3f310001083132c70bee65a6dc74b,0x3f310001083132c70beee679a54d4],[0x3f310001083132c70beee69aab28b,0x3f310001083132f5a658e679a54d4,0x3f310001083132f5a658e69aab28b,0x3f310001083132f5a67ae679a54d4,0x3f310001083132f5a67ae69aab28b,0x3f310001083132f5a6fae679a54d4,0x3f310001083132f679ba65a6dc74b,0x3f310001083132f67a3a65a6dc74b,0x3f310001083132f69a2765a6dc74b,0x3f310001083132f69a3a65a6dc74b,0x3f310001083132f7c45065a6dc74b,0x3f310001083132f7c658e679a54d4,0x3f310001083132f7c658e69aab28b,0x3f310001083132f7c65ae679a54d4,0x3f310001083132f7c6da6679a54d4,0x3f310001083132f7c6dae679a54d4],[0x3f310001083132f7c9a765a6dc74b,0x3f310001083132f7ca2765a6dc74b,0x3f310001083132f7ceda6679a54d4,0x3f310001083132f7cefa65a6dc74b,0x3f310001083132f7cefae679a54d4,0x3f310001083132f7cefae69aab28b,0x3f310001083923a279ba65a6dc74b,0x3f310001083923de79ba65a6dc74b,0x3f310001083923df845065a6dc74b,0x3f310001083923df8e7a65a6dc74b,0x3f310001083936a279ba65a6dc74b,0x3f310001083936de79ba65a6dc74b,0x3f310001083936df845065a6dc74b,0x3f310001083936df8e7a65a6dc74b,0x3f31000155679f8218a3df8e524d4,0x3f31000155679f8218a3df8e654d4],[0x3f31000b289207185f7cefa9a54d4,0x3f3100420c417df3b71b699617595,0x3f3100420c4cbdf3b71b699617595,0x3f3100c4cbdf1961759e7e08628e4,0x3f31010518720928b75c6daefcf72,0x3f3105976196b9e37da48e28607de,0x3f32000108c34e3d04524e59a7a29aab289207185f7ceda6dc74b,0xfd8343923df869b71d2c0042,0xfd83576196bcf45103081556,0xfd835c74b001083936df869b,0xfd83654d4001083105f7c9e6,0xfd83654d4001083132f7cee6,0xfd83654d4001083923df89e6,0xfd836aa689fcf451872092ab,0xfd836aa68efcf451872092ab,0x3f3100010839238a181fee79a54d4],[0x3f3100010839238a181fee9aab28b,0x3f310001083923dda6faee79a54d4,0x3f310001083923df865aee79a54d4,0x3f310001083923df86da6679a54d4,0x3f310001083923df86daee79a54d4,0x3f310001083923df8e5a6679a54d4,0x3f310001083923df8e7aee79a54d4,0x3f310001083923df8e7aee9aab28b,0x3f310001083936dda6faee79a54d4,0x3f310001083936df865aee79a54d4,0x3f310001083936df86da6679a54d4,0x3f310001083936df86daee79a54d4,0x3f310001083936df8e5a6679a54d4,0x3f310001083936df8e7aee79a54d4,0x3f310001083936df8e7aee9aab28b,0x3f31000155679f8218a3df8e4928b],[0x3f31000155679f8218a3df8e6b28b,0x3f31000155679fefcf4518720928b,0x3f31000b289207185132f7ced24d4,0x3f31000b289207185132f7cee54d4,0x3f31000b289207185f7ced04524d4,0x3f31000b75c6eeb6c34e3d04524d4,0x3f3100420c417df3be9b699617595,0x3f3100420c4cbdf3be9b699617595,0x3f3100420e48f7e39e9b699617595,0x3f3100420e4db7e39e9b699617595,0x3f310083105f7cee54d24503ce34c,0x3f310083936de79a54d24503ce34c,0x3f3100c41461c824aaeaeb9e378e4,0x3f3100c41461c824aaeaeb9e37da4,0x3f3200010831051872092abe78df69238a181f7965d865a6dc74b,0x3f3200010839238a181f7965d865a6dc74b289207185f7ced24d4],[0x3f32000155679f8218a3936df8e4920718510308c34e3d04524d4,0x3f32000155679f8218a3936df8e6ebf0c7210308c34e3d04524d4,0x3f32000155679f8218a3936df8e7aefcf4510308c34e3d04524d4,0x3f32000155679f8218a3936df8e7aefcf7210308c34e3d04524d4,0x3f32000155679f8218a3df8e6eb6c34e3d04524e59a7a29aab28b,0x3f32000155679f8218a3df8e7aefcf451872092abaa9a279a54d4,0x3f32000155679f8218a3df8e7aefcf72c70beeb6c34e3d04524d4,0x3f32000155679fefcf72c70beeb6c34e3d04524e59a7a29aab28b,0x3f32000b75c6da6585d654108c34e3d0efcf72103936df84524d4,0xfd8343105f7c69b71d2c0042,0xfd8343132f7c69b71d2c0042,0xfd8353966efcf45103081014,0xfd8357619efcf45103081556,0xfd835c74b001083132f7cedb,0xfd835d71befcf4510308100b,0xfd83654d4001083105f7cee6],[0xfd83654d4001083936df89e6,0xfd836aa7aefcf451872092ab,0xfd83e9a27ebbf3d1461c824aaea]]
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14UniformArc24Stage : HybridStage 51 := ⟨raw14EdgeValues,raw14ChunkTargets,raw14PooledWords,raw14ChunkPrune,8⟩
def raw14UniformArc24Context0 : PatternContext 51 := ⟨raw14UniformArc24Stage,raw14ChunkSupport0,raw14ChunkRefFace0,raw14ChunkPlan1,packedAssignment 0xfffffffffffffe40c4⟩
def raw14UniformArc24Context1 : PatternContext 51 := ⟨raw14UniformArc24Stage,raw14ChunkSupport1,raw14ChunkRefFace1,raw14ChunkPlan2,packedAssignment 0xfffffffffffffe40c4⟩
def raw14UniformArc24Context2 : PatternContext 51 := ⟨raw14UniformArc24Stage,raw14ChunkSupport2,raw14ChunkRefFace2,raw14ChunkPlan3,packedAssignment 0xfffffffffffffe40c4⟩
def raw14UniformArc24Context3 : PatternContext 51 := ⟨raw14UniformArc24Stage,raw14ChunkSupport3,raw14ChunkRefFace3,raw14ChunkPlan4,packedAssignment 0xfffffffffffffe40c4⟩
def raw14UniformArc24Context479 : PatternContext 51 := ⟨raw14UniformArc24Stage,raw14ChunkSupport3,raw14ChunkRefFace3,raw14ChunkPlan4,packedAssignment 0xfffffffd96bffe40c4⟩
def raw14UniformArc24Context905 : PatternContext 51 := ⟨raw14UniformArc24Stage,raw14ChunkSupport3,raw14ChunkRefFace3,raw14ChunkPlan4,packedAssignment 0xfff699fffffffe40c4⟩
def raw14UniformArc24Context1050 : PatternContext 51 := ⟨raw14UniformArc24Stage,raw14ChunkSupport1,raw14ChunkRefFace1,raw14ChunkPlan2,packedAssignment 0x17fffffffffffe40c4⟩
def raw14UniformArc24Context1051 : PatternContext 51 := ⟨raw14UniformArc24Stage,raw14ChunkSupport2,raw14ChunkRefFace2,raw14ChunkPlan3,packedAssignment 0x17fffffffffffe40c4⟩
def raw14UniformArc24Context1052 : PatternContext 51 := ⟨raw14UniformArc24Stage,raw14ChunkSupport3,raw14ChunkRefFace3,raw14ChunkPlan4,packedAssignment 0x17fffffffffffe40c4⟩
def raw14UniformArc24Jobs0 : List ℕ := [0x9fb00a34]
def raw14UniformArc24Jobs1 : List ℕ := [0x2d00a20011e1,0x78007c002d00b80021e4,0x6a006a003c003c002223,0x7e003c001232]
def raw14UniformArc24Jobs2 : List ℕ := [0x91009800121200a5a7002993,0x120082001194]
def raw14UniformArc24Jobs3 : List ℕ := [0x1a001a001b001b00200020001f001f000c000c005197]
def raw14UniformArc24Jobs4 : List ℕ := [0x92009900720072008400840031d5,0x6e006e004200420021d6]
def raw14UniformArc24Jobs5 : List ℕ := [0x1a001a001b001b00200020001f001f000c000c000c000c0061d8]
def raw14UniformArc24Jobs6 : List ℕ := [0x8700bd0011db,0x46008900010001004600890031de,0x1300820011e1]
def raw14UniformArc24Jobs7 : List ℕ := [0x94009b001300400021e4,0x93009a001300400021e5]
def raw14UniformArc24Jobs8 : List ℕ := [0x1000110021002100210021006c006c006b006b00100011006217]
def raw14UniformArc24Jobs9 : List ℕ := [0x1d001d001d001d006200620061006100100011005218]
def raw14UniformArc24Jobs10 : List ℕ := [0x20003001400140014001400321d,0x6f006f00420085002223]
def raw14UniformArc24Jobs11 : List ℕ := [0x95009c006d006d00830083003226,0xba001400122c,0x3a003d001232,0x3a003d001233]
def raw14UniformArc24Jobs12 : List ℕ := [0x65006500a800a9002274]
def raw14UniformArc24Jobs13 : List ℕ := [0xb700b4b600b1b3002000,0x5f74005f74001945,0x272b00273f001946]
def raw14UniformArc24Jobs14 : List ℕ := [0x6075006075001948,0x282b00283f001949,0x1c22001c22001987,0xd000d001188]
def raw14UniformArc24Jobs15 : List ℕ := [0x283900284300198a,0x39004300118b,0x20200030300198d,0x2000300118e]
def raw14UniformArc24Jobs16 : List ℕ := [0x202000303001990,0x300030001191,0x272c0027ab001993,0x2c00a3001194]
def raw14UniformArc24Jobs17 : List ℕ := [0x1c22001c22001996,0xe000e001197,0xe000e0011c9,0x3300360011ca,0x3300360011cc]
def raw14UniformArc24Jobs18 : List ℕ := [0x3100470011cf,0x3100470011d0,0x3000300011d2,0xd000d0011d5,0xa000a0011d6,0xe000e0011d8]
def raw14UniformArc24Jobs19 : List ℕ := [0xb000b0011d9,0x8b008b0011db,0x8c00c00011de,0xf000f0011df,0x2300250011e1,0xd000d0011e4]
def raw14UniformArc24Jobs20 : List ℕ := [0x2300250011e5,0xb000b00120b,0xa000ae00120c,0xf000f001211,0x10001001212,0x240026001217]
def raw14UniformArc24Jobs21 : List ℕ := [0x240026001218,0xb000b00121a,0x2f002f00121d,0xf000f001220,0xa000a001223,0x340037001226]
def raw14UniformArc24Jobs22 : List ℕ := [0x340037001227,0x2f002f00122c,0x1000100122d,0xa000a001232,0x7f003b001233,0xac00ad001259]
def raw14UniformArc24Jobs23 : List ℕ := [0x2e002e00125a,0x1000100125f,0x3200350038001a65,0x3200350038001a68,0x1000100126e]
def raw14UniformArc24Jobs24 : List ℕ := [0x3b003b001274,0x2e002e001275,0x900097009e001aa7,0x8f0096009d001ab6]
def raw14UniformArc24Jobs25 : List ℕ := [0x5e73005e73001800,0x7000700011d6,0x7100710011e5,0x680068001227,0x670067001265]
def raw14UniformArc24Jobs26 : List ℕ := [0x690069001268,0x1000100126e,0x660066001274,0x5b005b001275,0x5d005d0012a7,0x5c005c0012b6]
def raw14UniformArc24Jobs27 : List ℕ := [0x79007d001000,0x630063001145,0x76007a001146,0x640064001148,0x1e001e001187,0x90009001188]
def raw14UniformArc24Jobs28 : List ℕ := [0x2000300118d,0x77007b001193,0x1e001e001196,0x900090011d5,0x900090011e4]
def raw14UniformArc24Jobs29 : List ℕ := [0x2daf09e1,0x787c2da411e4,0x4f4f41411223,0x7e410a32]
def raw14UniformArc24Jobs30 : List ℕ := [0x12a60993,0x12810994,0x4d4d4e4e5656555558582996,0x171706061197,0x5757868611d5]
def raw14UniformArc24Jobs31 : List ℕ := [0x5353444411d6,0x17170606060619d8,0x87be09db,0x46bc09de,0x138109e1,0x134009e4,0x2a2a09e5]
def raw14UniformArc24Jobs32 : List ℕ := [0x181818185151505010112a17,0x151515154949484810112a18]
def raw14UniformArc24Jobs33 : List ℕ := [0x203454545881a1d,0x545444851223,0x52522a2a1226,0xb9880a2c,0x3a3d0a32,0x29290a33]
def raw14UniformArc24Jobs34 : List ℕ := [0x40404041616777b0203040416164b4b767a4a4a797d5a65]
def raw14UniformArc24Jobs35 : List ℕ := [0x4c4c29291274]
def raw14UniformArc24Jobs36 : List ℕ := [0xa1b5b20c00,0x59590945,0x2b800946,0x5a5a0948,0x2b3f0949,0x19190987,0x7070988,0x3943098a,0x2c2098d,0x203098e,0x2c10990]
def raw14UniformArc24Jobs37 : List ℕ := [0x2c800993,0x2caa0994,0x19190996,0x8080997,0x80809c9,0x333609ca,0x318e09cf,0x314709d0,0x70709d5,0x50509d6,0x80809d8,0xbfbb09db]
def raw14UniformArc24Jobs38 : List ℕ := [0x8c8e09de,0x232509e1,0x70709e4,0x232509e5,0x24260a17,0x24260a18,0x8a8d0a1d,0x5050a23,0x34370a26,0x8a8d0a2c,0x5050a32,0x7f3e0a33]
def raw14UniformArc24Jobs39 : List ℕ := [0x3235380e65,0x3e3e0a74]
def raw14ChunkNode1052 : AssignmentTree 51 := raw14UniformArc24Context1052.node (((raw14UniformArc24Jobs36.map raw14UniformArc24Context1052.tree)++(raw14UniformArc24Jobs37.map raw14UniformArc24Context1052.tree))++((raw14UniformArc24Jobs38.map raw14UniformArc24Context1052.tree)++(raw14UniformArc24Jobs39.map raw14UniformArc24Context1052.tree)))
def raw14ChunkNode1051 : AssignmentTree 51 := raw14UniformArc24Context1051.node (([raw14ChunkNode1052]++((raw14UniformArc24Jobs30.map raw14UniformArc24Context1051.tree)++(raw14UniformArc24Jobs31.map raw14UniformArc24Context1051.tree)))++(((raw14UniformArc24Jobs32.map raw14UniformArc24Context1051.tree)++(raw14UniformArc24Jobs33.map raw14UniformArc24Context1051.tree))++((raw14UniformArc24Jobs34.map raw14UniformArc24Context1051.tree)++(raw14UniformArc24Jobs35.map raw14UniformArc24Context1051.tree))))
def raw14ChunkNode1050 : AssignmentTree 51 := raw14UniformArc24Context1050.node ([raw14ChunkNode1051]++(raw14UniformArc24Jobs29.map raw14UniformArc24Context1050.tree))
def raw14ChunkNode905 : AssignmentTree 51 := raw14UniformArc24Context905.node ((raw14UniformArc24Jobs27.map raw14UniformArc24Context905.tree)++(raw14UniformArc24Jobs28.map raw14UniformArc24Context905.tree))
def raw14ChunkNode479 : AssignmentTree 51 := raw14UniformArc24Context479.node ((raw14UniformArc24Jobs25.map raw14UniformArc24Context479.tree)++(raw14UniformArc24Jobs26.map raw14UniformArc24Context479.tree))
def raw14ChunkNode3 : AssignmentTree 51 := raw14UniformArc24Context3.node ((((raw14UniformArc24Jobs13.map raw14UniformArc24Context3.tree)++((raw14UniformArc24Jobs14.map raw14UniformArc24Context3.tree)++(raw14UniformArc24Jobs15.map raw14UniformArc24Context3.tree)))++((raw14UniformArc24Jobs16.map raw14UniformArc24Context3.tree)++((raw14UniformArc24Jobs17.map raw14UniformArc24Context3.tree)++(raw14UniformArc24Jobs18.map raw14UniformArc24Context3.tree))))++(((raw14UniformArc24Jobs19.map raw14UniformArc24Context3.tree)++((raw14UniformArc24Jobs20.map raw14UniformArc24Context3.tree)++(raw14UniformArc24Jobs21.map raw14UniformArc24Context3.tree)))++((raw14UniformArc24Jobs22.map raw14UniformArc24Context3.tree)++((raw14UniformArc24Jobs23.map raw14UniformArc24Context3.tree)++(raw14UniformArc24Jobs24.map raw14UniformArc24Context3.tree)))))
def raw14ChunkNode2 : AssignmentTree 51 := raw14UniformArc24Context2.node ((([raw14ChunkNode3]++((raw14UniformArc24Jobs2.map raw14UniformArc24Context2.tree)++[raw14ChunkNode479]))++(((raw14UniformArc24Jobs3.map raw14UniformArc24Context2.tree)++(raw14UniformArc24Jobs4.map raw14UniformArc24Context2.tree))++((raw14UniformArc24Jobs5.map raw14UniformArc24Context2.tree)++(raw14UniformArc24Jobs6.map raw14UniformArc24Context2.tree))))++(((raw14UniformArc24Jobs7.map raw14UniformArc24Context2.tree)++((raw14UniformArc24Jobs8.map raw14UniformArc24Context2.tree)++(raw14UniformArc24Jobs9.map raw14UniformArc24Context2.tree)))++(((raw14UniformArc24Jobs10.map raw14UniformArc24Context2.tree)++(raw14UniformArc24Jobs11.map raw14UniformArc24Context2.tree))++([raw14ChunkNode905]++(raw14UniformArc24Jobs12.map raw14UniformArc24Context2.tree)))))
def raw14ChunkNode1 : AssignmentTree 51 := raw14UniformArc24Context1.node ([raw14ChunkNode2]++(raw14UniformArc24Jobs1.map raw14UniformArc24Context1.tree))
def raw14ChunkNode0 : AssignmentTree 51 := raw14UniformArc24Context0.node ([raw14ChunkNode1]++([raw14ChunkNode1050]++(raw14UniformArc24Jobs0.map raw14UniformArc24Context0.tree)))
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
theorem raw14_chunk_children_0 : raw14UniformArc24Context0.c raw14ChunkNode0.children=true := by decide +kernel
theorem raw14_chunk_children_1 : raw14UniformArc24Context1.c raw14ChunkNode1.children=true := by decide +kernel
theorem raw14_chunk_children_2 : raw14UniformArc24Context2.c raw14ChunkNode2.children=true := by decide +kernel
theorem raw14_chunk_children_3 : raw14UniformArc24Context3.c raw14ChunkNode3.children=true := by decide +kernel
theorem raw14_chunk_children_479 : raw14UniformArc24Context479.c raw14ChunkNode479.children=true := by decide +kernel
theorem raw14_chunk_children_905 : raw14UniformArc24Context905.c raw14ChunkNode905.children=true := by decide +kernel
theorem raw14_chunk_children_1050 : raw14UniformArc24Context1050.c raw14ChunkNode1050.children=true := by decide +kernel
theorem raw14_chunk_children_1051 : raw14UniformArc24Context1051.c raw14ChunkNode1051.children=true := by decide +kernel
theorem raw14_chunk_children_1052 : raw14UniformArc24Context1052.c raw14ChunkNode1052.children=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw14_six_checked_0 : raw14UniformArc24Context0.check raw14UniformArc24Jobs0=true := by decide +kernel
theorem raw14_six_checked_1 : raw14UniformArc24Context1.check raw14UniformArc24Jobs1=true := by decide +kernel
theorem raw14_six_checked_2 : raw14UniformArc24Context2.check raw14UniformArc24Jobs2=true := by decide +kernel
theorem raw14_six_checked_3 : raw14UniformArc24Context2.check raw14UniformArc24Jobs3=true := by decide +kernel
theorem raw14_six_checked_4 : raw14UniformArc24Context2.check raw14UniformArc24Jobs4=true := by decide +kernel
theorem raw14_six_checked_5 : raw14UniformArc24Context2.check raw14UniformArc24Jobs5=true := by decide +kernel
theorem raw14_six_checked_6 : raw14UniformArc24Context2.check raw14UniformArc24Jobs6=true := by decide +kernel
theorem raw14_six_checked_7 : raw14UniformArc24Context2.check raw14UniformArc24Jobs7=true := by decide +kernel
theorem raw14_six_checked_8 : raw14UniformArc24Context2.check raw14UniformArc24Jobs8=true := by decide +kernel
theorem raw14_six_checked_9 : raw14UniformArc24Context2.check raw14UniformArc24Jobs9=true := by decide +kernel
theorem raw14_six_checked_10 : raw14UniformArc24Context2.check raw14UniformArc24Jobs10=true := by decide +kernel
theorem raw14_six_checked_11 : raw14UniformArc24Context2.check raw14UniformArc24Jobs11=true := by decide +kernel
theorem raw14_six_checked_12 : raw14UniformArc24Context2.check raw14UniformArc24Jobs12=true := by decide +kernel
theorem raw14_six_checked_13 : raw14UniformArc24Context3.check raw14UniformArc24Jobs13=true := by decide +kernel
theorem raw14_six_checked_14 : raw14UniformArc24Context3.check raw14UniformArc24Jobs14=true := by decide +kernel
theorem raw14_six_checked_15 : raw14UniformArc24Context3.check raw14UniformArc24Jobs15=true := by decide +kernel
theorem raw14_six_checked_16 : raw14UniformArc24Context3.check raw14UniformArc24Jobs16=true := by decide +kernel
theorem raw14_six_checked_17 : raw14UniformArc24Context3.check raw14UniformArc24Jobs17=true := by decide +kernel
theorem raw14_six_checked_18 : raw14UniformArc24Context3.check raw14UniformArc24Jobs18=true := by decide +kernel
theorem raw14_six_checked_19 : raw14UniformArc24Context3.check raw14UniformArc24Jobs19=true := by decide +kernel
theorem raw14_six_checked_20 : raw14UniformArc24Context3.check raw14UniformArc24Jobs20=true := by decide +kernel
theorem raw14_six_checked_21 : raw14UniformArc24Context3.check raw14UniformArc24Jobs21=true := by decide +kernel
theorem raw14_six_checked_22 : raw14UniformArc24Context3.check raw14UniformArc24Jobs22=true := by decide +kernel
theorem raw14_six_checked_23 : raw14UniformArc24Context3.check raw14UniformArc24Jobs23=true := by decide +kernel
theorem raw14_six_checked_24 : raw14UniformArc24Context3.check raw14UniformArc24Jobs24=true := by decide +kernel
theorem raw14_six_checked_25 : raw14UniformArc24Context479.check raw14UniformArc24Jobs25=true := by decide +kernel
theorem raw14_six_checked_26 : raw14UniformArc24Context479.check raw14UniformArc24Jobs26=true := by decide +kernel
theorem raw14_six_checked_27 : raw14UniformArc24Context905.check raw14UniformArc24Jobs27=true := by decide +kernel
theorem raw14_six_checked_28 : raw14UniformArc24Context905.check raw14UniformArc24Jobs28=true := by decide +kernel
theorem raw14_six_checked_29 : raw14UniformArc24Context1050.check raw14UniformArc24Jobs29=true := by decide +kernel
theorem raw14_six_checked_30 : raw14UniformArc24Context1051.check raw14UniformArc24Jobs30=true := by decide +kernel
theorem raw14_six_checked_31 : raw14UniformArc24Context1051.check raw14UniformArc24Jobs31=true := by decide +kernel
theorem raw14_six_checked_32 : raw14UniformArc24Context1051.check raw14UniformArc24Jobs32=true := by decide +kernel
theorem raw14_six_checked_33 : raw14UniformArc24Context1051.check raw14UniformArc24Jobs33=true := by decide +kernel
theorem raw14_six_checked_34 : raw14UniformArc24Context1051.check raw14UniformArc24Jobs34=true := by decide +kernel
theorem raw14_six_checked_35 : raw14UniformArc24Context1051.check raw14UniformArc24Jobs35=true := by decide +kernel
theorem raw14_six_checked_36 : raw14UniformArc24Context1052.check raw14UniformArc24Jobs36=true := by decide +kernel
theorem raw14_six_checked_37 : raw14UniformArc24Context1052.check raw14UniformArc24Jobs37=true := by decide +kernel
theorem raw14_six_checked_38 : raw14UniformArc24Context1052.check raw14UniformArc24Jobs38=true := by decide +kernel
theorem raw14_six_checked_39 : raw14UniformArc24Context1052.check raw14UniformArc24Jobs39=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw14_chunk_evidence_1052 : raw14UniformArc24Context1052.E raw14ChunkNode1052 :=
  PatternContext.step (ctx:=raw14UniformArc24Context1052) raw14_chunk_children_1052 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_six_checked_36) (PatternContext.evidence raw14_six_checked_37)) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_38) (PatternContext.evidence raw14_six_checked_39)))
theorem raw14_chunk_evidence_1051 : raw14UniformArc24Context1051.E raw14ChunkNode1051 :=
  PatternContext.step (ctx:=raw14UniformArc24Context1051) raw14_chunk_children_1051 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1052) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_30) (PatternContext.evidence raw14_six_checked_31))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_six_checked_32) (PatternContext.evidence raw14_six_checked_33)) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_34) (PatternContext.evidence raw14_six_checked_35))))
theorem raw14_chunk_evidence_1050 : raw14UniformArc24Context1050.E raw14ChunkNode1050 :=
  PatternContext.step (ctx:=raw14UniformArc24Context1050) raw14_chunk_children_1050 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1051) (PatternContext.evidence raw14_six_checked_29))
theorem raw14_chunk_evidence_905 : raw14UniformArc24Context905.E raw14ChunkNode905 :=
  PatternContext.step (ctx:=raw14UniformArc24Context905) raw14_chunk_children_905 (refinementEvidence_append (PatternContext.evidence raw14_six_checked_27) (PatternContext.evidence raw14_six_checked_28))
theorem raw14_chunk_evidence_479 : raw14UniformArc24Context479.E raw14ChunkNode479 :=
  PatternContext.step (ctx:=raw14UniformArc24Context479) raw14_chunk_children_479 (refinementEvidence_append (PatternContext.evidence raw14_six_checked_25) (PatternContext.evidence raw14_six_checked_26))
theorem raw14_chunk_evidence_3 : raw14UniformArc24Context3.E raw14ChunkNode3 :=
  PatternContext.step (ctx:=raw14UniformArc24Context3) raw14_chunk_children_3 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_six_checked_13) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_14) (PatternContext.evidence raw14_six_checked_15))) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_16) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_17) (PatternContext.evidence raw14_six_checked_18)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_six_checked_19) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_20) (PatternContext.evidence raw14_six_checked_21))) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_22) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_23) (PatternContext.evidence raw14_six_checked_24)))))
theorem raw14_chunk_evidence_2 : raw14UniformArc24Context2.E raw14ChunkNode2 :=
  PatternContext.step (ctx:=raw14UniformArc24Context2) raw14_chunk_children_2 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_3) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_2) (refinementEvidence_singleton raw14_chunk_evidence_479))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_six_checked_3) (PatternContext.evidence raw14_six_checked_4)) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_5) (PatternContext.evidence raw14_six_checked_6)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_six_checked_7) (refinementEvidence_append (PatternContext.evidence raw14_six_checked_8) (PatternContext.evidence raw14_six_checked_9))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw14_six_checked_10) (PatternContext.evidence raw14_six_checked_11)) (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_905) (PatternContext.evidence raw14_six_checked_12)))))
theorem raw14_chunk_evidence_1 : raw14UniformArc24Context1.E raw14ChunkNode1 :=
  PatternContext.step (ctx:=raw14UniformArc24Context1) raw14_chunk_children_1 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_2) (PatternContext.evidence raw14_six_checked_1))
theorem raw14_chunk_evidence_0 : raw14UniformArc24Context0.E raw14ChunkNode0 :=
  PatternContext.step (ctx:=raw14UniformArc24Context0) raw14_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1050) (PatternContext.evidence raw14_six_checked_0)))
theorem raw14_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch14.target.vertexCount rawPatch14.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw14ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune raw14ChunkSupport0 raw14ChunkPlan0 raw14ChunkNode0 := raw14_chunk_evidence_0
  rw [←raw14_edge_values] at hcert
  exact rawPatch_transition_of_arcEvidence avoid cover rawPatch14 rawPatch14_positive
    raw14FastOracle raw14CompactLengthOracle
    raw14_fast_oracle_valid raw14_compact_length_summary
    raw14ChunkTargets raw14ChunkSupport0 raw14ChunkPlan0 raw14ChunkNode0
    raw14_chunk_root_support raw14_chunk_root_eq raw14_chunk_plan_valid raw14_chunk_plan_faces hcert f

#print axioms raw14_chunked_transition
end FullTurnCertificate
