import RankInputs20
import ArcPrune
import PackedSixHybrid

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
abbrev raw20EdgeValues : List (ℕ×ℕ) := rawPatch20.target.edges
theorem raw20_edge_values : rawPatch20.target.edges=raw20EdgeValues := rfl

def raw20ChunkTargets : List NextTarget := []
def raw20ChunkPrune : PartialState (Fin 48) → Bool :=
  arcPrune raw20CompactLengthOracle
def raw20ChunkRoot : Fin 12 → Option (Fin 48) := patchRootAssignment rawPatch20 rawPatch20_positive

def raw20ChunkSupport0 : Finset (Fin 48) := {7,8,47}
def raw20ChunkSupport1 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,47}
def raw20ChunkSupport2 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,47}
def raw20ChunkSupport3 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,47}
def raw20ChunkSupport4 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,47}
def raw20ChunkSupport5 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,47}
def raw20ChunkSupport6 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,47}
def raw20ChunkSupport7 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47}

def raw20ChunkFace0 : Fin 12 → Fin 48 := ![0,1,2,3,4,5,6,7,8,9,10,11]
theorem raw20_chunk_face0_eq :
    patchFaceFunction rawPatch20 rawPatch20_positive [0,1,2,3,4,5,6,7,8,9,10,11]=raw20ChunkFace0 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch20 rawPatch20_positive [0,1,2,3,4,5,6,7,8,9,10,11] i).val=(raw20ChunkFace0 i).val) i
def raw20ChunkRefFace0 : RefinementFace 48 :=
  ⟨{0,1,2,3,4,5,6,7,8,9,10,11},raw20ChunkSupport1,raw20ChunkFace0⟩

def raw20ChunkFace1 : Fin 12 → Fin 48 := ![0,1,2,12,13,14,15,16,17,18,19,20]
theorem raw20_chunk_face1_eq :
    patchFaceFunction rawPatch20 rawPatch20_positive [0,1,2,12,13,14,15,16,17,18,19,20]=raw20ChunkFace1 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch20 rawPatch20_positive [0,1,2,12,13,14,15,16,17,18,19,20] i).val=(raw20ChunkFace1 i).val) i
def raw20ChunkRefFace1 : RefinementFace 48 :=
  ⟨{0,1,2,12,13,14,15,16,17,18,19,20},raw20ChunkSupport2,raw20ChunkFace1⟩

def raw20ChunkFace2 : Fin 12 → Fin 48 := ![0,1,21,22,23,24,25,7,8,9,10,11]
theorem raw20_chunk_face2_eq :
    patchFaceFunction rawPatch20 rawPatch20_positive [0,1,21,22,23,24,25,7,8,9,10,11]=raw20ChunkFace2 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch20 rawPatch20_positive [0,1,21,22,23,24,25,7,8,9,10,11] i).val=(raw20ChunkFace2 i).val) i
def raw20ChunkRefFace2 : RefinementFace 48 :=
  ⟨{0,1,7,8,9,10,11,21,22,23,24,25},raw20ChunkSupport3,raw20ChunkFace2⟩

def raw20ChunkFace3 : Fin 12 → Fin 48 := ![0,11,10,32,31,30,29,28,27,26,19,20]
theorem raw20_chunk_face3_eq :
    patchFaceFunction rawPatch20 rawPatch20_positive [0,11,10,32,31,30,29,28,27,26,19,20]=raw20ChunkFace3 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch20 rawPatch20_positive [0,11,10,32,31,30,29,28,27,26,19,20] i).val=(raw20ChunkFace3 i).val) i
def raw20ChunkRefFace3 : RefinementFace 48 :=
  ⟨{0,10,11,19,20,26,27,28,29,30,31,32},raw20ChunkSupport4,raw20ChunkFace3⟩

def raw20ChunkFace4 : Fin 12 → Fin 48 := ![1,2,3,4,5,6,7,25,24,23,22,21]
theorem raw20_chunk_face4_eq :
    patchFaceFunction rawPatch20 rawPatch20_positive [1,2,3,4,5,6,7,25,24,23,22,21]=raw20ChunkFace4 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch20 rawPatch20_positive [1,2,3,4,5,6,7,25,24,23,22,21] i).val=(raw20ChunkFace4 i).val) i
def raw20ChunkRefFace4 : RefinementFace 48 :=
  ⟨{1,2,3,4,5,6,7,21,22,23,24,25},raw20ChunkSupport5,raw20ChunkFace4⟩

def raw20ChunkFace5 : Fin 12 → Fin 48 := ![2,3,40,39,38,37,36,35,34,33,13,12]
theorem raw20_chunk_face5_eq :
    patchFaceFunction rawPatch20 rawPatch20_positive [2,3,40,39,38,37,36,35,34,33,13,12]=raw20ChunkFace5 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch20 rawPatch20_positive [2,3,40,39,38,37,36,35,34,33,13,12] i).val=(raw20ChunkFace5 i).val) i
def raw20ChunkRefFace5 : RefinementFace 48 :=
  ⟨{2,3,12,13,33,34,35,36,37,38,39,40},raw20ChunkSupport6,raw20ChunkFace5⟩

def raw20ChunkFace6 : Fin 12 → Fin 48 := ![8,9,10,32,31,41,42,43,44,45,46,47]
theorem raw20_chunk_face6_eq :
    patchFaceFunction rawPatch20 rawPatch20_positive [8,9,10,32,31,41,42,43,44,45,46,47]=raw20ChunkFace6 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch20 rawPatch20_positive [8,9,10,32,31,41,42,43,44,45,46,47] i).val=(raw20ChunkFace6 i).val) i
def raw20ChunkRefFace6 : RefinementFace 48 :=
  ⟨{8,9,10,31,32,41,42,43,44,45,46,47},raw20ChunkSupport7,raw20ChunkFace6⟩

def raw20ChunkPlan7 : List (RefinementFace 48) := []
def raw20ChunkPlan6 : List (RefinementFace 48) := raw20ChunkRefFace6::raw20ChunkPlan7
def raw20ChunkPlan5 : List (RefinementFace 48) := raw20ChunkRefFace5::raw20ChunkPlan6
def raw20ChunkPlan4 : List (RefinementFace 48) := raw20ChunkRefFace4::raw20ChunkPlan5
def raw20ChunkPlan3 : List (RefinementFace 48) := raw20ChunkRefFace3::raw20ChunkPlan4
def raw20ChunkPlan2 : List (RefinementFace 48) := raw20ChunkRefFace2::raw20ChunkPlan3
def raw20ChunkPlan1 : List (RefinementFace 48) := raw20ChunkRefFace1::raw20ChunkPlan2
def raw20ChunkPlan0 : List (RefinementFace 48) := raw20ChunkRefFace0::raw20ChunkPlan1

theorem raw20_chunk_root_support :
    raw20ChunkSupport0=assignmentSupport raw20ChunkRoot := by decide +kernel
theorem raw20_chunk_plan_valid : SupportPlanValid raw20ChunkSupport0 raw20ChunkPlan0 := by
  decide +kernel
theorem raw20_chunk_plan_faces :
    raw20ChunkPlan0.map RefinementFace.face=patchFaceFunctions rawPatch20 rawPatch20_positive := by
  change [raw20ChunkFace0,raw20ChunkFace1,raw20ChunkFace2,raw20ChunkFace3,raw20ChunkFace4,raw20ChunkFace5,raw20ChunkFace6] = [patchFaceFunction rawPatch20 rawPatch20_positive [0,1,2,3,4,5,6,7,8,9,10,11],patchFaceFunction rawPatch20 rawPatch20_positive [0,1,2,12,13,14,15,16,17,18,19,20],patchFaceFunction rawPatch20 rawPatch20_positive [0,1,21,22,23,24,25,7,8,9,10,11],patchFaceFunction rawPatch20 rawPatch20_positive [0,11,10,32,31,30,29,28,27,26,19,20],patchFaceFunction rawPatch20 rawPatch20_positive [1,2,3,4,5,6,7,25,24,23,22,21],patchFaceFunction rawPatch20 rawPatch20_positive [2,3,40,39,38,37,36,35,34,33,13,12],patchFaceFunction rawPatch20 rawPatch20_positive [8,9,10,32,31,41,42,43,44,45,46,47]]
  simp only [raw20_chunk_face0_eq,raw20_chunk_face1_eq,raw20_chunk_face2_eq,raw20_chunk_face3_eq,raw20_chunk_face4_eq,raw20_chunk_face5_eq,raw20_chunk_face6_eq]
  rfl

def raw20PooledWords : List (List ℕ) := [[0x3f31008100b2892076639259a7a03,0xfd834922f8e284d3020402ca,0x3f31008100b28922f8a39259a7a03,0x3f31008100b28922fba59238a134c,0x3f31008100b28922fce59238a134c,0x3f31008100b28922fba39259a7a03,0x3f31008100b28922fce39259a7a03,0x3f31008100b28920767a9238a134c,0xfd834922fce284d3020402ca,0xfd835a6e48e284d302040513,0xfd835a6dc8e284d302040513,0x3f31008100b2a07de75c6fa185103,0x3f31008100b2892071ba4503ce34c,0x3f31008100b28920767a4503ce34c,0xfd83c8bf39238a134c08100b289,0xfd835867a8e284d302055597],[0xfd834922fba284d3020402ca,0x3f31008100b28922fbb49238a134c,0x3f31008100b28922fcf49238a134c,0x3f31008100b2a07de75c6e38a134c,0xfd83c8bee9238a134c08100b289,0xfd83db7259238a134c0810144da,0x3f31008100b2a07de7639259a7a03,0x3f31008100b28920767ae659a7a03,0x3f31008100b2a07de75ce7a185103,0x3f31008100b2a07de75c6e59a7a03,0xfd834922fbb484d3020402ca,0xfd834922fcf484d3020402ca,0xfd835759504230d38f43a658,0xfd83c8beed238a134c08100b289,0xfd83c8bf3d238a134c08100b289,0x3f31008100b2892071bae638a134c],[0x3f31008100b28920767ae638a134c,0x3f31008100b2a07e9aabb2dba134c,0x3f31008100b2892071bae503ce34c,0x3f31008100b28920767ae503ce34c,0x3f3100810144d24503fa647185103,0x3f3100810144da6dce7a647185103,0x3f31008100b2a07de75c6f68a134c,0x3f3100815565d864722f9238a134c,0xfd835867ae6284d302055597,0xfd835a6f68e284d302040513,0x3f70438d877,0x3f7044dadd2,0x3f704dda4d2,0x3f31008100b2a07de75c9238a134c,0x3f3100810144da6dc8a39259a7a03,0xfd835a6dcda284d302040513],[0xfd835ada48e284d302040513,0xfd835ade48e284d302040513,0xfd83db7369238a134c0810144da,0x3f70438d875,0x3f70438d876,0x3f31008100b2892071ba6dc8a134c,0x3f31008100b2892071bae783ce34c,0x3f31008100b2892071bae788a134c,0x3f31008100b28920767a6dc8a134c,0x3f31008100b28920767ae783ce34c,0x3f31008100b28920767ae788a134c,0x3f31008100b28922fbb44503ce34c,0x3f31008100b28922fcf44503ce34c,0x3f31008100b2a07de7659238a134c,0x3f31008100b2a07de778e7a185103,0x3f3100810144d24503ef207185103],[0xfd835867ae7884d302055597,0xfd835a6dc76284d302040513,0xfd835a6f58e284d302040513,0xfd835ad648e284d302040513,0xfd83d9eb99238a134c0815565d8,0x3f31008100b2892071ba6dc76134c,0x3f31008100b2892071ba6dcde134c,0x3f31008100b2892071bae5c76134c,0x3f31008100b2892071bae78dce34c,0x3f31008100b2892071bae78de134c,0x3f31008100b28920767a6dc76134c,0x3f31008100b28920767a6dcde134c,0x3f31008100b28920767ae5c76134c,0x3f31008100b28920767ae78dce34c,0x3f31008100b28920767ae78de134c,0x3f31008100b28922fbb4d638a134c],[0x3f31008100b28922fcf4d638a134c,0x3f3100810144da6f4baf207185103,0x3f3100810144da6f4cef207185103,0x3f3100815565d864722fbb48a134c,0x3f3100815565d864722fbb49a7a03,0x3f3100815565d864722fcf48a134c,0x3f3100815565d864722fcf49a7a03,0xfd835a6dcde284d302040513,0xfd83769648e284d38f4114b7,0x3f3100402ca81f79d71be99617595,0x3f31008100b2892076504789a7a03,0x3f31008100b28920767a6dc9a7a03,0x3f31008100b28920767ae789a7a03,0x3f31008100b28922fbb4d659a7a03,0x3f31008100b28922fcf4d659a7a03,0x3f31008100b2a07de75cd638a134c],[0x3f31008100b2a07de75cd659a7a03,0x3f31008100b2a07de75cde38a134c,0x3f3100810144d2450baf207185103,0x3f3100810144d2450cef207185103,0x3f3100810144da6f8e7a647185103,0xfd83461440c230d38f411e7a,0xfd834a2c004230d38fbaf209,0xfd834a2c004230d38fcef209,0xfd835759504230d38fe7a658,0xfd835a6dc77684d302040513,0xfd835a6dcd6284d302040513,0xfd835adf68e284d302040513,0xfd837ae788e284d3020c4146,0xfd845cda69648e284d30204051369b,0x3f706db7693491,0x3f706dce3618b6],[0x3f31008100b28922fbb4d503ce34c,0x3f31008100b28922fcf4d503ce34c,0x3f31008100b2a07e9aabb2db8e34c,0x3f3100810144d2478e7a647185103,0x3f3100810144da6dc9a59238a134c,0xfd83c928b00108c34e3d0d2ebc8,0xfd83c928b00108c34e3d0d33bc8,0xfd846fbb49648e284d3020402ca248,0xfd846fcf49648e284d3020402ca248,0x3f31008100b289207650478de7a03,0x3f31008100b28920767a6dc767a03,0x3f31008100b28920767a6dcde7a03,0x3f31008100b28920767ae5c767a03,0x3f31008100b28920767ae78de7a03,0x3f31008100b2a07de75c6f69a7a03,0x3f3100810144d2d6592f207185103],[0x3f3100810144d2d74baf207185103,0x3f3100810144d2d74cef207185103,0x3f3100815565d864722fbb43ce34c,0x3f3100815565d864722fcf43ce34c,0x3f3100815565d867a8a39259a7a03,0x3f3100831051bae5a4d24503ce34c,0x3f3102892076504524da6dc75e7e0,0x3f34d30e874,0xfd83400555976198e46da4d4,0xfd83461440c230d38f438e7a,0xfd834a2c004230d3b4baf209,0xfd834a2c004230d3b4cef209,0xfd835759504230d3b8e7a658,0xfd835a6dcdf684d302040513,0xfd835a6f6d6284d302040513,0xfd835adb58e284d302040513],[0xfd835b6935000420c4146eb9,0xfd83796da4d40015565d867a,0xfd837a6dc76284d3020c4146,0xfd837a6dc8e284d3020c4146,0xfd837ae5b72284d3020c4146,0xfd837ae5c76284d3020c4146,0xfd837ae78de284d3020c4146,0xfd83d9eb9e238a134c0815565d8,0xfd83d9eb9e378a134c0815565d8,0xfd83db71d9238a134c0810144da,0xfd83db71dda38a134c0810144da,0xfd83db736d638a134c0810144da,0xfd83dbd659238a134c0810144da,0xfd83dbda59238a134c0810144da,0x3f704361dce,0x3f7063ce361d76],[0x3f7063ce361df8,0x3f708185103a38e7a,0x3f70a38f4191c8be284d,0x3f70a8628d91c8bcf38d,0x3f70ae861440e89dd71b,0x3f70ae861440e89dd739,0x3f70ae861440e89f771b,0x3f70ae861440e89f7e39,0x3f31000b28922fce134e3d04524d4,0x3f31008100b2a07de75cdf68a134c,0x3f3100810144d2450df8e7a185103,0x3f3100810144da6fa64722fce134c,0x3f3100810144dad6392f207185103,0x3f3100810144dad6592f207185103,0x3f3100810144dad74baf207185103,0x3f3100810144dad74cef207185103],[0xfd83669648e284d38f411df6,0xfd83669648e284d38f411e37,0xfd836fce48e284d38f4191c8,0xfd83759648e284d38f4114b6,0xfd837a6dc77684d3020c4146,0xfd837a6dcde284d3020c4146,0xfd837ae5b73684d3020c4146,0xfd837ae5c77684d3020c4146,0xfd837ae78df684d3020c4146,0xfd83db7379238a134c0810144da,0xfd83db737da38a134c0810144da,0x3f7063ce361db7,0x3f706d4e3618b6,0x3f706df88a134e,0x3f708e0f38d862db7,0x3f3100402ca81f79de39e99617595],[0x3f31004051369be39e861d9617595,0x3f31008100b28922fbadb2ba8e34c,0x3f31008100b28922fbb4d76dce34c,0x3f31008100b28922fcf4d76dce34c,0x3f31008100b2a07de75cde59a7a03,0x3f31008100b2a07de776d638a134c,0x3f31008100b2a07de776d659a7a03,0x3f31008100b2a07e9aabb2dbb4d4c,0x3f3100810144d24769a59238a134c,0x3f3100810144d2476d659238a134c,0x3f3100810144d2478de59238a134c,0x3f3100810144da6dcdf8e7a185103,0x3f3100810144da6f6d639259a7a03,0x3f3100810144da6f6d659238a134c,0x3f3100810144da9238ba647185103,0x3f3100815565d864722fbb4d4e34c],[0x3f3100815565d864722fcf4d4e34c,0x3f3100815565d867ae524503ce34c,0x3f3102892071bae524da6dc75e7e0,0x3f34d30e878,0xfd83400555976198e4e1a4d4,0xfd834230d38f411e7a185103,0xfd83461440c230d38fdf8e7a,0xfd8355040513491e7a6585d6,0xfd835a6dcdb584d302040513,0xfd835adf6d6284d302040513,0xfd835e75c9648d91c824a81f,0xfd835e75ce228d91c824a81f,0xfd835e75ce248d91c824a81f,0xfd8376d648e284d38f4114b7,0xfd83786935000420c4146eb9,0xfd8379e1a4d40015565d867a],[0xfd837a6dcdf684d3020c4146,0xfd83c8beed358a134c08100b289,0xfd83c8bf3d358a134c08100b289,0xfd83c928b00108c34e3f5d2ebc8,0xfd83c928b00108c34e3f5d33bc8,0xfd83d85d654108c34e3d0479e99,0xfd83d85d654108c34e3d0e39e99,0xfd83db71d9238a134c0831051ba,0xfd83db71dda38a134c0831051ba,0xfd83dc6da4d40010831051bae78,0xfd83f6d659238a134c0810144da,0xfd83f7da59238a134c0810144da,0xfd83f96da9238a134c0831051ba,0xfd83f96dada38a134c0831051ba,0xfd83f96dc9238a134c0831051ba,0xfd83f96dcda38a134c0831051ba],[0xfd83f971d9238a134c0831051ba,0xfd83f971dda38a134c0831051ba,0xfd83f9e1a6e38a134c0831051ba,0xfd83f9e1c6e38a134c0831051ba,0xfd83f9e379238a134c0831051ba,0xfd83f9e37da38a134c0831051ba,0xfd83fa18510308c34e3d0452e39,0xfd845cdb59648e284d30204051369b,0xfd847ae5b6a48e284d302055597619,0xfd847ae5b7248e284d302055597619,0xfd847ae789648e284d302055597619,0xfd847ae78de48e284d302055597619,0x3f70638d877d8f,0x3f7063ce361df6,0x3f7064936b7e11,0x3f706d8e3618b5],[0x3f706d8e3618b7,0x3f706e37693491,0x3f70840f38d875db7,0x3f708d76dda4d2450,0x3f708db738d8628f5,0x3f708db7e2284d38f,0x3f70a1440c2337e39e86,0x3f70ae861440c2337e39,0x3f31000b28922fbb4d76df84524d4,0x3f31000b28922fcf4d76df84524d4,0x3f3100402ca81fa6ae0f419617595,0x3f3100402ca81fa6ae39e99617595,0x3f31004051349140f3b9e99617595,0x3f31008100b28922fbadb2baa134c,0x3f31008100b28922fbb46dc76134c,0x3f31008100b28922fbb46dc8a134c],[0x3f31008100b28922fbb46dcde134c,0x3f31008100b28922fbb4d5c76134c,0x3f31008100b28922fbb4d763ce34c,0x3f31008100b28922fbb4d768a134c,0x3f31008100b28922fbb4d76de134c,0x3f31008100b28922fcf46dc76134c,0x3f31008100b28922fcf46dc8a134c,0x3f31008100b28922fcf46dcde134c,0x3f31008100b28922fcf4d5c76134c,0x3f31008100b28922fcf4d763ce34c,0x3f31008100b28922fcf4d768a134c,0x3f31008100b28922fcf4d76de134c,0x3f31008100b2a07de75cdf69a7a03,0x3f31008100b2a07de75cdf6d4e34c,0x3f31008100b2a07e9aa39259a7a03,0x3f31008100b2a07e9ab84503ce34c],[0x3f31008100b2a07e9ab8e7a185103,0x3f3100810144d24503f8df69a7a03,0x3f3100810144d2478df6d638a134c,0x3f3100810144d2478df6d659a7a03,0x3f3100810144d2df69a59238a134c,0x3f3100810144d2df6d639259a7a03,0x3f3100810144d2df6d659238a134c,0x3f3100810144da6dcdf6d638a134c,0x3f3100810144da6dcdf6d659a7a03,0x3f3100810144dadf68a39259a7a03,0x3f3100810144dadf69a59238a134c,0x3f3100810144dadf6d639259a7a03,0x3f3100810144dadf6d659238a134c,0x3f3100815565d864722fbb4d6134c,0x3f3100815565d864722fcf4d6134c,0x3f3100815565d867ae78dd03ce34c],[0x3f3100815565d867ae78de38a134c,0x3f3100815565d867ae78df63ce34c,0x3f3100815565d867ae78df68a134c,0x3f3101c61440e89e69648e2879e99,0x3f3106dc75e7e9aabb2dbafcf4d76,0x3f32008100b28922fbb4d5c6dae7a647185103a279a59238a134c,0x3f32008100b28922fbb4d766dae7a647185103a279a59238a134c,0x3f32008100b28922fbb4d76df8e7a647185103a279a59238a134c,0x3f32008100b28922fcf4d5c6dae7a647185103a279a59238a134c,0x3f32008100b28922fcf4d76df8e7a647185103a279a59238a134c,0x3f32008100b2a07e9aabb2dbaf20767ae78dcc3618a39259a7a03,0x3f3200810144d24503f6df8e7a1872092a07e9aabb2dbafcce34c,0x3f3200815565d86472092a07e9aabb2dbafcf4d76df8e7a185103,0x3f3200815565d864722fbb4d76df8e7a185103a279a59238a134c,0xfd834a2c004230d38faa97e0,0xfd83565d867a411493500055],[0xfd83607e9aa284d3020402ca,0xfd836ebc824a2c051369bd74,0xfd8373bc824a2c051369bd74,0xfd83759648e284d38f411df6,0xfd83769648e284d38f411e37,0xfd83db7379238a134c0831051ba,0xfd83db737da38a134c0831051ba,0xfd844824a2c004230d38f411d74baf,0xfd844824a2c004230d38f411d74cef,0xfd846fbb4d648e284d3020402ca248,0xfd846fcf4d648e284d3020402ca248,0x3f7046934b7,0x3f7063618b8dce,0x3f706dda4d2478,0x3f708db538d8628f7,0x3f708dcf38d862d76],[0x3f70adf83ce3618a3d76]]
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20SixStage : HybridStage 48 := ⟨raw20EdgeValues,raw20ChunkTargets,raw20PooledWords,raw20ChunkPrune,9⟩
def raw20SixContext0 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport0,raw20ChunkRefFace0,raw20ChunkPlan1,packedAssignment 0xfffffffffffffef207⟩
def raw20SixContext1 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport1,raw20ChunkRefFace1,raw20ChunkPlan2,packedAssignment 0xfffffffffffffef207⟩
def raw20SixContext2 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport2,raw20ChunkRefFace2,raw20ChunkPlan3,packedAssignment 0xfffffffffffffef207⟩
def raw20SixContext23 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport3,raw20ChunkRefFace3,raw20ChunkPlan4,packedAssignment 0x67fffffffffffef207⟩
def raw20SixContext24 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67fffffffffffef207⟩
def raw20SixContext25 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67fffffffffffef207⟩
def raw20SixContext342 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67fffffdc6fffef207⟩
def raw20SixContext343 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67fffffdc6fffef207⟩
def raw20SixContext832 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffdc77fffffef207⟩
def raw20SixContext833 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffdc77fffffef207⟩
def raw20SixContext949 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67f6dc77fffffef207⟩
def raw20SixContext950 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67f6dc77fffffef207⟩
def raw20SixContext1060 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffdb73fffffef207⟩
def raw20SixContext1061 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffdb73fffffef207⟩
def raw20SixContext1162 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffda6ffffffef207⟩
def raw20SixContext1163 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffda6ffffffef207⟩
def raw20SixContext1244 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffdc6ffffffef207⟩
def raw20SixContext1245 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffdc6ffffffef207⟩
def raw20SixContext1375 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67f6dcfffffffef207⟩
def raw20SixContext1376 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67f6dcfffffffef207⟩
def raw20SixContext1537 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67f6dafffffffef207⟩
def raw20SixContext1538 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67f6dafffffffef207⟩
def raw20SixContext2966 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport1,raw20ChunkRefFace1,raw20ChunkPlan2,packedAssignment 0x1bfffffffffffef207⟩
def raw20SixContext2967 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport2,raw20ChunkRefFace2,raw20ChunkPlan3,packedAssignment 0x1bfffffffffffef207⟩
def raw20SixContext2968 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport3,raw20ChunkRefFace3,raw20ChunkPlan4,packedAssignment 0x1bfffffffffffef207⟩
def raw20SixContext2969 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bfffffffffffef207⟩
def raw20SixContext2970 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bfffffffffffef207⟩
def raw20SixContext3431 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bffdc77fffffef207⟩
def raw20SixContext3432 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bffdc77fffffef207⟩
def raw20SixContext3536 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bf6dc77fffffef207⟩
def raw20SixContext3537 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bf6dc77fffffef207⟩
def raw20SixContext3641 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bffdb73fffffef207⟩
def raw20SixContext3642 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bffdb73fffffef207⟩
def raw20SixContext3935 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bf6dcfffffffef207⟩
def raw20SixContext3936 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bf6dcfffffffef207⟩
def raw20SixContext4073 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bf6dafffffffef207⟩
def raw20SixContext4074 : PatternContext 48 := ⟨raw20SixStage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bf6dafffffffef207⟩
def raw20SixJobs0 : List ℕ := [0x207]
def raw20SixJobs1 : List ℕ := [0x40d46a30381c2e3f1cb0,0x1b946a30381c2e3f1cfe,0x671d1f8fe9cbc5e0cc663f28bf,0x704b25130744e1901,0xe531093f,0xe52f0940,0x1c0e0964b25128984c1d0e89c4e3142,0xe53a0943,0xcc670945,0xcc670946,0x8040068341a0d0cc672148,0x140a080401149,0xdc6e0000000000381c0e070b85cc463394b,0x562c0000000000381cc463294c,0x82c15f8fc7ebf4c463214e]
def raw20SixJobs2 : List ℕ := [0xa62f53c9e150a89a4d214f,0x1349a4d0d81,0xe472390d82,0x10aa10e871184,0x1148b0987,0x1148b0988,0x140a08040118a,0x10483098d,0xe673098e,0x5eaf53c9e150a89a4d2190,0x4120d04831191,0xea760993,0xea760994,0xea760996,0x1188c0997,0x582c0000000000381c763c2999,0x763c00000763c199a,0x763c099c,0x7239099d,0x63ccda6d311c3,0x18f0c09c4,0x8020341b11c9,0x8020341b11ca,0xcc72390dcf,0xcc46230dd0,0x67b419ed011d2,0x1c6e409d5]
def raw20SixJobs3 : List ℕ := [0x1c6e409d6,0x1188c09d8,0xe07109db,0xe07109dc,0x723909de,0xe07109df,0x28f4809e1,0x1cce609e4,0xd06809e5,0x3fa010200001fd008121e7,0x1cce6730dea,0x8c46230deb,0x299565b2e1211,0x1209048241212,0x68341a3fcd0681a17,0x68341a3fc381c1a18,0x27c46230e1d,0x27c1a0d0e1e,0x225190a20,0x1cad70a23,0xd0680a26,0x60464325a2d11a29,0x46231188c46231a2c,0x6041209048241a2d,0x501c0100acdcad71e32,0x70380100acc381c1e33]
def raw20SixJobs4 : List ℕ := [0x2048642651290140c0302008044356ab15caf4638,0xd048341a0d068341a0d068341a43068341a0d4639,0xa8542a151bcde6f8230584c32e5f,0xa8542a151bcde6f8230584c32e60,0x2ed76bba7cf8381c1e65,0x6836040d068341a0d226b,0xc08241209048241e6e,0x381c0e070381c582c002015850c393f3a74]
def raw20SixJobs5 : List ℕ := [0x2b158ac562c160341a0d068341a0d06960b00d068341a0d06961ba0d068341a0d767a,0x2962b158b0581109150ac05030140c585900c0803022894524934950c866a7b,0x28140a0502f97c03024844ebea84290c863ead]
def raw20SixJobs6 : List ℕ := [0x14d7f3fa03012d168b45a2d168221258ac4f279653280a060281962b2a22c8f279018100604512884f239147e1109a6bc]
def raw20SixJobs7 : List ℕ := [0x0]
def raw20SixJobs8 : List ℕ := [0x207]
def raw20SixJobs9 : List ℕ := [0xe07289481e0f000000e070b85d9cce1008004090c84ca2526999]
def raw20SixJobs10 : List ℕ := [0x874541e0f0381c2c160783c00000381c04090c84ca252699d,0xe070984c1e0f000000e07108b81408028180a060a838140a018100604010080401009a8e8601717cc864a9db]
def raw20SixJobs11 : List ℕ := [0x108b81408028180a060a838140a018100604010080401009a8e8601717e6b3879dc,0x223180783c0e070b0581e0f000000e07108b81408028180a060a838140a018100604010080401009a8e8601717d7ebfc1de]
def raw20SixJobs12 : List ℕ := [0x351a80f078401009048501c140702412092100402014e109bedf5de1,0x36db6dc6e03c1e0a05028140f07b69b4150a8401009048501c140702412092100402014e10a83428de4,0x70384c260f078000007038140c0302008044332190c86465ea]
def raw20SixJobs13 : List ℕ := [0x140c03020080443128944a253deb]
def raw20SixJobs14 : List ℕ := [0x221101d0f3e1f010040401030180501c14070c060304780402017523d22916e32]
def raw20SixJobs15 : List ℕ := [0x42e6f390c00,0x2704b0,0x2704fe,0x2704bf,0x270501,0x104b6,0x10504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xfa7d0943,0x280e0945,0x130980946,0x280e0948,0x280e0949,0xa06094b,0x9c4e094c,0xa06094e,0xa06094f,0x20080951,0x20080954,0x20080955,0x4332095a,0x4330095b,0xa8560981,0xa8560982,0xfa7d0984,0x1f6fb0987,0x12e970988,0xee78098a,0x2212098d,0x743a098e,0x22120990,0xb85c0991,0x130980993,0x80400994,0x3a1e0996,0x3a1e0997,0x9c4e0999,0xa655099c,0xa655099d,0x341b09a2,0x341b09a3,0xb85c09c3,0x2e1709c4,0x1f4fa09c9,0x884409ca,0xba5e09cf]
def raw20SixJobs16 : List ℕ := [0x402009d0,0xb85c09d2,0x12e9709d5,0x502809d6,0x2934a09d8,0x743a09db,0x9e5009dc,0x9e5009de,0x2e1709df,0x804009e1,0x1c2e209e4,0x1c2e209e5,0x743a09ea,0x402009eb,0x2e170a11,0xe070a12,0x88440a17,0x1e0f0a18,0x40200a1d,0x108840a1e,0x2e170a20,0x50280a23,0x88440a26,0x2271a0a29,0x40200a2c,0xe070a2d,0x50280a32,0x1e0f0a33,0x1c0e070e5f,0xe60,0x3c1e0f0e65,0x47908840e6b,0x1c0e070e6e,0x5001e0f0e74,0x436291b0e7a,0xe7b,0xead,0xebc]
def raw20SixJobs17 : List ℕ := [0xa2520800,0x130415,0x19043c,0x90442,0x20448,0x2e1709c4,0xe070a12,0x884409ca,0x1e0f0a18,0x402009d0,0x5a2d0a1e,0x2e1709df,0x502809d6,0x140a09e5,0x21f1609dc,0x402009eb,0xe070a2d,0xe070a5f,0xa60,0x1e0f0a65,0xc2610a6b,0xe070a6e,0xae570a74,0x221170a7a,0xa7b,0xaad,0xabc]
def raw20SixJobs18 : List ℕ := [0x4a250800,0xc504b0,0x2504fe,0xc604bf,0x250501,0x104b6,0x690504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xf87c0943,0x1349a0945,0x82410946,0x280e0948,0x280e0949,0xa06094b,0x984c094c,0xa06094e,0xa06094f,0xd2690951,0x20080954,0x20080955,0x4225095a,0x2c16095b,0x7a3d0981,0xf87c0984,0x132990987,0xee78098a,0x2212098d,0x22120990,0x82410993,0x3a1e0996,0x984c0999,0x2c16099c,0x341b09a2,0xa13,0xa3a]
def raw20SixJobs19 : List ℕ := [0xb2590800,0xc504b0,0x2704fe,0xc604bf,0x270501,0x104b6,0x690504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xf47a0943,0x1349a0945,0x82410946,0x280e0948,0x280e0949,0xa06094b,0x944a094c,0xa06094e,0xa06094f,0xd2690951,0x20080954,0x20080955,0x42ab095a,0x2c16095b,0x7a3d0981,0xf47a0984,0x132990987,0xee78098a,0x2212098d,0x22120990,0x82410993,0x3a1e0996,0x944a0999,0x2c16099c,0x341b09a2]
def raw20SixJobs20 : List ℕ := [0x122910800,0x9b04b0,0x2f04fe,0xf704bf,0x6d0501,0x104b6,0x10504,0x104c5,0x10507,0xd804bc,0x9b04cb,0x32050d,0x6432093f,0x140a0940,0xda6d0942,0x280e0945,0x280e0946,0x280e0948,0x280e0949,0x5e2f094b,0x6432094e,0x2a15094f,0x20080951,0x20080954,0x20080955,0x5e2f095a,0x140a095b,0x2a150981,0x1f2f90987,0xee78098a,0x140a098d,0x2a150990,0x3a1e0993,0x3a1e0996,0x140a099c,0x341b09a2,0x110880a13]
def raw20SixJobs21 : List ℕ := [0x26d340800,0xcc04b0,0x2604fe,0xcd04bf,0x7e0501,0x8e04b6,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x52290945,0x13a0e0948,0xa06094b,0xa06094e,0xa06094f,0x52080954,0x12080955,0x4c26095a,0x2613095b,0x32190981,0x12090987,0x2212098d,0x22120990,0x12090996,0x2613099c,0xa13]
def raw20SixJobs22 : List ℕ := [0x4a250800,0x2504b0,0x2604fe,0x2504bf,0x7e0501,0x8e04b6,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x52290945,0x13a0e0948,0xa06094b,0xa06094e,0xa06094f,0x52080954,0x12080955,0x4c26095a,0x2613095b,0x32190981,0x12090987,0x2212098d,0x22120990,0x12090996,0x2613099c,0xa13,0xa3a]
def raw20SixJobs23 : List ℕ := [0xb2590800,0x12704b0,0xa904fe,0x12804bf,0x11c0501,0x104b6,0x8d0504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xf67b0943,0x174ba0945,0xae570946,0x280e0948,0x280e0949,0xa06094b,0x964b094c,0xa06094e,0xa06094f,0x11a8d0951,0x20080954,0x20080955,0x152a9095a,0xc261095b,0x188c40981,0x5a2d0982,0xf67b0984,0x172b90987,0x140a0988,0xee78098a,0x2212098d,0x7038098e,0x22120990,0xb65b0991,0xae570993,0x3a1e0996,0x3a1e0997,0x964b0999,0xc261099c,0x5a2d099d,0x341b09a2,0x341b09a3,0xb65b09c3,0x2a1509c9,0xba5e09cf,0xb65b09d2,0x140a09d5,0x2a1509d8]
def raw20SixJobs24 : List ℕ := [0x703809db,0x9e5009de,0x140a09e4,0x703809ea]
def raw20SixJobs25 : List ℕ := [0xb2590800,0x12b04b0,0x12904fe,0x12c04bf,0x12a0501,0xd904b6,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xd66b0945,0x1d60e0948,0xa06094b,0xa06094e,0xa06094f,0xd6080954,0x62080955,0x42ab095a,0x42ab095b,0xa8560981,0xa8560982,0x62310987,0x2212098d,0x22120990,0x62310996,0xa655099c,0xa655099d,0xba5e09cf,0x9e5009de]
def raw20SixJobs26 : List ℕ := [0x2063f08b0,0xdc3f08fe,0x1982c16185e0cc663f20bf,0x6a462291c6e491901,0xe53b093f,0xe4aa0940,0x1a8d48c46229148e471b8dc92493142,0x20d060943,0xcc670945,0xcc670946,0xcc670948,0x371b8c463114b,0x158b0c463114c,0xc463094e,0x9048094f,0x12090480d81,0xd86c360d82,0x83c1d0e871184,0x1148b0987,0x1148b0988,0x154aa098d,0x10483098e,0x90480990,0xea760993,0xea760994,0x1acd60996,0x160b0763c1199,0x1d8f0763c119a,0x763c099c,0x6c36099d,0xcc6c360dcf]
def raw20SixJobs27 : List ℕ := [0xcc44220dd0,0x1128909d5,0xca6509d6,0xe07109db,0xe07109dc,0x6c3609de,0x1ecf609e1,0x1128909e4,0x160b059fd008119e7,0x1fd00810dea,0x8844220deb,0x27c44220e1d,0x27c180c0e1e,0xcad50a23,0x60464325a4d21a29,0x44221108844221a2c,0x194ca0100acccad51e32,0x2048642651290140c0302008044356ab15caf4638,0xc04830180c06030180c06030184306030180c4639]
def raw20SixJobs28 : List ℕ := [0x6032040c06030180c226b,0x2b158ac562c16030180c06030180c06160b00c06030180c06161ba0c06030180c767a]
def raw20SixJobs29 : List ℕ := [0xf87c04090c84ca2522199,0x3e1f0f87c04090c84d96cb299c,0x4090c84c7c3e199d,0x108b81408028180a060a838140a018100604010080401009a8e8601717d80c071db,0x108b81408028180a060a838140a018100604010080401009a8e8601717d0a8571dc]
def raw20SixJobs30 : List ℕ := [0x1f0f81408028180a060a838140a018100604010080401009a87c601f17c7c3e71de,0x401009048501cf27902412092100402014e109bcde4de1,0x401009048501cf37982412092100402014e109d2e94de4,0x140c0302008044356ab15caf2dea,0x140c030200804430c06030182deb]
def raw20SixJobs31 : List ℕ := [0x984c12090884822120482432190984c4c26048205208028180a06028193a0e148a4060401810060401008040100a38fccd133310a85c229,0x984c12090884822120482432190984c4c26048205208028180a06028193a0e148a4060401810060401008040100a38fc18130603018c22c]
def raw20SixJobs32 : List ℕ := [0x1d0f3b1d810040401030180501ced768c060304780402017523d20906632]
def raw20SixJobs33 : List ℕ := [0x4827b3c0c00,0x2704b0,0x2704fe,0x2704bf,0x270501,0x104b6,0xb80504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x14ea70943,0x1eaf50945,0x12c960946,0x280e0948,0xa06094b,0x9249094c,0xa06094e,0xa06094f,0x170b80951,0x20080954,0x20080955,0x42a8095a,0x42a8095b,0xa8560981,0xa8560982,0x14ea70984,0x142a10985,0x1e8f40987,0xd86c0988,0x2212098d,0x6e37098e,0x22120990,0x12c960993,0x3a1e0996,0x92490999,0xa655099c,0xa655099d,0x341b09a2,0x341b09a3,0x142a109c6,0xba5e09cf,0x3e1f09d0,0xd86c09d5,0x6e3709db,0x9e5009de,0xd86c09e4,0x6e3709ea,0x3e1f09eb]
def raw20SixJobs34 : List ℕ := [0x3e1f0a1d,0x3e1f0a2c]
def raw20SixJobs35 : List ℕ := [0x30180800,0x1804b0,0x1804fe,0x1804bf,0x180501,0x104b6,0xb70504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x14aa50943,0x1e2f10945,0x12a950946,0x280e0948,0xa06094b,0x8e47094c,0xa06094e,0xa06094f,0x16eb70951,0x20080954,0x20080955,0x3018095a,0x2c16095b,0x7a3d0981,0x14aa50984,0x1e0f00987,0x2212098d,0x22120990,0x12a950993,0x3a1e0996,0x8e470999,0x2c16099c,0x341b09a2]
def raw20SixJobs36 : List ℕ := [0x160b0800,0xb04b0,0xb04fe,0xb04bf,0xb0501,0x104b6,0xb40504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x148a40943,0x1d0e80945,0x124920946,0x280e0948,0xa06094b,0x8a45094c,0xa06094e,0xa06094f,0x168b40951,0x20080954,0x20080955,0x160b095a,0x2c16095b,0x7a3d0981,0x148a40984,0x1cee70987,0x2212098d,0x22120990,0x124920993,0x3a1e0996,0x8a450999,0x2c16099c,0x341b09a2]
def raw20SixJobs37 : List ℕ := [0x120900800,0x9b04b0,0x2f04fe,0xf704bf,0x6d0501,0x104b6,0xb60504,0x104c5,0x10507,0xd804bc,0x9b04cb,0x32050d,0x6432093f,0x140a0940,0xda6d0942,0x1deef0945,0x128940946,0x280e0948,0x5e2f094b,0x6432094e,0x2a15094f,0x16cb60951,0x20080954,0x20080955,0x5e2f095a,0x140a095b,0x2a150981,0x1dcee0987,0x140a098d,0x2a150990,0x128940993,0x3a1e0996,0x140a099c,0x341b09a2]
def raw20SixJobs38 : List ℕ := [0x160b0800,0xb04b0,0xb04fe,0xb04bf,0xb0501,0x104b6,0xe00504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x14ca60943,0x28cba0945,0x16ab50946,0x280e0948,0xa06094b,0x8c46094c,0xa06094e,0xa06094f,0x1c08d0951,0x20080954,0x20080955,0x160b095a,0x160b095b,0x160b0981,0x5a2d0982,0x14ca60984,0x28ab90987,0x126930988,0x2212098d,0x6a35098e,0x22120990,0x16a570993,0x3a1e0996,0x8c460999,0x160b099c,0x5a2d099d,0x341b09a2,0x341b09a3,0xba5e09cf,0x1260a09d5,0x6a3509db,0x9e5009de,0x1260a09e4,0x6a3509ea]
def raw20SixJobs39 : List ℕ := [0x160b0800,0xb04b0,0xb04fe,0xb04bf,0xb0501,0xd904b6,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xd66b0945,0x1d60e0948,0xa06094b,0xa06094e,0xa06094f,0xd6080954,0x62080955,0x160b095a,0x160b095b,0x160b0981,0x160b0982,0x62310987,0x2212098d,0x22120990,0x62310996,0x160b099c,0x160b099d,0xba5e09cf,0x9e5009de]
def raw20ChunkNode4074 : AssignmentTree 48 := raw20SixContext4074.node (raw20SixJobs39.map raw20SixContext4074.tree)
def raw20ChunkNode4073 : AssignmentTree 48 := raw20SixContext4073.node [raw20ChunkNode4074]
def raw20ChunkNode3936 : AssignmentTree 48 := raw20SixContext3936.node (raw20SixJobs38.map raw20SixContext3936.tree)
def raw20ChunkNode3935 : AssignmentTree 48 := raw20SixContext3935.node [raw20ChunkNode3936]
def raw20ChunkNode3642 : AssignmentTree 48 := raw20SixContext3642.node (raw20SixJobs37.map raw20SixContext3642.tree)
def raw20ChunkNode3641 : AssignmentTree 48 := raw20SixContext3641.node [raw20ChunkNode3642]
def raw20ChunkNode3537 : AssignmentTree 48 := raw20SixContext3537.node (raw20SixJobs36.map raw20SixContext3537.tree)
def raw20ChunkNode3536 : AssignmentTree 48 := raw20SixContext3536.node [raw20ChunkNode3537]
def raw20ChunkNode3432 : AssignmentTree 48 := raw20SixContext3432.node (raw20SixJobs35.map raw20SixContext3432.tree)
def raw20ChunkNode3431 : AssignmentTree 48 := raw20SixContext3431.node [raw20ChunkNode3432]
def raw20ChunkNode2970 : AssignmentTree 48 := raw20SixContext2970.node ((raw20SixJobs33.map raw20SixContext2970.tree)++(raw20SixJobs34.map raw20SixContext2970.tree))
def raw20ChunkNode2969 : AssignmentTree 48 := raw20SixContext2969.node [raw20ChunkNode2970]
def raw20ChunkNode2968 : AssignmentTree 48 := raw20SixContext2968.node ((([raw20ChunkNode2969]++(raw20SixJobs29.map raw20SixContext2968.tree))++((raw20SixJobs30.map raw20SixContext2968.tree)++([raw20ChunkNode3431]++[raw20ChunkNode3536])))++(([raw20ChunkNode3641]++(raw20SixJobs31.map raw20SixContext2968.tree))++((raw20SixJobs32.map raw20SixContext2968.tree)++([raw20ChunkNode3935]++[raw20ChunkNode4073]))))
def raw20ChunkNode2967 : AssignmentTree 48 := raw20SixContext2967.node [raw20ChunkNode2968]
def raw20ChunkNode2966 : AssignmentTree 48 := raw20SixContext2966.node (([raw20ChunkNode2967]++(raw20SixJobs26.map raw20SixContext2966.tree))++((raw20SixJobs27.map raw20SixContext2966.tree)++(raw20SixJobs28.map raw20SixContext2966.tree)))
def raw20ChunkNode1538 : AssignmentTree 48 := raw20SixContext1538.node (raw20SixJobs25.map raw20SixContext1538.tree)
def raw20ChunkNode1537 : AssignmentTree 48 := raw20SixContext1537.node [raw20ChunkNode1538]
def raw20ChunkNode1376 : AssignmentTree 48 := raw20SixContext1376.node ((raw20SixJobs23.map raw20SixContext1376.tree)++(raw20SixJobs24.map raw20SixContext1376.tree))
def raw20ChunkNode1375 : AssignmentTree 48 := raw20SixContext1375.node [raw20ChunkNode1376]
def raw20ChunkNode1245 : AssignmentTree 48 := raw20SixContext1245.node (raw20SixJobs22.map raw20SixContext1245.tree)
def raw20ChunkNode1244 : AssignmentTree 48 := raw20SixContext1244.node [raw20ChunkNode1245]
def raw20ChunkNode1163 : AssignmentTree 48 := raw20SixContext1163.node (raw20SixJobs21.map raw20SixContext1163.tree)
def raw20ChunkNode1162 : AssignmentTree 48 := raw20SixContext1162.node [raw20ChunkNode1163]
def raw20ChunkNode1061 : AssignmentTree 48 := raw20SixContext1061.node (raw20SixJobs20.map raw20SixContext1061.tree)
def raw20ChunkNode1060 : AssignmentTree 48 := raw20SixContext1060.node [raw20ChunkNode1061]
def raw20ChunkNode950 : AssignmentTree 48 := raw20SixContext950.node (raw20SixJobs19.map raw20SixContext950.tree)
def raw20ChunkNode949 : AssignmentTree 48 := raw20SixContext949.node [raw20ChunkNode950]
def raw20ChunkNode833 : AssignmentTree 48 := raw20SixContext833.node (raw20SixJobs18.map raw20SixContext833.tree)
def raw20ChunkNode832 : AssignmentTree 48 := raw20SixContext832.node [raw20ChunkNode833]
def raw20ChunkNode343 : AssignmentTree 48 := raw20SixContext343.node (raw20SixJobs17.map raw20SixContext343.tree)
def raw20ChunkNode342 : AssignmentTree 48 := raw20SixContext342.node [raw20ChunkNode343]
def raw20ChunkNode25 : AssignmentTree 48 := raw20SixContext25.node ((raw20SixJobs15.map raw20SixContext25.tree)++(raw20SixJobs16.map raw20SixContext25.tree))
def raw20ChunkNode24 : AssignmentTree 48 := raw20SixContext24.node [raw20ChunkNode25]
def raw20ChunkNode23 : AssignmentTree 48 := raw20SixContext23.node ((([raw20ChunkNode24]++((raw20SixJobs9.map raw20SixContext23.tree)++[raw20ChunkNode342]))++(((raw20SixJobs10.map raw20SixContext23.tree)++(raw20SixJobs11.map raw20SixContext23.tree))++((raw20SixJobs12.map raw20SixContext23.tree)++(raw20SixJobs13.map raw20SixContext23.tree))))++((([raw20ChunkNode832]++[raw20ChunkNode949])++([raw20ChunkNode1060]++[raw20ChunkNode1162]))++(([raw20ChunkNode1244]++(raw20SixJobs14.map raw20SixContext23.tree))++([raw20ChunkNode1375]++[raw20ChunkNode1537]))))
def raw20ChunkNode2 : AssignmentTree 48 := raw20SixContext2.node ((raw20SixJobs7.map raw20SixContext2.tree)++([raw20ChunkNode23]++(raw20SixJobs8.map raw20SixContext2.tree)))
def raw20ChunkNode1 : AssignmentTree 48 := raw20SixContext1.node (([raw20ChunkNode2]++((raw20SixJobs1.map raw20SixContext1.tree)++(raw20SixJobs2.map raw20SixContext1.tree)))++(((raw20SixJobs3.map raw20SixContext1.tree)++(raw20SixJobs4.map raw20SixContext1.tree))++((raw20SixJobs5.map raw20SixContext1.tree)++(raw20SixJobs6.map raw20SixContext1.tree))))
def raw20ChunkNode0 : AssignmentTree 48 := raw20SixContext0.node ([raw20ChunkNode1]++([raw20ChunkNode2966]++(raw20SixJobs0.map raw20SixContext0.tree)))
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw20_chunk_root_eq : raw20ChunkNode0.assignment=raw20ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw20_chunk_children_0 : raw20SixContext0.c raw20ChunkNode0.children=true := by decide +kernel
theorem raw20_chunk_children_1 : raw20SixContext1.c raw20ChunkNode1.children=true := by decide +kernel
theorem raw20_chunk_children_2 : raw20SixContext2.c raw20ChunkNode2.children=true := by decide +kernel
theorem raw20_chunk_children_23 : raw20SixContext23.c raw20ChunkNode23.children=true := by decide +kernel
theorem raw20_chunk_children_24 : raw20SixContext24.c raw20ChunkNode24.children=true := by decide +kernel
theorem raw20_chunk_children_25 : raw20SixContext25.c raw20ChunkNode25.children=true := by decide +kernel
theorem raw20_chunk_children_342 : raw20SixContext342.c raw20ChunkNode342.children=true := by decide +kernel
theorem raw20_chunk_children_343 : raw20SixContext343.c raw20ChunkNode343.children=true := by decide +kernel
theorem raw20_chunk_children_832 : raw20SixContext832.c raw20ChunkNode832.children=true := by decide +kernel
theorem raw20_chunk_children_833 : raw20SixContext833.c raw20ChunkNode833.children=true := by decide +kernel
theorem raw20_chunk_children_949 : raw20SixContext949.c raw20ChunkNode949.children=true := by decide +kernel
theorem raw20_chunk_children_950 : raw20SixContext950.c raw20ChunkNode950.children=true := by decide +kernel
theorem raw20_chunk_children_1060 : raw20SixContext1060.c raw20ChunkNode1060.children=true := by decide +kernel
theorem raw20_chunk_children_1061 : raw20SixContext1061.c raw20ChunkNode1061.children=true := by decide +kernel
theorem raw20_chunk_children_1162 : raw20SixContext1162.c raw20ChunkNode1162.children=true := by decide +kernel
theorem raw20_chunk_children_1163 : raw20SixContext1163.c raw20ChunkNode1163.children=true := by decide +kernel
theorem raw20_chunk_children_1244 : raw20SixContext1244.c raw20ChunkNode1244.children=true := by decide +kernel
theorem raw20_chunk_children_1245 : raw20SixContext1245.c raw20ChunkNode1245.children=true := by decide +kernel
theorem raw20_chunk_children_1375 : raw20SixContext1375.c raw20ChunkNode1375.children=true := by decide +kernel
theorem raw20_chunk_children_1376 : raw20SixContext1376.c raw20ChunkNode1376.children=true := by decide +kernel
theorem raw20_chunk_children_1537 : raw20SixContext1537.c raw20ChunkNode1537.children=true := by decide +kernel
theorem raw20_chunk_children_1538 : raw20SixContext1538.c raw20ChunkNode1538.children=true := by decide +kernel
theorem raw20_chunk_children_2966 : raw20SixContext2966.c raw20ChunkNode2966.children=true := by decide +kernel
theorem raw20_chunk_children_2967 : raw20SixContext2967.c raw20ChunkNode2967.children=true := by decide +kernel
theorem raw20_chunk_children_2968 : raw20SixContext2968.c raw20ChunkNode2968.children=true := by decide +kernel
theorem raw20_chunk_children_2969 : raw20SixContext2969.c raw20ChunkNode2969.children=true := by decide +kernel
theorem raw20_chunk_children_2970 : raw20SixContext2970.c raw20ChunkNode2970.children=true := by decide +kernel
theorem raw20_chunk_children_3431 : raw20SixContext3431.c raw20ChunkNode3431.children=true := by decide +kernel
theorem raw20_chunk_children_3432 : raw20SixContext3432.c raw20ChunkNode3432.children=true := by decide +kernel
theorem raw20_chunk_children_3536 : raw20SixContext3536.c raw20ChunkNode3536.children=true := by decide +kernel
theorem raw20_chunk_children_3537 : raw20SixContext3537.c raw20ChunkNode3537.children=true := by decide +kernel
theorem raw20_chunk_children_3641 : raw20SixContext3641.c raw20ChunkNode3641.children=true := by decide +kernel
theorem raw20_chunk_children_3642 : raw20SixContext3642.c raw20ChunkNode3642.children=true := by decide +kernel
theorem raw20_chunk_children_3935 : raw20SixContext3935.c raw20ChunkNode3935.children=true := by decide +kernel
theorem raw20_chunk_children_3936 : raw20SixContext3936.c raw20ChunkNode3936.children=true := by decide +kernel
theorem raw20_chunk_children_4073 : raw20SixContext4073.c raw20ChunkNode4073.children=true := by decide +kernel
theorem raw20_chunk_children_4074 : raw20SixContext4074.c raw20ChunkNode4074.children=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw20_six_checked_0 : raw20SixContext0.check raw20SixJobs0=true := by decide +kernel
theorem raw20_six_checked_1 : raw20SixContext1.check raw20SixJobs1=true := by decide +kernel
theorem raw20_six_checked_2 : raw20SixContext1.check raw20SixJobs2=true := by decide +kernel
theorem raw20_six_checked_3 : raw20SixContext1.check raw20SixJobs3=true := by decide +kernel
theorem raw20_six_checked_4 : raw20SixContext1.check raw20SixJobs4=true := by decide +kernel
theorem raw20_six_checked_5 : raw20SixContext1.check raw20SixJobs5=true := by decide +kernel
theorem raw20_six_checked_6 : raw20SixContext1.check raw20SixJobs6=true := by decide +kernel
theorem raw20_six_checked_7 : raw20SixContext2.check raw20SixJobs7=true := by decide +kernel
theorem raw20_six_checked_8 : raw20SixContext2.check raw20SixJobs8=true := by decide +kernel
theorem raw20_six_checked_9 : raw20SixContext23.check raw20SixJobs9=true := by decide +kernel
theorem raw20_six_checked_10 : raw20SixContext23.check raw20SixJobs10=true := by decide +kernel
theorem raw20_six_checked_11 : raw20SixContext23.check raw20SixJobs11=true := by decide +kernel
theorem raw20_six_checked_12 : raw20SixContext23.check raw20SixJobs12=true := by decide +kernel
theorem raw20_six_checked_13 : raw20SixContext23.check raw20SixJobs13=true := by decide +kernel
theorem raw20_six_checked_14 : raw20SixContext23.check raw20SixJobs14=true := by decide +kernel
theorem raw20_six_checked_15 : raw20SixContext25.check raw20SixJobs15=true := by decide +kernel
theorem raw20_six_checked_16 : raw20SixContext25.check raw20SixJobs16=true := by decide +kernel
theorem raw20_six_checked_17 : raw20SixContext343.check raw20SixJobs17=true := by decide +kernel
theorem raw20_six_checked_18 : raw20SixContext833.check raw20SixJobs18=true := by decide +kernel
theorem raw20_six_checked_19 : raw20SixContext950.check raw20SixJobs19=true := by decide +kernel
theorem raw20_six_checked_20 : raw20SixContext1061.check raw20SixJobs20=true := by decide +kernel
theorem raw20_six_checked_21 : raw20SixContext1163.check raw20SixJobs21=true := by decide +kernel
theorem raw20_six_checked_22 : raw20SixContext1245.check raw20SixJobs22=true := by decide +kernel
theorem raw20_six_checked_23 : raw20SixContext1376.check raw20SixJobs23=true := by decide +kernel
theorem raw20_six_checked_24 : raw20SixContext1376.check raw20SixJobs24=true := by decide +kernel
theorem raw20_six_checked_25 : raw20SixContext1538.check raw20SixJobs25=true := by decide +kernel
theorem raw20_six_checked_26 : raw20SixContext2966.check raw20SixJobs26=true := by decide +kernel
theorem raw20_six_checked_27 : raw20SixContext2966.check raw20SixJobs27=true := by decide +kernel
theorem raw20_six_checked_28 : raw20SixContext2966.check raw20SixJobs28=true := by decide +kernel
theorem raw20_six_checked_29 : raw20SixContext2968.check raw20SixJobs29=true := by decide +kernel
theorem raw20_six_checked_30 : raw20SixContext2968.check raw20SixJobs30=true := by decide +kernel
theorem raw20_six_checked_31 : raw20SixContext2968.check raw20SixJobs31=true := by decide +kernel
theorem raw20_six_checked_32 : raw20SixContext2968.check raw20SixJobs32=true := by decide +kernel
theorem raw20_six_checked_33 : raw20SixContext2970.check raw20SixJobs33=true := by decide +kernel
theorem raw20_six_checked_34 : raw20SixContext2970.check raw20SixJobs34=true := by decide +kernel
theorem raw20_six_checked_35 : raw20SixContext3432.check raw20SixJobs35=true := by decide +kernel
theorem raw20_six_checked_36 : raw20SixContext3537.check raw20SixJobs36=true := by decide +kernel
theorem raw20_six_checked_37 : raw20SixContext3642.check raw20SixJobs37=true := by decide +kernel
theorem raw20_six_checked_38 : raw20SixContext3936.check raw20SixJobs38=true := by decide +kernel
theorem raw20_six_checked_39 : raw20SixContext4074.check raw20SixJobs39=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw20_chunk_evidence_4074 : raw20SixContext4074.E raw20ChunkNode4074 :=
  PatternContext.step (ctx:=raw20SixContext4074) raw20_chunk_children_4074 (PatternContext.evidence raw20_six_checked_39)
theorem raw20_chunk_evidence_4073 : raw20SixContext4073.E raw20ChunkNode4073 :=
  PatternContext.step (ctx:=raw20SixContext4073) raw20_chunk_children_4073 (refinementEvidence_singleton raw20_chunk_evidence_4074)
theorem raw20_chunk_evidence_3936 : raw20SixContext3936.E raw20ChunkNode3936 :=
  PatternContext.step (ctx:=raw20SixContext3936) raw20_chunk_children_3936 (PatternContext.evidence raw20_six_checked_38)
theorem raw20_chunk_evidence_3935 : raw20SixContext3935.E raw20ChunkNode3935 :=
  PatternContext.step (ctx:=raw20SixContext3935) raw20_chunk_children_3935 (refinementEvidence_singleton raw20_chunk_evidence_3936)
theorem raw20_chunk_evidence_3642 : raw20SixContext3642.E raw20ChunkNode3642 :=
  PatternContext.step (ctx:=raw20SixContext3642) raw20_chunk_children_3642 (PatternContext.evidence raw20_six_checked_37)
theorem raw20_chunk_evidence_3641 : raw20SixContext3641.E raw20ChunkNode3641 :=
  PatternContext.step (ctx:=raw20SixContext3641) raw20_chunk_children_3641 (refinementEvidence_singleton raw20_chunk_evidence_3642)
theorem raw20_chunk_evidence_3537 : raw20SixContext3537.E raw20ChunkNode3537 :=
  PatternContext.step (ctx:=raw20SixContext3537) raw20_chunk_children_3537 (PatternContext.evidence raw20_six_checked_36)
theorem raw20_chunk_evidence_3536 : raw20SixContext3536.E raw20ChunkNode3536 :=
  PatternContext.step (ctx:=raw20SixContext3536) raw20_chunk_children_3536 (refinementEvidence_singleton raw20_chunk_evidence_3537)
theorem raw20_chunk_evidence_3432 : raw20SixContext3432.E raw20ChunkNode3432 :=
  PatternContext.step (ctx:=raw20SixContext3432) raw20_chunk_children_3432 (PatternContext.evidence raw20_six_checked_35)
theorem raw20_chunk_evidence_3431 : raw20SixContext3431.E raw20ChunkNode3431 :=
  PatternContext.step (ctx:=raw20SixContext3431) raw20_chunk_children_3431 (refinementEvidence_singleton raw20_chunk_evidence_3432)
theorem raw20_chunk_evidence_2970 : raw20SixContext2970.E raw20ChunkNode2970 :=
  PatternContext.step (ctx:=raw20SixContext2970) raw20_chunk_children_2970 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_33) (PatternContext.evidence raw20_six_checked_34))
theorem raw20_chunk_evidence_2969 : raw20SixContext2969.E raw20ChunkNode2969 :=
  PatternContext.step (ctx:=raw20SixContext2969) raw20_chunk_children_2969 (refinementEvidence_singleton raw20_chunk_evidence_2970)
theorem raw20_chunk_evidence_2968 : raw20SixContext2968.E raw20ChunkNode2968 :=
  PatternContext.step (ctx:=raw20SixContext2968) raw20_chunk_children_2968 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2969) (PatternContext.evidence raw20_six_checked_29)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_30) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3431) (refinementEvidence_singleton raw20_chunk_evidence_3536)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3641) (PatternContext.evidence raw20_six_checked_31)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_32) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3935) (refinementEvidence_singleton raw20_chunk_evidence_4073)))))
theorem raw20_chunk_evidence_2967 : raw20SixContext2967.E raw20ChunkNode2967 :=
  PatternContext.step (ctx:=raw20SixContext2967) raw20_chunk_children_2967 (refinementEvidence_singleton raw20_chunk_evidence_2968)
theorem raw20_chunk_evidence_2966 : raw20SixContext2966.E raw20ChunkNode2966 :=
  PatternContext.step (ctx:=raw20SixContext2966) raw20_chunk_children_2966 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2967) (PatternContext.evidence raw20_six_checked_26)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_27) (PatternContext.evidence raw20_six_checked_28)))
theorem raw20_chunk_evidence_1538 : raw20SixContext1538.E raw20ChunkNode1538 :=
  PatternContext.step (ctx:=raw20SixContext1538) raw20_chunk_children_1538 (PatternContext.evidence raw20_six_checked_25)
theorem raw20_chunk_evidence_1537 : raw20SixContext1537.E raw20ChunkNode1537 :=
  PatternContext.step (ctx:=raw20SixContext1537) raw20_chunk_children_1537 (refinementEvidence_singleton raw20_chunk_evidence_1538)
theorem raw20_chunk_evidence_1376 : raw20SixContext1376.E raw20ChunkNode1376 :=
  PatternContext.step (ctx:=raw20SixContext1376) raw20_chunk_children_1376 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_23) (PatternContext.evidence raw20_six_checked_24))
theorem raw20_chunk_evidence_1375 : raw20SixContext1375.E raw20ChunkNode1375 :=
  PatternContext.step (ctx:=raw20SixContext1375) raw20_chunk_children_1375 (refinementEvidence_singleton raw20_chunk_evidence_1376)
theorem raw20_chunk_evidence_1245 : raw20SixContext1245.E raw20ChunkNode1245 :=
  PatternContext.step (ctx:=raw20SixContext1245) raw20_chunk_children_1245 (PatternContext.evidence raw20_six_checked_22)
theorem raw20_chunk_evidence_1244 : raw20SixContext1244.E raw20ChunkNode1244 :=
  PatternContext.step (ctx:=raw20SixContext1244) raw20_chunk_children_1244 (refinementEvidence_singleton raw20_chunk_evidence_1245)
theorem raw20_chunk_evidence_1163 : raw20SixContext1163.E raw20ChunkNode1163 :=
  PatternContext.step (ctx:=raw20SixContext1163) raw20_chunk_children_1163 (PatternContext.evidence raw20_six_checked_21)
theorem raw20_chunk_evidence_1162 : raw20SixContext1162.E raw20ChunkNode1162 :=
  PatternContext.step (ctx:=raw20SixContext1162) raw20_chunk_children_1162 (refinementEvidence_singleton raw20_chunk_evidence_1163)
theorem raw20_chunk_evidence_1061 : raw20SixContext1061.E raw20ChunkNode1061 :=
  PatternContext.step (ctx:=raw20SixContext1061) raw20_chunk_children_1061 (PatternContext.evidence raw20_six_checked_20)
theorem raw20_chunk_evidence_1060 : raw20SixContext1060.E raw20ChunkNode1060 :=
  PatternContext.step (ctx:=raw20SixContext1060) raw20_chunk_children_1060 (refinementEvidence_singleton raw20_chunk_evidence_1061)
theorem raw20_chunk_evidence_950 : raw20SixContext950.E raw20ChunkNode950 :=
  PatternContext.step (ctx:=raw20SixContext950) raw20_chunk_children_950 (PatternContext.evidence raw20_six_checked_19)
theorem raw20_chunk_evidence_949 : raw20SixContext949.E raw20ChunkNode949 :=
  PatternContext.step (ctx:=raw20SixContext949) raw20_chunk_children_949 (refinementEvidence_singleton raw20_chunk_evidence_950)
theorem raw20_chunk_evidence_833 : raw20SixContext833.E raw20ChunkNode833 :=
  PatternContext.step (ctx:=raw20SixContext833) raw20_chunk_children_833 (PatternContext.evidence raw20_six_checked_18)
theorem raw20_chunk_evidence_832 : raw20SixContext832.E raw20ChunkNode832 :=
  PatternContext.step (ctx:=raw20SixContext832) raw20_chunk_children_832 (refinementEvidence_singleton raw20_chunk_evidence_833)
theorem raw20_chunk_evidence_343 : raw20SixContext343.E raw20ChunkNode343 :=
  PatternContext.step (ctx:=raw20SixContext343) raw20_chunk_children_343 (PatternContext.evidence raw20_six_checked_17)
theorem raw20_chunk_evidence_342 : raw20SixContext342.E raw20ChunkNode342 :=
  PatternContext.step (ctx:=raw20SixContext342) raw20_chunk_children_342 (refinementEvidence_singleton raw20_chunk_evidence_343)
theorem raw20_chunk_evidence_25 : raw20SixContext25.E raw20ChunkNode25 :=
  PatternContext.step (ctx:=raw20SixContext25) raw20_chunk_children_25 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_15) (PatternContext.evidence raw20_six_checked_16))
theorem raw20_chunk_evidence_24 : raw20SixContext24.E raw20ChunkNode24 :=
  PatternContext.step (ctx:=raw20SixContext24) raw20_chunk_children_24 (refinementEvidence_singleton raw20_chunk_evidence_25)
theorem raw20_chunk_evidence_23 : raw20SixContext23.E raw20ChunkNode23 :=
  PatternContext.step (ctx:=raw20SixContext23) raw20_chunk_children_23 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_24) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_9) (refinementEvidence_singleton raw20_chunk_evidence_342))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_six_checked_10) (PatternContext.evidence raw20_six_checked_11)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_12) (PatternContext.evidence raw20_six_checked_13)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_832) (refinementEvidence_singleton raw20_chunk_evidence_949)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1060) (refinementEvidence_singleton raw20_chunk_evidence_1162))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1244) (PatternContext.evidence raw20_six_checked_14)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1375) (refinementEvidence_singleton raw20_chunk_evidence_1537)))))
theorem raw20_chunk_evidence_2 : raw20SixContext2.E raw20ChunkNode2 :=
  PatternContext.step (ctx:=raw20SixContext2) raw20_chunk_children_2 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_7) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_23) (PatternContext.evidence raw20_six_checked_8)))
theorem raw20_chunk_evidence_1 : raw20SixContext1.E raw20ChunkNode1 :=
  PatternContext.step (ctx:=raw20SixContext1) raw20_chunk_children_1 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_1) (PatternContext.evidence raw20_six_checked_2))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_six_checked_3) (PatternContext.evidence raw20_six_checked_4)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_5) (PatternContext.evidence raw20_six_checked_6))))
theorem raw20_chunk_evidence_0 : raw20SixContext0.E raw20ChunkNode0 :=
  PatternContext.step (ctx:=raw20SixContext0) raw20_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2966) (PatternContext.evidence raw20_six_checked_0)))
theorem raw20_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch20.target.vertexCount rawPatch20.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw20ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune raw20ChunkSupport0 raw20ChunkPlan0 raw20ChunkNode0 := raw20_chunk_evidence_0
  rw [←raw20_edge_values] at hcert
  exact rawPatch_transition_of_arcEvidence avoid cover rawPatch20 rawPatch20_positive
    raw20FastOracle raw20CompactLengthOracle
    raw20_fast_oracle_valid raw20_compact_length_summary
    raw20ChunkTargets raw20ChunkSupport0 raw20ChunkPlan0 raw20ChunkNode0
    raw20_chunk_root_support raw20_chunk_root_eq raw20_chunk_plan_valid raw20_chunk_plan_faces hcert f

#print axioms raw20_chunked_transition
end FullTurnCertificate
