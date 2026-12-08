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
def raw20UniformArc24Stage : HybridStage 48 := ⟨raw20EdgeValues,raw20ChunkTargets,raw20PooledWords,raw20ChunkPrune,9⟩
def raw20UniformArc24Context0 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport0,raw20ChunkRefFace0,raw20ChunkPlan1,packedAssignment 0xfffffffffffffef207⟩
def raw20UniformArc24Context1 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport1,raw20ChunkRefFace1,raw20ChunkPlan2,packedAssignment 0xfffffffffffffef207⟩
def raw20UniformArc24Context2 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport2,raw20ChunkRefFace2,raw20ChunkPlan3,packedAssignment 0xfffffffffffffef207⟩
def raw20UniformArc24Context23 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport3,raw20ChunkRefFace3,raw20ChunkPlan4,packedAssignment 0x67fffffffffffef207⟩
def raw20UniformArc24Context24 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67fffffffffffef207⟩
def raw20UniformArc24Context25 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67fffffffffffef207⟩
def raw20UniformArc24Context299 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67fffffda6fffef207⟩
def raw20UniformArc24Context300 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67fffffda6fffef207⟩
def raw20UniformArc24Context342 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67fffffdc6fffef207⟩
def raw20UniformArc24Context343 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67fffffdc6fffef207⟩
def raw20UniformArc24Context421 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffff75c6fffef207⟩
def raw20UniformArc24Context422 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffff75c6fffef207⟩
def raw20UniformArc24Context464 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffff6dcffffef207⟩
def raw20UniformArc24Context465 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffff6dcffffef207⟩
def raw20UniformArc24Context534 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffda6dcffffef207⟩
def raw20UniformArc24Context535 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffda6dcffffef207⟩
def raw20UniformArc24Context586 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffff75cffffef207⟩
def raw20UniformArc24Context587 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffff75cffffef207⟩
def raw20UniformArc24Context705 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffff71bffffef207⟩
def raw20UniformArc24Context706 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffff71bffffef207⟩
def raw20UniformArc24Context763 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffff6daffffef207⟩
def raw20UniformArc24Context764 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffff6daffffef207⟩
def raw20UniformArc24Context832 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffdc77fffffef207⟩
def raw20UniformArc24Context833 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffdc77fffffef207⟩
def raw20UniformArc24Context949 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67f6dc77fffffef207⟩
def raw20UniformArc24Context950 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67f6dc77fffffef207⟩
def raw20UniformArc24Context1060 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffdb73fffffef207⟩
def raw20UniformArc24Context1061 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffdb73fffffef207⟩
def raw20UniformArc24Context1162 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffda6ffffffef207⟩
def raw20UniformArc24Context1163 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffda6ffffffef207⟩
def raw20UniformArc24Context1244 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffdc6ffffffef207⟩
def raw20UniformArc24Context1245 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffdc6ffffffef207⟩
def raw20UniformArc24Context1329 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffdb6bfffffef207⟩
def raw20UniformArc24Context1330 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffdb6bfffffef207⟩
def raw20UniformArc24Context1375 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67f6dcfffffffef207⟩
def raw20UniformArc24Context1376 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67f6dcfffffffef207⟩
def raw20UniformArc24Context1537 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67f6dafffffffef207⟩
def raw20UniformArc24Context1538 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67f6dafffffffef207⟩
def raw20UniformArc24Context2752 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport2,raw20ChunkRefFace2,raw20ChunkPlan3,packedAssignment 0xfff452fffffffef207⟩
def raw20UniformArc24Context2756 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport3,raw20ChunkRefFace3,raw20ChunkPlan4,packedAssignment 0x67f452fffffffef207⟩
def raw20UniformArc24Context2810 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport2,raw20ChunkRefFace2,raw20ChunkPlan3,packedAssignment 0xfd0452fffffffef207⟩
def raw20UniformArc24Context2814 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport3,raw20ChunkRefFace3,raw20ChunkPlan4,packedAssignment 0x650452fffffffef207⟩
def raw20UniformArc24Context2892 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport2,raw20ChunkRefFace2,raw20ChunkPlan3,packedAssignment 0xfd047ffffffffef207⟩
def raw20UniformArc24Context2896 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport3,raw20ChunkRefFace3,raw20ChunkPlan4,packedAssignment 0x65047ffffffffef207⟩
def raw20UniformArc24Context2897 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x65047ffffffffef207⟩
def raw20UniformArc24Context2898 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x65047ffffffffef207⟩
def raw20UniformArc24Context2966 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport1,raw20ChunkRefFace1,raw20ChunkPlan2,packedAssignment 0x1bfffffffffffef207⟩
def raw20UniformArc24Context2967 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport2,raw20ChunkRefFace2,raw20ChunkPlan3,packedAssignment 0x1bfffffffffffef207⟩
def raw20UniformArc24Context2968 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport3,raw20ChunkRefFace3,raw20ChunkPlan4,packedAssignment 0x1bfffffffffffef207⟩
def raw20UniformArc24Context2969 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bfffffffffffef207⟩
def raw20UniformArc24Context2970 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bfffffffffffef207⟩
def raw20UniformArc24Context3174 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bffff6dcffffef207⟩
def raw20UniformArc24Context3175 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bffff6dcffffef207⟩
def raw20UniformArc24Context3223 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bffda6dcffffef207⟩
def raw20UniformArc24Context3224 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bffda6dcffffef207⟩
def raw20UniformArc24Context3272 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bffff75cffffef207⟩
def raw20UniformArc24Context3273 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bffff75cffffef207⟩
def raw20UniformArc24Context3431 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bffdc77fffffef207⟩
def raw20UniformArc24Context3432 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bffdc77fffffef207⟩
def raw20UniformArc24Context3536 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bf6dc77fffffef207⟩
def raw20UniformArc24Context3537 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bf6dc77fffffef207⟩
def raw20UniformArc24Context3641 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bffdb73fffffef207⟩
def raw20UniformArc24Context3642 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bffdb73fffffef207⟩
def raw20UniformArc24Context3734 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bffda6ffffffef207⟩
def raw20UniformArc24Context3735 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bffda6ffffffef207⟩
def raw20UniformArc24Context3813 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bffdc6ffffffef207⟩
def raw20UniformArc24Context3814 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bffdc6ffffffef207⟩
def raw20UniformArc24Context3892 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bffdb6bfffffef207⟩
def raw20UniformArc24Context3893 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bffdb6bfffffef207⟩
def raw20UniformArc24Context3935 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bf6dcfffffffef207⟩
def raw20UniformArc24Context3936 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bf6dcfffffffef207⟩
def raw20UniformArc24Context4073 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bf6dafffffffef207⟩
def raw20UniformArc24Context4074 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bf6dafffffffef207⟩
def raw20UniformArc24Context4721 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport2,raw20ChunkRefFace2,raw20ChunkPlan3,packedAssignment 0x1bf452fffffffef207⟩
def raw20UniformArc24Context4722 : PatternContext 48 := ⟨raw20UniformArc24Stage,raw20ChunkSupport3,raw20ChunkRefFace3,raw20ChunkPlan4,packedAssignment 0x1bf452fffffffef207⟩
def raw20UniformArc24Jobs0 : List ℕ := [0x207]
def raw20UniformArc24Jobs1 : List ℕ := [0x40d46a30381c2e3f1cb0,0x1b946a30381c2e3f1cfe,0x671d1f8fe9cbc5e0cc663f28bf]
def raw20UniformArc24Jobs2 : List ℕ := [0x704b25130744e1901,0xe531093f,0xe52f0940,0x1c0e0964b25128984c1d0e89c4e3142,0xe53a0943]
def raw20UniformArc24Jobs3 : List ℕ := [0xcc670945,0xcc670946,0x8040068341a0d0cc672148,0x140a080401149]
def raw20UniformArc24Jobs4 : List ℕ := [0xdc6e0000000000381c0e070b85cc463394b,0x562c0000000000381cc463294c]
def raw20UniformArc24Jobs5 : List ℕ := [0x82c15f8fc7ebf4c463214e,0xa62f53c9e150a89a4d214f,0x1349a4d0d81,0xe472390d82]
def raw20UniformArc24Jobs6 : List ℕ := [0x10aa10e871184,0x1148b0987,0x1148b0988,0x140a08040118a,0x10483098d,0xe673098e,0x5eaf53c9e150a89a4d2190]
def raw20UniformArc24Jobs7 : List ℕ := [0x4120d04831191,0xea760993,0xea760994,0xea760996,0x1188c0997,0x582c0000000000381c763c2999]
def raw20UniformArc24Jobs8 : List ℕ := [0x763c00000763c199a,0x763c099c,0x7239099d,0x63ccda6d311c3,0x18f0c09c4,0x8020341b11c9,0x8020341b11ca]
def raw20UniformArc24Jobs9 : List ℕ := [0xcc72390dcf,0xcc46230dd0,0x67b419ed011d2,0x1c6e409d5,0x1c6e409d6,0x1188c09d8,0xe07109db,0xe07109dc,0x723909de,0xe07109df]
def raw20UniformArc24Jobs10 : List ℕ := [0x28f4809e1,0x1cce609e4,0xd06809e5,0x3fa010200001fd008121e7,0x1cce6730dea,0x8c46230deb,0x299565b2e1211]
def raw20UniformArc24Jobs11 : List ℕ := [0x1209048241212,0x68341a3fcd0681a17,0x68341a3fc381c1a18,0x27c46230e1d,0x27c1a0d0e1e,0x225190a20]
def raw20UniformArc24Jobs12 : List ℕ := [0x1cad70a23,0xd0680a26,0x60464325a2d11a29,0x46231188c46231a2c,0x6041209048241a2d]
def raw20UniformArc24Jobs13 : List ℕ := [0x501c0100acdcad71e32,0x70380100acc381c1e33]
def raw20UniformArc24Jobs14 : List ℕ := [0x2048642651290140c0302008044356ab15caf4638]
def raw20UniformArc24Jobs15 : List ℕ := [0xd048341a0d068341a0d068341a43068341a0d4639]
def raw20UniformArc24Jobs16 : List ℕ := [0xa8542a151bcde6f8230584c32e5f,0xa8542a151bcde6f8230584c32e60]
def raw20UniformArc24Jobs17 : List ℕ := [0x2ed76bba7cf8381c1e65,0x6836040d068341a0d226b,0xc08241209048241e6e]
def raw20UniformArc24Jobs18 : List ℕ := [0x381c0e070381c582c002015850c393f3a74]
def raw20UniformArc24Jobs19 : List ℕ := [0x28140a0502f97c03024844ebea84290c863ead]
def raw20UniformArc24Jobs20 : List ℕ := [0x0]
def raw20UniformArc24Jobs21 : List ℕ := [0x207]
def raw20UniformArc24Jobs22 : List ℕ := [0x351a80f078401009048501c140702412092100402014e109bedf5de1]
def raw20UniformArc24Jobs23 : List ℕ := [0x140c03020080443128944a253deb]
def raw20UniformArc24Jobs24 : List ℕ := [0x42e6f390c00,0x2704b0,0x2704fe,0x2704bf,0x270501,0x104b6,0x10504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xfa7d0943,0x280e0945]
def raw20UniformArc24Jobs25 : List ℕ := [0x130980946,0x280e0948,0x280e0949,0xa06094b,0x9c4e094c,0xa06094e,0xa06094f,0x20080951,0x20080954,0x20080955,0x4332095a,0x4330095b]
def raw20UniformArc24Jobs26 : List ℕ := [0xa8560981,0xa8560982,0xfa7d0984,0x1f6fb0987,0x12e970988,0xee78098a,0x2212098d,0x743a098e,0x22120990,0xb85c0991,0x130980993,0x80400994]
def raw20UniformArc24Jobs27 : List ℕ := [0x3a1e0996,0x3a1e0997,0x9c4e0999,0xa655099c,0xa655099d,0x341b09a2,0x341b09a3,0xb85c09c3,0x2e1709c4,0x1f4fa09c9,0x884409ca,0xba5e09cf]
def raw20UniformArc24Jobs28 : List ℕ := [0x402009d0,0xb85c09d2,0x12e9709d5,0x502809d6,0x2934a09d8,0x743a09db,0x9e5009dc,0x9e5009de,0x2e1709df,0x804009e1,0x1c2e209e4,0x1c2e209e5]
def raw20UniformArc24Jobs29 : List ℕ := [0x743a09ea,0x402009eb,0x2e170a11,0xe070a12,0x88440a17,0x1e0f0a18,0x40200a1d,0x108840a1e,0x2e170a20,0x50280a23,0x88440a26,0x2271a0a29]
def raw20UniformArc24Jobs30 : List ℕ := [0x40200a2c,0xe070a2d,0x50280a32,0x1e0f0a33,0x1c0e070e5f,0xe60,0x3c1e0f0e65,0x47908840e6b,0x1c0e070e6e]
def raw20UniformArc24Jobs31 : List ℕ := [0x5001e0f0e74,0x436291b0e7a,0xe7b,0xead,0xebc]
def raw20UniformArc24Jobs32 : List ℕ := [0xa2520800,0x130415,0x19043c,0x90442,0x20448,0x402009d0,0x19cce0a1e,0x2e1709df,0xe070a5f,0xa60,0x1e0f0a65,0xa2520a6b,0xe070a6e,0xaad]
def raw20UniformArc24Jobs33 : List ℕ := [0xabc]
def raw20UniformArc24Jobs34 : List ℕ := [0xa2520800,0x130415,0x19043c,0x90442,0x20448,0x2e1709c4,0xe070a12,0x884409ca,0x1e0f0a18,0x402009d0,0x5a2d0a1e,0x2e1709df,0x502809d6,0x140a09e5]
def raw20UniformArc24Jobs35 : List ℕ := [0x21f1609dc,0x402009eb,0xe070a2d,0xe070a5f,0xa60,0x1e0f0a65,0xc2610a6b,0xe070a6e,0xae570a74,0x221170a7a,0xa7b,0xaad]
def raw20UniformArc24Jobs36 : List ℕ := [0xabc]
def raw20UniformArc24Jobs37 : List ℕ := [0xa2520800,0x130415,0x19043c,0x90442,0x20448,0xe070a12,0x977,0x1e0f0a18,0x2c160a1e,0xe070a2d,0x1e0f0a33,0x21d150a39,0x96e,0xaad]
def raw20UniformArc24Jobs38 : List ℕ := [0xabc]
def raw20UniformArc24Jobs39 : List ℕ := [0xc8640800,0x5f04b0,0x2e0415,0x6004bf,0x74043c,0x6a04b6,0x104c5,0x10442,0x204bc,0x204cb,0x20448,0x604093f,0x6040942,0x140a0945,0x2a0e0948,0xa06094b,0xa06094e]
def raw20UniformArc24Jobs40 : List ℕ := [0x14080954,0x422e095a,0xe070a12,0x9c5,0x1e0f0a18,0x26130a1e,0xe070a2d,0xaad,0xabc]
def raw20UniformArc24Jobs41 : List ℕ := [0x26b380800,0x5f04b0,0x2e0415,0x6004bf,0x74043c,0x6a04b6,0x104c5,0x10442,0x204bc,0x204cb,0x20448,0x604093f,0x6040942,0x140a0945,0x2a0e0948,0xa06094b,0xa06094e]
def raw20UniformArc24Jobs42 : List ℕ := [0x14080954,0x422e095a,0x9c5]
def raw20UniformArc24Jobs43 : List ℕ := [0x17ebf0800,0x5f04b0,0x2e0415,0x6004bf,0x74043c,0x6a04b6,0x104c5,0x10442,0x204bc,0x204cb,0x20448,0x604093f,0x6040942,0x140a0945,0x2a0e0948,0xa06094b,0xa06094e]
def raw20UniformArc24Jobs44 : List ℕ := [0x14080954,0x422e095a,0xe070a12,0x9c5,0x1e0f0a18,0x2c160a1e,0xe070a2d,0x1e0f0a33,0x223180a39,0x9f8,0xaad,0xabc]
def raw20UniformArc24Jobs45 : List ℕ := [0x283420800,0x4204b0,0x9c04bf,0x104b6,0x104c5,0x10442,0x4204cb,0x90448,0x1209093f,0x280e0945,0x280e0948,0x1209094e,0x20080954,0x2a150a12,0x1b4da09c5]
def raw20UniformArc24Jobs46 : List ℕ := [0x1e0f0a18,0x140a0a1e,0x140a0a2d,0x1e0f0a33,0x1b8dc0aad,0x1b6db0abc]
def raw20UniformArc24Jobs47 : List ℕ := [0xc8640800,0x6404b0,0x6404bf,0x4304c5,0x204cb,0x20448,0x604093f,0xa06094e,0xe070a12,0x9c5,0x1e0f0a18,0x26130a1e,0xe070a2d,0xaad]
def raw20UniformArc24Jobs48 : List ℕ := [0xabc]
def raw20UniformArc24Jobs49 : List ℕ := [0x4a250800,0xc504b0,0x2504fe,0xc604bf,0x250501,0x104b6,0x690504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xf87c0943,0x1349a0945]
def raw20UniformArc24Jobs50 : List ℕ := [0x82410946,0x280e0948,0x280e0949,0xa06094b,0x984c094c,0xa06094e,0xa06094f,0xd2690951,0x20080954,0x20080955,0x4225095a,0x2c16095b]
def raw20UniformArc24Jobs51 : List ℕ := [0x7a3d0981,0xf87c0984,0x132990987,0xee78098a,0x2212098d,0x22120990,0x82410993,0x3a1e0996,0x984c0999,0x2c16099c,0x341b09a2,0xa13]
def raw20UniformArc24Jobs52 : List ℕ := [0xa3a]
def raw20UniformArc24Jobs53 : List ℕ := [0xb2590800,0xc504b0,0x2704fe,0xc604bf,0x270501,0x104b6,0x690504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xf47a0943,0x1349a0945]
def raw20UniformArc24Jobs54 : List ℕ := [0x82410946,0x280e0948,0x280e0949,0xa06094b,0x944a094c,0xa06094e,0xa06094f,0xd2690951,0x20080954,0x20080955,0x42ab095a,0x2c16095b]
def raw20UniformArc24Jobs55 : List ℕ := [0x7a3d0981,0xf47a0984,0x132990987,0xee78098a,0x2212098d,0x22120990,0x82410993,0x3a1e0996,0x944a0999,0x2c16099c,0x341b09a2]
def raw20UniformArc24Jobs56 : List ℕ := [0x122910800,0x9b04b0,0x2f04fe,0xf704bf,0x6d0501,0x104b6,0x10504,0x104c5,0x10507,0xd804bc,0x9b04cb,0x32050d,0x6432093f,0x140a0940,0xda6d0942,0x280e0945,0x280e0946]
def raw20UniformArc24Jobs57 : List ℕ := [0x280e0948,0x280e0949,0x5e2f094b,0x6432094e,0x2a15094f,0x20080951,0x20080954,0x20080955,0x5e2f095a,0x140a095b,0x2a150981,0x1f2f90987]
def raw20UniformArc24Jobs58 : List ℕ := [0xee78098a,0x140a098d,0x2a150990,0x3a1e0993,0x3a1e0996,0x140a099c,0x341b09a2,0x110880a13]
def raw20UniformArc24Jobs59 : List ℕ := [0x26d340800,0xcc04b0,0x2604fe,0xcd04bf,0x7e0501,0x8e04b6,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x52290945,0x13a0e0948,0xa06094b]
def raw20UniformArc24Jobs60 : List ℕ := [0xa06094e,0xa06094f,0x52080954,0x12080955,0x4c26095a,0x2613095b,0x32190981,0x12090987,0x2212098d,0x22120990,0x12090996,0x2613099c]
def raw20UniformArc24Jobs61 : List ℕ := [0xa13]
def raw20UniformArc24Jobs62 : List ℕ := [0x4a250800,0x2504b0,0x2604fe,0x2504bf,0x7e0501,0x8e04b6,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x52290945,0x13a0e0948,0xa06094b]
def raw20UniformArc24Jobs63 : List ℕ := [0xa06094e,0xa06094f,0x52080954,0x12080955,0x4c26095a,0x2613095b,0x32190981,0x12090987,0x2212098d,0x22120990,0x12090996,0x2613099c]
def raw20UniformArc24Jobs64 : List ℕ := [0xa13,0xa3a]
def raw20UniformArc24Jobs65 : List ℕ := [0x122910800,0x8f04b0,0xea04bf,0x104b6,0x104c5,0x10507,0x8f04cb,0x30050d,0x6030093f,0x280e0945,0x280e0948,0x6030094e,0x20080954,0x20080955,0x1f0f80987]
def raw20UniformArc24Jobs66 : List ℕ := [0x3a1e0996,0x110880a13]
def raw20UniformArc24Jobs67 : List ℕ := [0xb2590800,0x12704b0,0xa904fe,0x12804bf,0x11c0501,0x104b6,0x8d0504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xf67b0943,0x174ba0945]
def raw20UniformArc24Jobs68 : List ℕ := [0xae570946,0x280e0948,0x280e0949,0xa06094b,0x964b094c,0xa06094e,0xa06094f,0x11a8d0951,0x20080954,0x20080955,0x152a9095a,0xc261095b]
def raw20UniformArc24Jobs69 : List ℕ := [0x188c40981,0x5a2d0982,0xf67b0984,0x172b90987,0x140a0988,0xee78098a,0x2212098d,0x7038098e,0x22120990,0xb65b0991,0xae570993,0x3a1e0996]
def raw20UniformArc24Jobs70 : List ℕ := [0x3a1e0997,0x964b0999,0xc261099c,0x5a2d099d,0x341b09a2,0x341b09a3,0xb65b09c3,0x2a1509c9,0xba5e09cf,0xb65b09d2,0x140a09d5,0x2a1509d8]
def raw20UniformArc24Jobs71 : List ℕ := [0x703809db,0x9e5009de,0x140a09e4,0x703809ea]
def raw20UniformArc24Jobs72 : List ℕ := [0xb2590800,0x12b04b0,0x12904fe,0x12c04bf,0x12a0501,0xd904b6,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xd66b0945,0x1d60e0948,0xa06094b]
def raw20UniformArc24Jobs73 : List ℕ := [0xa06094e,0xa06094f,0xd6080954,0x62080955,0x42ab095a,0x42ab095b,0xa8560981,0xa8560982,0x62310987,0x2212098d,0x22120990,0x62310996]
def raw20UniformArc24Jobs74 : List ℕ := [0xa655099c,0xa655099d,0xba5e09cf,0x9e5009de]
def raw20UniformArc24Jobs75 : List ℕ := [0x0]
def raw20UniformArc24Jobs76 : List ℕ := [0x341a0d068341a0d06960b00d068341a0d06961ba0d068341a0d5c00]
def raw20UniformArc24Jobs77 : List ℕ := [0x562b158ac582c1999]
def raw20UniformArc24Jobs78 : List ℕ := [0x0]
def raw20UniformArc24Jobs79 : List ℕ := [0x1109150ac05030140c585900c0803022894524934950c865400]
def raw20UniformArc24Jobs80 : List ℕ := [0x14b158ac582c1599]
def raw20UniformArc24Jobs81 : List ℕ := [0x0]
def raw20UniformArc24Jobs82 : List ℕ := [0x14d7f3fa03011599]
def raw20UniformArc24Jobs83 : List ℕ := [0x47e11090c00,0x12204b0,0x12304bf,0x270501,0xa204cb,0xa2050d,0x604093f,0x6040942,0xf2790943,0x288b20948,0x162b20949,0xa06094e,0xa06094f,0x194ca0981]
def raw20UniformArc24Jobs84 : List ℕ := [0xf2790984,0x162b1098a,0x22120990,0xb45a0991,0xb45a09c3,0xb45a09d2]
def raw20UniformArc24Jobs85 : List ℕ := [0x2063f08b0,0xdc3f08fe,0x1982c16185e0cc663f20bf,0x6a462291c6e491901,0xe53b093f,0xe4aa0940]
def raw20UniformArc24Jobs86 : List ℕ := [0x1a8d48c46229148e471b8dc92493142,0x20d060943,0xcc670945,0xcc670946,0xcc670948,0x371b8c463114b]
def raw20UniformArc24Jobs87 : List ℕ := [0x158b0c463114c,0xc463094e,0x9048094f,0x12090480d81,0xd86c360d82,0x83c1d0e871184,0x1148b0987,0x1148b0988,0x154aa098d]
def raw20UniformArc24Jobs88 : List ℕ := [0x10483098e,0x90480990,0xea760993,0xea760994,0x1acd60996,0x160b0763c1199,0x1d8f0763c119a,0x763c099c,0x6c36099d]
def raw20UniformArc24Jobs89 : List ℕ := [0xcc6c360dcf,0xcc44220dd0,0x1128909d5,0xca6509d6,0xe07109db,0xe07109dc,0x6c3609de,0x1ecf609e1,0x1128909e4]
def raw20UniformArc24Jobs90 : List ℕ := [0x160b059fd008119e7,0x1fd00810dea,0x8844220deb,0x27c44220e1d,0x27c180c0e1e,0xcad50a23]
def raw20UniformArc24Jobs91 : List ℕ := [0x60464325a4d21a29,0x44221108844221a2c,0x194ca0100acccad51e32]
def raw20UniformArc24Jobs92 : List ℕ := [0x2048642651290140c0302008044356ab15caf4638]
def raw20UniformArc24Jobs93 : List ℕ := [0xc04830180c06030180c06030184306030180c4639]
def raw20UniformArc24Jobs94 : List ℕ := [0x6032040c06030180c226b]
def raw20UniformArc24Jobs95 : List ℕ := [0xf87c04090c84ca2522199,0x3e1f0f87c04090c84d96cb299c,0x4090c84c7c3e199d]
def raw20UniformArc24Jobs96 : List ℕ := [0x401009048501cf27902412092100402014e109bcde4de1]
def raw20UniformArc24Jobs97 : List ℕ := [0x401009048501cf37982412092100402014e109d2e94de4]
def raw20UniformArc24Jobs98 : List ℕ := [0x140c0302008044356ab15caf2dea,0x140c030200804430c06030182deb]
def raw20UniformArc24Jobs99 : List ℕ := [0x4827b3c0c00,0x2704b0,0x2704fe,0x2704bf,0x270501,0x104b6,0xb80504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x14ea70943,0x1eaf50945]
def raw20UniformArc24Jobs100 : List ℕ := [0x12c960946,0x280e0948,0xa06094b,0x9249094c,0xa06094e,0xa06094f,0x170b80951,0x20080954,0x20080955,0x42a8095a,0x42a8095b,0xa8560981]
def raw20UniformArc24Jobs101 : List ℕ := [0xa8560982,0x14ea70984,0x142a10985,0x1e8f40987,0xd86c0988,0x2212098d,0x6e37098e,0x22120990,0x12c960993,0x3a1e0996,0x92490999,0xa655099c]
def raw20UniformArc24Jobs102 : List ℕ := [0xa655099d,0x341b09a2,0x341b09a3,0x142a109c6,0xba5e09cf,0x3e1f09d0,0xd86c09d5,0x6e3709db,0x9e5009de,0xd86c09e4,0x6e3709ea,0x3e1f09eb]
def raw20UniformArc24Jobs103 : List ℕ := [0x3e1f0a1d,0x3e1f0a2c]
def raw20UniformArc24Jobs104 : List ℕ := [0x180c00800,0x5f04b0,0x2e0415,0x6004bf,0x74043c,0x6a04b6,0x104c5,0x10442,0x204bc,0x204cb,0x20448,0x604093f,0x6040942,0x140a0945,0x2a0e0948,0xa06094b,0xa06094e]
def raw20UniformArc24Jobs105 : List ℕ := [0x14080954,0x422e095a]
def raw20UniformArc24Jobs106 : List ℕ := [0x10a850800,0x5f04b0,0x2e0415,0x6004bf,0x74043c,0x6a04b6,0x104c5,0x10442,0x204bc,0x204cb,0x20448,0x604093f,0x6040942,0x140a0945,0x2a0e0948,0xa06094b,0xa06094e]
def raw20UniformArc24Jobs107 : List ℕ := [0x14080954,0x422e095a]
def raw20UniformArc24Jobs108 : List ℕ := [0x7c3e0800,0x5f04b0,0x3e0415,0x6004bf,0x3e043c,0x6a04b6,0x104c5,0x10442,0x204bc,0x204cb,0x20448,0x604093f,0x6040942,0x140a0945,0x2a0e0948,0xa06094b,0xa06094e]
def raw20UniformArc24Jobs109 : List ℕ := [0x14080954,0x7c3e095a]
def raw20UniformArc24Jobs110 : List ℕ := [0x30180800,0x1804b0,0x1804fe,0x1804bf,0x180501,0x104b6,0xb70504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x14aa50943,0x1e2f10945]
def raw20UniformArc24Jobs111 : List ℕ := [0x12a950946,0x280e0948,0xa06094b,0x8e47094c,0xa06094e,0xa06094f,0x16eb70951,0x20080954,0x20080955,0x3018095a,0x2c16095b,0x7a3d0981]
def raw20UniformArc24Jobs112 : List ℕ := [0x14aa50984,0x1e0f00987,0x2212098d,0x22120990,0x12a950993,0x3a1e0996,0x8e470999,0x2c16099c,0x341b09a2]
def raw20UniformArc24Jobs113 : List ℕ := [0x160b0800,0xb04b0,0xb04fe,0xb04bf,0xb0501,0x104b6,0xb40504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x148a40943,0x1d0e80945]
def raw20UniformArc24Jobs114 : List ℕ := [0x124920946,0x280e0948,0xa06094b,0x8a45094c,0xa06094e,0xa06094f,0x168b40951,0x20080954,0x20080955,0x160b095a,0x2c16095b,0x7a3d0981]
def raw20UniformArc24Jobs115 : List ℕ := [0x148a40984,0x1cee70987,0x2212098d,0x22120990,0x124920993,0x3a1e0996,0x8a450999,0x2c16099c,0x341b09a2]
def raw20UniformArc24Jobs116 : List ℕ := [0x120900800,0x9b04b0,0x2f04fe,0xf704bf,0x6d0501,0x104b6,0xb60504,0x104c5,0x10507,0xd804bc,0x9b04cb,0x32050d,0x6432093f,0x140a0940,0xda6d0942,0x1deef0945,0x128940946]
def raw20UniformArc24Jobs117 : List ℕ := [0x280e0948,0x5e2f094b,0x6432094e,0x2a15094f,0x16cb60951,0x20080954,0x20080955,0x5e2f095a,0x140a095b,0x2a150981,0x1dcee0987,0x140a098d]
def raw20UniformArc24Jobs118 : List ℕ := [0x2a150990,0x128940993,0x3a1e0996,0x140a099c,0x341b09a2]
def raw20UniformArc24Jobs119 : List ℕ := [0x10a850800,0xcc04b0,0x2604fe,0xcd04bf,0x7e0501,0x8e04b6,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x52290945,0x13a0e0948,0xa06094b]
def raw20UniformArc24Jobs120 : List ℕ := [0xa06094e,0xa06094f,0x52080954,0x12080955,0x4c26095a,0x2613095b,0x32190981,0x12090987,0x2212098d,0x22120990,0x12090996,0x2613099c]
def raw20UniformArc24Jobs121 : List ℕ := [0x30180800,0x1804b0,0x2604fe,0x1804bf,0x7e0501,0x8e04b6,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x52290945,0x13a0e0948,0xa06094b]
def raw20UniformArc24Jobs122 : List ℕ := [0xa06094e,0xa06094f,0x52080954,0x12080955,0x4c26095a,0x2613095b,0x32190981,0x12090987,0x2212098d,0x22120990,0x12090996,0x2613099c]
def raw20UniformArc24Jobs123 : List ℕ := [0x120900800,0x8f04b0,0xea04bf,0x104b6,0x104c5,0x10507,0x8f04cb,0x30050d,0x6030093f,0x1daed0945,0x280e0948,0x6030094e,0x20080954,0x20080955,0x1d8ec0987]
def raw20UniformArc24Jobs124 : List ℕ := [0x3a1e0996]
def raw20UniformArc24Jobs125 : List ℕ := [0x160b0800,0xb04b0,0xb04fe,0xb04bf,0xb0501,0x104b6,0xe00504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x14ca60943,0x28cba0945]
def raw20UniformArc24Jobs126 : List ℕ := [0x16ab50946,0x280e0948,0xa06094b,0x8c46094c,0xa06094e,0xa06094f,0x1c08d0951,0x20080954,0x20080955,0x160b095a,0x160b095b,0x160b0981]
def raw20UniformArc24Jobs127 : List ℕ := [0x5a2d0982,0x14ca60984,0x28ab90987,0x126930988,0x2212098d,0x6a35098e,0x22120990,0x16a570993,0x3a1e0996,0x8c460999,0x160b099c,0x5a2d099d]
def raw20UniformArc24Jobs128 : List ℕ := [0x341b09a2,0x341b09a3,0xba5e09cf,0x1260a09d5,0x6a3509db,0x9e5009de,0x1260a09e4,0x6a3509ea]
def raw20UniformArc24Jobs129 : List ℕ := [0x160b0800,0xb04b0,0xb04fe,0xb04bf,0xb0501,0xd904b6,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xd66b0945,0x1d60e0948,0xa06094b]
def raw20UniformArc24Jobs130 : List ℕ := [0xa06094e,0xa06094f,0xd6080954,0x62080955,0x160b095a,0x160b095b,0x160b0981,0x160b0982,0x62310987,0x2212098d,0x22120990,0x62310996]
def raw20UniformArc24Jobs131 : List ℕ := [0x160b099c,0x160b099d,0xba5e09cf,0x9e5009de]
def raw20UniformArc24Jobs132 : List ℕ := [0x30180c06030180c06160b00c06030180c06161ba0c06030180c5c00]
def raw20UniformArc24Jobs133 : List ℕ := [0x562b158ac582c1999]
def raw20ChunkNode4722 : AssignmentTree 48 := raw20UniformArc24Context4722.node ((raw20UniformArc24Jobs132.map raw20UniformArc24Context4722.tree)++(raw20UniformArc24Jobs133.map raw20UniformArc24Context4722.tree))
def raw20ChunkNode4721 : AssignmentTree 48 := raw20UniformArc24Context4721.node [raw20ChunkNode4722]
def raw20ChunkNode4074 : AssignmentTree 48 := raw20UniformArc24Context4074.node ((raw20UniformArc24Jobs129.map raw20UniformArc24Context4074.tree)++((raw20UniformArc24Jobs130.map raw20UniformArc24Context4074.tree)++(raw20UniformArc24Jobs131.map raw20UniformArc24Context4074.tree)))
def raw20ChunkNode4073 : AssignmentTree 48 := raw20UniformArc24Context4073.node [raw20ChunkNode4074]
def raw20ChunkNode3936 : AssignmentTree 48 := raw20UniformArc24Context3936.node (((raw20UniformArc24Jobs125.map raw20UniformArc24Context3936.tree)++(raw20UniformArc24Jobs126.map raw20UniformArc24Context3936.tree))++((raw20UniformArc24Jobs127.map raw20UniformArc24Context3936.tree)++(raw20UniformArc24Jobs128.map raw20UniformArc24Context3936.tree)))
def raw20ChunkNode3935 : AssignmentTree 48 := raw20UniformArc24Context3935.node [raw20ChunkNode3936]
def raw20ChunkNode3893 : AssignmentTree 48 := raw20UniformArc24Context3893.node ((raw20UniformArc24Jobs123.map raw20UniformArc24Context3893.tree)++(raw20UniformArc24Jobs124.map raw20UniformArc24Context3893.tree))
def raw20ChunkNode3892 : AssignmentTree 48 := raw20UniformArc24Context3892.node [raw20ChunkNode3893]
def raw20ChunkNode3814 : AssignmentTree 48 := raw20UniformArc24Context3814.node ((raw20UniformArc24Jobs121.map raw20UniformArc24Context3814.tree)++(raw20UniformArc24Jobs122.map raw20UniformArc24Context3814.tree))
def raw20ChunkNode3813 : AssignmentTree 48 := raw20UniformArc24Context3813.node [raw20ChunkNode3814]
def raw20ChunkNode3735 : AssignmentTree 48 := raw20UniformArc24Context3735.node ((raw20UniformArc24Jobs119.map raw20UniformArc24Context3735.tree)++(raw20UniformArc24Jobs120.map raw20UniformArc24Context3735.tree))
def raw20ChunkNode3734 : AssignmentTree 48 := raw20UniformArc24Context3734.node [raw20ChunkNode3735]
def raw20ChunkNode3642 : AssignmentTree 48 := raw20UniformArc24Context3642.node ((raw20UniformArc24Jobs116.map raw20UniformArc24Context3642.tree)++((raw20UniformArc24Jobs117.map raw20UniformArc24Context3642.tree)++(raw20UniformArc24Jobs118.map raw20UniformArc24Context3642.tree)))
def raw20ChunkNode3641 : AssignmentTree 48 := raw20UniformArc24Context3641.node [raw20ChunkNode3642]
def raw20ChunkNode3537 : AssignmentTree 48 := raw20UniformArc24Context3537.node ((raw20UniformArc24Jobs113.map raw20UniformArc24Context3537.tree)++((raw20UniformArc24Jobs114.map raw20UniformArc24Context3537.tree)++(raw20UniformArc24Jobs115.map raw20UniformArc24Context3537.tree)))
def raw20ChunkNode3536 : AssignmentTree 48 := raw20UniformArc24Context3536.node [raw20ChunkNode3537]
def raw20ChunkNode3432 : AssignmentTree 48 := raw20UniformArc24Context3432.node ((raw20UniformArc24Jobs110.map raw20UniformArc24Context3432.tree)++((raw20UniformArc24Jobs111.map raw20UniformArc24Context3432.tree)++(raw20UniformArc24Jobs112.map raw20UniformArc24Context3432.tree)))
def raw20ChunkNode3431 : AssignmentTree 48 := raw20UniformArc24Context3431.node [raw20ChunkNode3432]
def raw20ChunkNode3273 : AssignmentTree 48 := raw20UniformArc24Context3273.node ((raw20UniformArc24Jobs108.map raw20UniformArc24Context3273.tree)++(raw20UniformArc24Jobs109.map raw20UniformArc24Context3273.tree))
def raw20ChunkNode3272 : AssignmentTree 48 := raw20UniformArc24Context3272.node [raw20ChunkNode3273]
def raw20ChunkNode3224 : AssignmentTree 48 := raw20UniformArc24Context3224.node ((raw20UniformArc24Jobs106.map raw20UniformArc24Context3224.tree)++(raw20UniformArc24Jobs107.map raw20UniformArc24Context3224.tree))
def raw20ChunkNode3223 : AssignmentTree 48 := raw20UniformArc24Context3223.node [raw20ChunkNode3224]
def raw20ChunkNode3175 : AssignmentTree 48 := raw20UniformArc24Context3175.node ((raw20UniformArc24Jobs104.map raw20UniformArc24Context3175.tree)++(raw20UniformArc24Jobs105.map raw20UniformArc24Context3175.tree))
def raw20ChunkNode3174 : AssignmentTree 48 := raw20UniformArc24Context3174.node [raw20ChunkNode3175]
def raw20ChunkNode2970 : AssignmentTree 48 := raw20UniformArc24Context2970.node (((raw20UniformArc24Jobs99.map raw20UniformArc24Context2970.tree)++(raw20UniformArc24Jobs100.map raw20UniformArc24Context2970.tree))++((raw20UniformArc24Jobs101.map raw20UniformArc24Context2970.tree)++((raw20UniformArc24Jobs102.map raw20UniformArc24Context2970.tree)++(raw20UniformArc24Jobs103.map raw20UniformArc24Context2970.tree))))
def raw20ChunkNode2969 : AssignmentTree 48 := raw20UniformArc24Context2969.node [raw20ChunkNode2970]
def raw20ChunkNode2968 : AssignmentTree 48 := raw20UniformArc24Context2968.node (((([raw20ChunkNode2969]++(raw20UniformArc24Jobs95.map raw20UniformArc24Context2968.tree))++([raw20ChunkNode3174]++[raw20ChunkNode3223]))++(([raw20ChunkNode3272]++(raw20UniformArc24Jobs96.map raw20UniformArc24Context2968.tree))++((raw20UniformArc24Jobs97.map raw20UniformArc24Context2968.tree)++(raw20UniformArc24Jobs98.map raw20UniformArc24Context2968.tree))))++((([raw20ChunkNode3431]++[raw20ChunkNode3536])++([raw20ChunkNode3641]++[raw20ChunkNode3734]))++(([raw20ChunkNode3813]++[raw20ChunkNode3892])++([raw20ChunkNode3935]++[raw20ChunkNode4073]))))
def raw20ChunkNode2967 : AssignmentTree 48 := raw20UniformArc24Context2967.node [raw20ChunkNode2968]
def raw20ChunkNode2966 : AssignmentTree 48 := raw20UniformArc24Context2966.node ((([raw20ChunkNode2967]++((raw20UniformArc24Jobs85.map raw20UniformArc24Context2966.tree)++(raw20UniformArc24Jobs86.map raw20UniformArc24Context2966.tree)))++((raw20UniformArc24Jobs87.map raw20UniformArc24Context2966.tree)++((raw20UniformArc24Jobs88.map raw20UniformArc24Context2966.tree)++(raw20UniformArc24Jobs89.map raw20UniformArc24Context2966.tree))))++(((raw20UniformArc24Jobs90.map raw20UniformArc24Context2966.tree)++((raw20UniformArc24Jobs91.map raw20UniformArc24Context2966.tree)++(raw20UniformArc24Jobs92.map raw20UniformArc24Context2966.tree)))++((raw20UniformArc24Jobs93.map raw20UniformArc24Context2966.tree)++((raw20UniformArc24Jobs94.map raw20UniformArc24Context2966.tree)++[raw20ChunkNode4721]))))
def raw20ChunkNode2898 : AssignmentTree 48 := raw20UniformArc24Context2898.node ((raw20UniformArc24Jobs83.map raw20UniformArc24Context2898.tree)++(raw20UniformArc24Jobs84.map raw20UniformArc24Context2898.tree))
def raw20ChunkNode2897 : AssignmentTree 48 := raw20UniformArc24Context2897.node [raw20ChunkNode2898]
def raw20ChunkNode2896 : AssignmentTree 48 := raw20UniformArc24Context2896.node ([raw20ChunkNode2897]++(raw20UniformArc24Jobs82.map raw20UniformArc24Context2896.tree))
def raw20ChunkNode2892 : AssignmentTree 48 := raw20UniformArc24Context2892.node ((raw20UniformArc24Jobs81.map raw20UniformArc24Context2892.tree)++[raw20ChunkNode2896])
def raw20ChunkNode2814 : AssignmentTree 48 := raw20UniformArc24Context2814.node ((raw20UniformArc24Jobs79.map raw20UniformArc24Context2814.tree)++(raw20UniformArc24Jobs80.map raw20UniformArc24Context2814.tree))
def raw20ChunkNode2810 : AssignmentTree 48 := raw20UniformArc24Context2810.node ((raw20UniformArc24Jobs78.map raw20UniformArc24Context2810.tree)++[raw20ChunkNode2814])
def raw20ChunkNode2756 : AssignmentTree 48 := raw20UniformArc24Context2756.node ((raw20UniformArc24Jobs76.map raw20UniformArc24Context2756.tree)++(raw20UniformArc24Jobs77.map raw20UniformArc24Context2756.tree))
def raw20ChunkNode2752 : AssignmentTree 48 := raw20UniformArc24Context2752.node ((raw20UniformArc24Jobs75.map raw20UniformArc24Context2752.tree)++[raw20ChunkNode2756])
def raw20ChunkNode1538 : AssignmentTree 48 := raw20UniformArc24Context1538.node ((raw20UniformArc24Jobs72.map raw20UniformArc24Context1538.tree)++((raw20UniformArc24Jobs73.map raw20UniformArc24Context1538.tree)++(raw20UniformArc24Jobs74.map raw20UniformArc24Context1538.tree)))
def raw20ChunkNode1537 : AssignmentTree 48 := raw20UniformArc24Context1537.node [raw20ChunkNode1538]
def raw20ChunkNode1376 : AssignmentTree 48 := raw20UniformArc24Context1376.node (((raw20UniformArc24Jobs67.map raw20UniformArc24Context1376.tree)++(raw20UniformArc24Jobs68.map raw20UniformArc24Context1376.tree))++((raw20UniformArc24Jobs69.map raw20UniformArc24Context1376.tree)++((raw20UniformArc24Jobs70.map raw20UniformArc24Context1376.tree)++(raw20UniformArc24Jobs71.map raw20UniformArc24Context1376.tree))))
def raw20ChunkNode1375 : AssignmentTree 48 := raw20UniformArc24Context1375.node [raw20ChunkNode1376]
def raw20ChunkNode1330 : AssignmentTree 48 := raw20UniformArc24Context1330.node ((raw20UniformArc24Jobs65.map raw20UniformArc24Context1330.tree)++(raw20UniformArc24Jobs66.map raw20UniformArc24Context1330.tree))
def raw20ChunkNode1329 : AssignmentTree 48 := raw20UniformArc24Context1329.node [raw20ChunkNode1330]
def raw20ChunkNode1245 : AssignmentTree 48 := raw20UniformArc24Context1245.node ((raw20UniformArc24Jobs62.map raw20UniformArc24Context1245.tree)++((raw20UniformArc24Jobs63.map raw20UniformArc24Context1245.tree)++(raw20UniformArc24Jobs64.map raw20UniformArc24Context1245.tree)))
def raw20ChunkNode1244 : AssignmentTree 48 := raw20UniformArc24Context1244.node [raw20ChunkNode1245]
def raw20ChunkNode1163 : AssignmentTree 48 := raw20UniformArc24Context1163.node ((raw20UniformArc24Jobs59.map raw20UniformArc24Context1163.tree)++((raw20UniformArc24Jobs60.map raw20UniformArc24Context1163.tree)++(raw20UniformArc24Jobs61.map raw20UniformArc24Context1163.tree)))
def raw20ChunkNode1162 : AssignmentTree 48 := raw20UniformArc24Context1162.node [raw20ChunkNode1163]
def raw20ChunkNode1061 : AssignmentTree 48 := raw20UniformArc24Context1061.node ((raw20UniformArc24Jobs56.map raw20UniformArc24Context1061.tree)++((raw20UniformArc24Jobs57.map raw20UniformArc24Context1061.tree)++(raw20UniformArc24Jobs58.map raw20UniformArc24Context1061.tree)))
def raw20ChunkNode1060 : AssignmentTree 48 := raw20UniformArc24Context1060.node [raw20ChunkNode1061]
def raw20ChunkNode950 : AssignmentTree 48 := raw20UniformArc24Context950.node ((raw20UniformArc24Jobs53.map raw20UniformArc24Context950.tree)++((raw20UniformArc24Jobs54.map raw20UniformArc24Context950.tree)++(raw20UniformArc24Jobs55.map raw20UniformArc24Context950.tree)))
def raw20ChunkNode949 : AssignmentTree 48 := raw20UniformArc24Context949.node [raw20ChunkNode950]
def raw20ChunkNode833 : AssignmentTree 48 := raw20UniformArc24Context833.node (((raw20UniformArc24Jobs49.map raw20UniformArc24Context833.tree)++(raw20UniformArc24Jobs50.map raw20UniformArc24Context833.tree))++((raw20UniformArc24Jobs51.map raw20UniformArc24Context833.tree)++(raw20UniformArc24Jobs52.map raw20UniformArc24Context833.tree)))
def raw20ChunkNode832 : AssignmentTree 48 := raw20UniformArc24Context832.node [raw20ChunkNode833]
def raw20ChunkNode764 : AssignmentTree 48 := raw20UniformArc24Context764.node ((raw20UniformArc24Jobs47.map raw20UniformArc24Context764.tree)++(raw20UniformArc24Jobs48.map raw20UniformArc24Context764.tree))
def raw20ChunkNode763 : AssignmentTree 48 := raw20UniformArc24Context763.node [raw20ChunkNode764]
def raw20ChunkNode706 : AssignmentTree 48 := raw20UniformArc24Context706.node ((raw20UniformArc24Jobs45.map raw20UniformArc24Context706.tree)++(raw20UniformArc24Jobs46.map raw20UniformArc24Context706.tree))
def raw20ChunkNode705 : AssignmentTree 48 := raw20UniformArc24Context705.node [raw20ChunkNode706]
def raw20ChunkNode587 : AssignmentTree 48 := raw20UniformArc24Context587.node ((raw20UniformArc24Jobs43.map raw20UniformArc24Context587.tree)++(raw20UniformArc24Jobs44.map raw20UniformArc24Context587.tree))
def raw20ChunkNode586 : AssignmentTree 48 := raw20UniformArc24Context586.node [raw20ChunkNode587]
def raw20ChunkNode535 : AssignmentTree 48 := raw20UniformArc24Context535.node ((raw20UniformArc24Jobs41.map raw20UniformArc24Context535.tree)++(raw20UniformArc24Jobs42.map raw20UniformArc24Context535.tree))
def raw20ChunkNode534 : AssignmentTree 48 := raw20UniformArc24Context534.node [raw20ChunkNode535]
def raw20ChunkNode465 : AssignmentTree 48 := raw20UniformArc24Context465.node ((raw20UniformArc24Jobs39.map raw20UniformArc24Context465.tree)++(raw20UniformArc24Jobs40.map raw20UniformArc24Context465.tree))
def raw20ChunkNode464 : AssignmentTree 48 := raw20UniformArc24Context464.node [raw20ChunkNode465]
def raw20ChunkNode422 : AssignmentTree 48 := raw20UniformArc24Context422.node ((raw20UniformArc24Jobs37.map raw20UniformArc24Context422.tree)++(raw20UniformArc24Jobs38.map raw20UniformArc24Context422.tree))
def raw20ChunkNode421 : AssignmentTree 48 := raw20UniformArc24Context421.node [raw20ChunkNode422]
def raw20ChunkNode343 : AssignmentTree 48 := raw20UniformArc24Context343.node ((raw20UniformArc24Jobs34.map raw20UniformArc24Context343.tree)++((raw20UniformArc24Jobs35.map raw20UniformArc24Context343.tree)++(raw20UniformArc24Jobs36.map raw20UniformArc24Context343.tree)))
def raw20ChunkNode342 : AssignmentTree 48 := raw20UniformArc24Context342.node [raw20ChunkNode343]
def raw20ChunkNode300 : AssignmentTree 48 := raw20UniformArc24Context300.node ((raw20UniformArc24Jobs32.map raw20UniformArc24Context300.tree)++(raw20UniformArc24Jobs33.map raw20UniformArc24Context300.tree))
def raw20ChunkNode299 : AssignmentTree 48 := raw20UniformArc24Context299.node [raw20ChunkNode300]
def raw20ChunkNode25 : AssignmentTree 48 := raw20UniformArc24Context25.node ((((raw20UniformArc24Jobs24.map raw20UniformArc24Context25.tree)++(raw20UniformArc24Jobs25.map raw20UniformArc24Context25.tree))++((raw20UniformArc24Jobs26.map raw20UniformArc24Context25.tree)++(raw20UniformArc24Jobs27.map raw20UniformArc24Context25.tree)))++(((raw20UniformArc24Jobs28.map raw20UniformArc24Context25.tree)++(raw20UniformArc24Jobs29.map raw20UniformArc24Context25.tree))++((raw20UniformArc24Jobs30.map raw20UniformArc24Context25.tree)++(raw20UniformArc24Jobs31.map raw20UniformArc24Context25.tree))))
def raw20ChunkNode24 : AssignmentTree 48 := raw20UniformArc24Context24.node [raw20ChunkNode25]
def raw20ChunkNode23 : AssignmentTree 48 := raw20UniformArc24Context23.node (((([raw20ChunkNode24]++[raw20ChunkNode299])++([raw20ChunkNode342]++[raw20ChunkNode421]))++(([raw20ChunkNode464]++[raw20ChunkNode534])++([raw20ChunkNode586]++((raw20UniformArc24Jobs22.map raw20UniformArc24Context23.tree)++[raw20ChunkNode705]))))++((([raw20ChunkNode763]++(raw20UniformArc24Jobs23.map raw20UniformArc24Context23.tree))++([raw20ChunkNode832]++([raw20ChunkNode949]++[raw20ChunkNode1060])))++(([raw20ChunkNode1162]++[raw20ChunkNode1244])++([raw20ChunkNode1329]++([raw20ChunkNode1375]++[raw20ChunkNode1537])))))
def raw20ChunkNode2 : AssignmentTree 48 := raw20UniformArc24Context2.node ((raw20UniformArc24Jobs20.map raw20UniformArc24Context2.tree)++([raw20ChunkNode23]++(raw20UniformArc24Jobs21.map raw20UniformArc24Context2.tree)))
def raw20ChunkNode1 : AssignmentTree 48 := raw20UniformArc24Context1.node (((([raw20ChunkNode2]++(raw20UniformArc24Jobs1.map raw20UniformArc24Context1.tree))++((raw20UniformArc24Jobs2.map raw20UniformArc24Context1.tree)++((raw20UniformArc24Jobs3.map raw20UniformArc24Context1.tree)++(raw20UniformArc24Jobs4.map raw20UniformArc24Context1.tree))))++(((raw20UniformArc24Jobs5.map raw20UniformArc24Context1.tree)++((raw20UniformArc24Jobs6.map raw20UniformArc24Context1.tree)++(raw20UniformArc24Jobs7.map raw20UniformArc24Context1.tree)))++((raw20UniformArc24Jobs8.map raw20UniformArc24Context1.tree)++((raw20UniformArc24Jobs9.map raw20UniformArc24Context1.tree)++(raw20UniformArc24Jobs10.map raw20UniformArc24Context1.tree)))))++((((raw20UniformArc24Jobs11.map raw20UniformArc24Context1.tree)++((raw20UniformArc24Jobs12.map raw20UniformArc24Context1.tree)++(raw20UniformArc24Jobs13.map raw20UniformArc24Context1.tree)))++((raw20UniformArc24Jobs14.map raw20UniformArc24Context1.tree)++((raw20UniformArc24Jobs15.map raw20UniformArc24Context1.tree)++(raw20UniformArc24Jobs16.map raw20UniformArc24Context1.tree))))++(((raw20UniformArc24Jobs17.map raw20UniformArc24Context1.tree)++((raw20UniformArc24Jobs18.map raw20UniformArc24Context1.tree)++[raw20ChunkNode2752]))++([raw20ChunkNode2810]++((raw20UniformArc24Jobs19.map raw20UniformArc24Context1.tree)++[raw20ChunkNode2892])))))
def raw20ChunkNode0 : AssignmentTree 48 := raw20UniformArc24Context0.node ([raw20ChunkNode1]++([raw20ChunkNode2966]++(raw20UniformArc24Jobs0.map raw20UniformArc24Context0.tree)))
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
theorem raw20_chunk_children_0 : raw20UniformArc24Context0.c raw20ChunkNode0.children=true := by decide +kernel
theorem raw20_chunk_children_1 : raw20UniformArc24Context1.c raw20ChunkNode1.children=true := by decide +kernel
theorem raw20_chunk_children_2 : raw20UniformArc24Context2.c raw20ChunkNode2.children=true := by decide +kernel
theorem raw20_chunk_children_23 : raw20UniformArc24Context23.c raw20ChunkNode23.children=true := by decide +kernel
theorem raw20_chunk_children_24 : raw20UniformArc24Context24.c raw20ChunkNode24.children=true := by decide +kernel
theorem raw20_chunk_children_25 : raw20UniformArc24Context25.c raw20ChunkNode25.children=true := by decide +kernel
theorem raw20_chunk_children_299 : raw20UniformArc24Context299.c raw20ChunkNode299.children=true := by decide +kernel
theorem raw20_chunk_children_300 : raw20UniformArc24Context300.c raw20ChunkNode300.children=true := by decide +kernel
theorem raw20_chunk_children_342 : raw20UniformArc24Context342.c raw20ChunkNode342.children=true := by decide +kernel
theorem raw20_chunk_children_343 : raw20UniformArc24Context343.c raw20ChunkNode343.children=true := by decide +kernel
theorem raw20_chunk_children_421 : raw20UniformArc24Context421.c raw20ChunkNode421.children=true := by decide +kernel
theorem raw20_chunk_children_422 : raw20UniformArc24Context422.c raw20ChunkNode422.children=true := by decide +kernel
theorem raw20_chunk_children_464 : raw20UniformArc24Context464.c raw20ChunkNode464.children=true := by decide +kernel
theorem raw20_chunk_children_465 : raw20UniformArc24Context465.c raw20ChunkNode465.children=true := by decide +kernel
theorem raw20_chunk_children_534 : raw20UniformArc24Context534.c raw20ChunkNode534.children=true := by decide +kernel
theorem raw20_chunk_children_535 : raw20UniformArc24Context535.c raw20ChunkNode535.children=true := by decide +kernel
theorem raw20_chunk_children_586 : raw20UniformArc24Context586.c raw20ChunkNode586.children=true := by decide +kernel
theorem raw20_chunk_children_587 : raw20UniformArc24Context587.c raw20ChunkNode587.children=true := by decide +kernel
theorem raw20_chunk_children_705 : raw20UniformArc24Context705.c raw20ChunkNode705.children=true := by decide +kernel
theorem raw20_chunk_children_706 : raw20UniformArc24Context706.c raw20ChunkNode706.children=true := by decide +kernel
theorem raw20_chunk_children_763 : raw20UniformArc24Context763.c raw20ChunkNode763.children=true := by decide +kernel
theorem raw20_chunk_children_764 : raw20UniformArc24Context764.c raw20ChunkNode764.children=true := by decide +kernel
theorem raw20_chunk_children_832 : raw20UniformArc24Context832.c raw20ChunkNode832.children=true := by decide +kernel
theorem raw20_chunk_children_833 : raw20UniformArc24Context833.c raw20ChunkNode833.children=true := by decide +kernel
theorem raw20_chunk_children_949 : raw20UniformArc24Context949.c raw20ChunkNode949.children=true := by decide +kernel
theorem raw20_chunk_children_950 : raw20UniformArc24Context950.c raw20ChunkNode950.children=true := by decide +kernel
theorem raw20_chunk_children_1060 : raw20UniformArc24Context1060.c raw20ChunkNode1060.children=true := by decide +kernel
theorem raw20_chunk_children_1061 : raw20UniformArc24Context1061.c raw20ChunkNode1061.children=true := by decide +kernel
theorem raw20_chunk_children_1162 : raw20UniformArc24Context1162.c raw20ChunkNode1162.children=true := by decide +kernel
theorem raw20_chunk_children_1163 : raw20UniformArc24Context1163.c raw20ChunkNode1163.children=true := by decide +kernel
theorem raw20_chunk_children_1244 : raw20UniformArc24Context1244.c raw20ChunkNode1244.children=true := by decide +kernel
theorem raw20_chunk_children_1245 : raw20UniformArc24Context1245.c raw20ChunkNode1245.children=true := by decide +kernel
theorem raw20_chunk_children_1329 : raw20UniformArc24Context1329.c raw20ChunkNode1329.children=true := by decide +kernel
theorem raw20_chunk_children_1330 : raw20UniformArc24Context1330.c raw20ChunkNode1330.children=true := by decide +kernel
theorem raw20_chunk_children_1375 : raw20UniformArc24Context1375.c raw20ChunkNode1375.children=true := by decide +kernel
theorem raw20_chunk_children_1376 : raw20UniformArc24Context1376.c raw20ChunkNode1376.children=true := by decide +kernel
theorem raw20_chunk_children_1537 : raw20UniformArc24Context1537.c raw20ChunkNode1537.children=true := by decide +kernel
theorem raw20_chunk_children_1538 : raw20UniformArc24Context1538.c raw20ChunkNode1538.children=true := by decide +kernel
theorem raw20_chunk_children_2752 : raw20UniformArc24Context2752.c raw20ChunkNode2752.children=true := by decide +kernel
theorem raw20_chunk_children_2756 : raw20UniformArc24Context2756.c raw20ChunkNode2756.children=true := by decide +kernel
theorem raw20_chunk_children_2810 : raw20UniformArc24Context2810.c raw20ChunkNode2810.children=true := by decide +kernel
theorem raw20_chunk_children_2814 : raw20UniformArc24Context2814.c raw20ChunkNode2814.children=true := by decide +kernel
theorem raw20_chunk_children_2892 : raw20UniformArc24Context2892.c raw20ChunkNode2892.children=true := by decide +kernel
theorem raw20_chunk_children_2896 : raw20UniformArc24Context2896.c raw20ChunkNode2896.children=true := by decide +kernel
theorem raw20_chunk_children_2897 : raw20UniformArc24Context2897.c raw20ChunkNode2897.children=true := by decide +kernel
theorem raw20_chunk_children_2898 : raw20UniformArc24Context2898.c raw20ChunkNode2898.children=true := by decide +kernel
theorem raw20_chunk_children_2966 : raw20UniformArc24Context2966.c raw20ChunkNode2966.children=true := by decide +kernel
theorem raw20_chunk_children_2967 : raw20UniformArc24Context2967.c raw20ChunkNode2967.children=true := by decide +kernel
theorem raw20_chunk_children_2968 : raw20UniformArc24Context2968.c raw20ChunkNode2968.children=true := by decide +kernel
theorem raw20_chunk_children_2969 : raw20UniformArc24Context2969.c raw20ChunkNode2969.children=true := by decide +kernel
theorem raw20_chunk_children_2970 : raw20UniformArc24Context2970.c raw20ChunkNode2970.children=true := by decide +kernel
theorem raw20_chunk_children_3174 : raw20UniformArc24Context3174.c raw20ChunkNode3174.children=true := by decide +kernel
theorem raw20_chunk_children_3175 : raw20UniformArc24Context3175.c raw20ChunkNode3175.children=true := by decide +kernel
theorem raw20_chunk_children_3223 : raw20UniformArc24Context3223.c raw20ChunkNode3223.children=true := by decide +kernel
theorem raw20_chunk_children_3224 : raw20UniformArc24Context3224.c raw20ChunkNode3224.children=true := by decide +kernel
theorem raw20_chunk_children_3272 : raw20UniformArc24Context3272.c raw20ChunkNode3272.children=true := by decide +kernel
theorem raw20_chunk_children_3273 : raw20UniformArc24Context3273.c raw20ChunkNode3273.children=true := by decide +kernel
theorem raw20_chunk_children_3431 : raw20UniformArc24Context3431.c raw20ChunkNode3431.children=true := by decide +kernel
theorem raw20_chunk_children_3432 : raw20UniformArc24Context3432.c raw20ChunkNode3432.children=true := by decide +kernel
theorem raw20_chunk_children_3536 : raw20UniformArc24Context3536.c raw20ChunkNode3536.children=true := by decide +kernel
theorem raw20_chunk_children_3537 : raw20UniformArc24Context3537.c raw20ChunkNode3537.children=true := by decide +kernel
theorem raw20_chunk_children_3641 : raw20UniformArc24Context3641.c raw20ChunkNode3641.children=true := by decide +kernel
theorem raw20_chunk_children_3642 : raw20UniformArc24Context3642.c raw20ChunkNode3642.children=true := by decide +kernel
theorem raw20_chunk_children_3734 : raw20UniformArc24Context3734.c raw20ChunkNode3734.children=true := by decide +kernel
theorem raw20_chunk_children_3735 : raw20UniformArc24Context3735.c raw20ChunkNode3735.children=true := by decide +kernel
theorem raw20_chunk_children_3813 : raw20UniformArc24Context3813.c raw20ChunkNode3813.children=true := by decide +kernel
theorem raw20_chunk_children_3814 : raw20UniformArc24Context3814.c raw20ChunkNode3814.children=true := by decide +kernel
theorem raw20_chunk_children_3892 : raw20UniformArc24Context3892.c raw20ChunkNode3892.children=true := by decide +kernel
theorem raw20_chunk_children_3893 : raw20UniformArc24Context3893.c raw20ChunkNode3893.children=true := by decide +kernel
theorem raw20_chunk_children_3935 : raw20UniformArc24Context3935.c raw20ChunkNode3935.children=true := by decide +kernel
theorem raw20_chunk_children_3936 : raw20UniformArc24Context3936.c raw20ChunkNode3936.children=true := by decide +kernel
theorem raw20_chunk_children_4073 : raw20UniformArc24Context4073.c raw20ChunkNode4073.children=true := by decide +kernel
theorem raw20_chunk_children_4074 : raw20UniformArc24Context4074.c raw20ChunkNode4074.children=true := by decide +kernel
theorem raw20_chunk_children_4721 : raw20UniformArc24Context4721.c raw20ChunkNode4721.children=true := by decide +kernel
theorem raw20_chunk_children_4722 : raw20UniformArc24Context4722.c raw20ChunkNode4722.children=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw20_six_checked_0 : raw20UniformArc24Context0.check raw20UniformArc24Jobs0=true := by decide +kernel
theorem raw20_six_checked_1 : raw20UniformArc24Context1.check raw20UniformArc24Jobs1=true := by decide +kernel
theorem raw20_six_checked_2 : raw20UniformArc24Context1.check raw20UniformArc24Jobs2=true := by decide +kernel
theorem raw20_six_checked_3 : raw20UniformArc24Context1.check raw20UniformArc24Jobs3=true := by decide +kernel
theorem raw20_six_checked_4 : raw20UniformArc24Context1.check raw20UniformArc24Jobs4=true := by decide +kernel
theorem raw20_six_checked_5 : raw20UniformArc24Context1.check raw20UniformArc24Jobs5=true := by decide +kernel
theorem raw20_six_checked_6 : raw20UniformArc24Context1.check raw20UniformArc24Jobs6=true := by decide +kernel
theorem raw20_six_checked_7 : raw20UniformArc24Context1.check raw20UniformArc24Jobs7=true := by decide +kernel
theorem raw20_six_checked_8 : raw20UniformArc24Context1.check raw20UniformArc24Jobs8=true := by decide +kernel
theorem raw20_six_checked_9 : raw20UniformArc24Context1.check raw20UniformArc24Jobs9=true := by decide +kernel
theorem raw20_six_checked_10 : raw20UniformArc24Context1.check raw20UniformArc24Jobs10=true := by decide +kernel
theorem raw20_six_checked_11 : raw20UniformArc24Context1.check raw20UniformArc24Jobs11=true := by decide +kernel
theorem raw20_six_checked_12 : raw20UniformArc24Context1.check raw20UniformArc24Jobs12=true := by decide +kernel
theorem raw20_six_checked_13 : raw20UniformArc24Context1.check raw20UniformArc24Jobs13=true := by decide +kernel
theorem raw20_six_checked_14 : raw20UniformArc24Context1.check raw20UniformArc24Jobs14=true := by decide +kernel
theorem raw20_six_checked_15 : raw20UniformArc24Context1.check raw20UniformArc24Jobs15=true := by decide +kernel
theorem raw20_six_checked_16 : raw20UniformArc24Context1.check raw20UniformArc24Jobs16=true := by decide +kernel
theorem raw20_six_checked_17 : raw20UniformArc24Context1.check raw20UniformArc24Jobs17=true := by decide +kernel
theorem raw20_six_checked_18 : raw20UniformArc24Context1.check raw20UniformArc24Jobs18=true := by decide +kernel
theorem raw20_six_checked_19 : raw20UniformArc24Context1.check raw20UniformArc24Jobs19=true := by decide +kernel
theorem raw20_six_checked_20 : raw20UniformArc24Context2.check raw20UniformArc24Jobs20=true := by decide +kernel
theorem raw20_six_checked_21 : raw20UniformArc24Context2.check raw20UniformArc24Jobs21=true := by decide +kernel
theorem raw20_six_checked_22 : raw20UniformArc24Context23.check raw20UniformArc24Jobs22=true := by decide +kernel
theorem raw20_six_checked_23 : raw20UniformArc24Context23.check raw20UniformArc24Jobs23=true := by decide +kernel
theorem raw20_six_checked_24 : raw20UniformArc24Context25.check raw20UniformArc24Jobs24=true := by decide +kernel
theorem raw20_six_checked_25 : raw20UniformArc24Context25.check raw20UniformArc24Jobs25=true := by decide +kernel
theorem raw20_six_checked_26 : raw20UniformArc24Context25.check raw20UniformArc24Jobs26=true := by decide +kernel
theorem raw20_six_checked_27 : raw20UniformArc24Context25.check raw20UniformArc24Jobs27=true := by decide +kernel
theorem raw20_six_checked_28 : raw20UniformArc24Context25.check raw20UniformArc24Jobs28=true := by decide +kernel
theorem raw20_six_checked_29 : raw20UniformArc24Context25.check raw20UniformArc24Jobs29=true := by decide +kernel
theorem raw20_six_checked_30 : raw20UniformArc24Context25.check raw20UniformArc24Jobs30=true := by decide +kernel
theorem raw20_six_checked_31 : raw20UniformArc24Context25.check raw20UniformArc24Jobs31=true := by decide +kernel
theorem raw20_six_checked_32 : raw20UniformArc24Context300.check raw20UniformArc24Jobs32=true := by decide +kernel
theorem raw20_six_checked_33 : raw20UniformArc24Context300.check raw20UniformArc24Jobs33=true := by decide +kernel
theorem raw20_six_checked_34 : raw20UniformArc24Context343.check raw20UniformArc24Jobs34=true := by decide +kernel
theorem raw20_six_checked_35 : raw20UniformArc24Context343.check raw20UniformArc24Jobs35=true := by decide +kernel
theorem raw20_six_checked_36 : raw20UniformArc24Context343.check raw20UniformArc24Jobs36=true := by decide +kernel
theorem raw20_six_checked_37 : raw20UniformArc24Context422.check raw20UniformArc24Jobs37=true := by decide +kernel
theorem raw20_six_checked_38 : raw20UniformArc24Context422.check raw20UniformArc24Jobs38=true := by decide +kernel
theorem raw20_six_checked_39 : raw20UniformArc24Context465.check raw20UniformArc24Jobs39=true := by decide +kernel
theorem raw20_six_checked_40 : raw20UniformArc24Context465.check raw20UniformArc24Jobs40=true := by decide +kernel
theorem raw20_six_checked_41 : raw20UniformArc24Context535.check raw20UniformArc24Jobs41=true := by decide +kernel
theorem raw20_six_checked_42 : raw20UniformArc24Context535.check raw20UniformArc24Jobs42=true := by decide +kernel
theorem raw20_six_checked_43 : raw20UniformArc24Context587.check raw20UniformArc24Jobs43=true := by decide +kernel
theorem raw20_six_checked_44 : raw20UniformArc24Context587.check raw20UniformArc24Jobs44=true := by decide +kernel
theorem raw20_six_checked_45 : raw20UniformArc24Context706.check raw20UniformArc24Jobs45=true := by decide +kernel
theorem raw20_six_checked_46 : raw20UniformArc24Context706.check raw20UniformArc24Jobs46=true := by decide +kernel
theorem raw20_six_checked_47 : raw20UniformArc24Context764.check raw20UniformArc24Jobs47=true := by decide +kernel
theorem raw20_six_checked_48 : raw20UniformArc24Context764.check raw20UniformArc24Jobs48=true := by decide +kernel
theorem raw20_six_checked_49 : raw20UniformArc24Context833.check raw20UniformArc24Jobs49=true := by decide +kernel
theorem raw20_six_checked_50 : raw20UniformArc24Context833.check raw20UniformArc24Jobs50=true := by decide +kernel
theorem raw20_six_checked_51 : raw20UniformArc24Context833.check raw20UniformArc24Jobs51=true := by decide +kernel
theorem raw20_six_checked_52 : raw20UniformArc24Context833.check raw20UniformArc24Jobs52=true := by decide +kernel
theorem raw20_six_checked_53 : raw20UniformArc24Context950.check raw20UniformArc24Jobs53=true := by decide +kernel
theorem raw20_six_checked_54 : raw20UniformArc24Context950.check raw20UniformArc24Jobs54=true := by decide +kernel
theorem raw20_six_checked_55 : raw20UniformArc24Context950.check raw20UniformArc24Jobs55=true := by decide +kernel
theorem raw20_six_checked_56 : raw20UniformArc24Context1061.check raw20UniformArc24Jobs56=true := by decide +kernel
theorem raw20_six_checked_57 : raw20UniformArc24Context1061.check raw20UniformArc24Jobs57=true := by decide +kernel
theorem raw20_six_checked_58 : raw20UniformArc24Context1061.check raw20UniformArc24Jobs58=true := by decide +kernel
theorem raw20_six_checked_59 : raw20UniformArc24Context1163.check raw20UniformArc24Jobs59=true := by decide +kernel
theorem raw20_six_checked_60 : raw20UniformArc24Context1163.check raw20UniformArc24Jobs60=true := by decide +kernel
theorem raw20_six_checked_61 : raw20UniformArc24Context1163.check raw20UniformArc24Jobs61=true := by decide +kernel
theorem raw20_six_checked_62 : raw20UniformArc24Context1245.check raw20UniformArc24Jobs62=true := by decide +kernel
theorem raw20_six_checked_63 : raw20UniformArc24Context1245.check raw20UniformArc24Jobs63=true := by decide +kernel
theorem raw20_six_checked_64 : raw20UniformArc24Context1245.check raw20UniformArc24Jobs64=true := by decide +kernel
theorem raw20_six_checked_65 : raw20UniformArc24Context1330.check raw20UniformArc24Jobs65=true := by decide +kernel
theorem raw20_six_checked_66 : raw20UniformArc24Context1330.check raw20UniformArc24Jobs66=true := by decide +kernel
theorem raw20_six_checked_67 : raw20UniformArc24Context1376.check raw20UniformArc24Jobs67=true := by decide +kernel
theorem raw20_six_checked_68 : raw20UniformArc24Context1376.check raw20UniformArc24Jobs68=true := by decide +kernel
theorem raw20_six_checked_69 : raw20UniformArc24Context1376.check raw20UniformArc24Jobs69=true := by decide +kernel
theorem raw20_six_checked_70 : raw20UniformArc24Context1376.check raw20UniformArc24Jobs70=true := by decide +kernel
theorem raw20_six_checked_71 : raw20UniformArc24Context1376.check raw20UniformArc24Jobs71=true := by decide +kernel
theorem raw20_six_checked_72 : raw20UniformArc24Context1538.check raw20UniformArc24Jobs72=true := by decide +kernel
theorem raw20_six_checked_73 : raw20UniformArc24Context1538.check raw20UniformArc24Jobs73=true := by decide +kernel
theorem raw20_six_checked_74 : raw20UniformArc24Context1538.check raw20UniformArc24Jobs74=true := by decide +kernel
theorem raw20_six_checked_75 : raw20UniformArc24Context2752.check raw20UniformArc24Jobs75=true := by decide +kernel
theorem raw20_six_checked_76 : raw20UniformArc24Context2756.check raw20UniformArc24Jobs76=true := by decide +kernel
theorem raw20_six_checked_77 : raw20UniformArc24Context2756.check raw20UniformArc24Jobs77=true := by decide +kernel
theorem raw20_six_checked_78 : raw20UniformArc24Context2810.check raw20UniformArc24Jobs78=true := by decide +kernel
theorem raw20_six_checked_79 : raw20UniformArc24Context2814.check raw20UniformArc24Jobs79=true := by decide +kernel
theorem raw20_six_checked_80 : raw20UniformArc24Context2814.check raw20UniformArc24Jobs80=true := by decide +kernel
theorem raw20_six_checked_81 : raw20UniformArc24Context2892.check raw20UniformArc24Jobs81=true := by decide +kernel
theorem raw20_six_checked_82 : raw20UniformArc24Context2896.check raw20UniformArc24Jobs82=true := by decide +kernel
theorem raw20_six_checked_83 : raw20UniformArc24Context2898.check raw20UniformArc24Jobs83=true := by decide +kernel
theorem raw20_six_checked_84 : raw20UniformArc24Context2898.check raw20UniformArc24Jobs84=true := by decide +kernel
theorem raw20_six_checked_85 : raw20UniformArc24Context2966.check raw20UniformArc24Jobs85=true := by decide +kernel
theorem raw20_six_checked_86 : raw20UniformArc24Context2966.check raw20UniformArc24Jobs86=true := by decide +kernel
theorem raw20_six_checked_87 : raw20UniformArc24Context2966.check raw20UniformArc24Jobs87=true := by decide +kernel
theorem raw20_six_checked_88 : raw20UniformArc24Context2966.check raw20UniformArc24Jobs88=true := by decide +kernel
theorem raw20_six_checked_89 : raw20UniformArc24Context2966.check raw20UniformArc24Jobs89=true := by decide +kernel
theorem raw20_six_checked_90 : raw20UniformArc24Context2966.check raw20UniformArc24Jobs90=true := by decide +kernel
theorem raw20_six_checked_91 : raw20UniformArc24Context2966.check raw20UniformArc24Jobs91=true := by decide +kernel
theorem raw20_six_checked_92 : raw20UniformArc24Context2966.check raw20UniformArc24Jobs92=true := by decide +kernel
theorem raw20_six_checked_93 : raw20UniformArc24Context2966.check raw20UniformArc24Jobs93=true := by decide +kernel
theorem raw20_six_checked_94 : raw20UniformArc24Context2966.check raw20UniformArc24Jobs94=true := by decide +kernel
theorem raw20_six_checked_95 : raw20UniformArc24Context2968.check raw20UniformArc24Jobs95=true := by decide +kernel
theorem raw20_six_checked_96 : raw20UniformArc24Context2968.check raw20UniformArc24Jobs96=true := by decide +kernel
theorem raw20_six_checked_97 : raw20UniformArc24Context2968.check raw20UniformArc24Jobs97=true := by decide +kernel
theorem raw20_six_checked_98 : raw20UniformArc24Context2968.check raw20UniformArc24Jobs98=true := by decide +kernel
theorem raw20_six_checked_99 : raw20UniformArc24Context2970.check raw20UniformArc24Jobs99=true := by decide +kernel
theorem raw20_six_checked_100 : raw20UniformArc24Context2970.check raw20UniformArc24Jobs100=true := by decide +kernel
theorem raw20_six_checked_101 : raw20UniformArc24Context2970.check raw20UniformArc24Jobs101=true := by decide +kernel
theorem raw20_six_checked_102 : raw20UniformArc24Context2970.check raw20UniformArc24Jobs102=true := by decide +kernel
theorem raw20_six_checked_103 : raw20UniformArc24Context2970.check raw20UniformArc24Jobs103=true := by decide +kernel
theorem raw20_six_checked_104 : raw20UniformArc24Context3175.check raw20UniformArc24Jobs104=true := by decide +kernel
theorem raw20_six_checked_105 : raw20UniformArc24Context3175.check raw20UniformArc24Jobs105=true := by decide +kernel
theorem raw20_six_checked_106 : raw20UniformArc24Context3224.check raw20UniformArc24Jobs106=true := by decide +kernel
theorem raw20_six_checked_107 : raw20UniformArc24Context3224.check raw20UniformArc24Jobs107=true := by decide +kernel
theorem raw20_six_checked_108 : raw20UniformArc24Context3273.check raw20UniformArc24Jobs108=true := by decide +kernel
theorem raw20_six_checked_109 : raw20UniformArc24Context3273.check raw20UniformArc24Jobs109=true := by decide +kernel
theorem raw20_six_checked_110 : raw20UniformArc24Context3432.check raw20UniformArc24Jobs110=true := by decide +kernel
theorem raw20_six_checked_111 : raw20UniformArc24Context3432.check raw20UniformArc24Jobs111=true := by decide +kernel
theorem raw20_six_checked_112 : raw20UniformArc24Context3432.check raw20UniformArc24Jobs112=true := by decide +kernel
theorem raw20_six_checked_113 : raw20UniformArc24Context3537.check raw20UniformArc24Jobs113=true := by decide +kernel
theorem raw20_six_checked_114 : raw20UniformArc24Context3537.check raw20UniformArc24Jobs114=true := by decide +kernel
theorem raw20_six_checked_115 : raw20UniformArc24Context3537.check raw20UniformArc24Jobs115=true := by decide +kernel
theorem raw20_six_checked_116 : raw20UniformArc24Context3642.check raw20UniformArc24Jobs116=true := by decide +kernel
theorem raw20_six_checked_117 : raw20UniformArc24Context3642.check raw20UniformArc24Jobs117=true := by decide +kernel
theorem raw20_six_checked_118 : raw20UniformArc24Context3642.check raw20UniformArc24Jobs118=true := by decide +kernel
theorem raw20_six_checked_119 : raw20UniformArc24Context3735.check raw20UniformArc24Jobs119=true := by decide +kernel
theorem raw20_six_checked_120 : raw20UniformArc24Context3735.check raw20UniformArc24Jobs120=true := by decide +kernel
theorem raw20_six_checked_121 : raw20UniformArc24Context3814.check raw20UniformArc24Jobs121=true := by decide +kernel
theorem raw20_six_checked_122 : raw20UniformArc24Context3814.check raw20UniformArc24Jobs122=true := by decide +kernel
theorem raw20_six_checked_123 : raw20UniformArc24Context3893.check raw20UniformArc24Jobs123=true := by decide +kernel
theorem raw20_six_checked_124 : raw20UniformArc24Context3893.check raw20UniformArc24Jobs124=true := by decide +kernel
theorem raw20_six_checked_125 : raw20UniformArc24Context3936.check raw20UniformArc24Jobs125=true := by decide +kernel
theorem raw20_six_checked_126 : raw20UniformArc24Context3936.check raw20UniformArc24Jobs126=true := by decide +kernel
theorem raw20_six_checked_127 : raw20UniformArc24Context3936.check raw20UniformArc24Jobs127=true := by decide +kernel
theorem raw20_six_checked_128 : raw20UniformArc24Context3936.check raw20UniformArc24Jobs128=true := by decide +kernel
theorem raw20_six_checked_129 : raw20UniformArc24Context4074.check raw20UniformArc24Jobs129=true := by decide +kernel
theorem raw20_six_checked_130 : raw20UniformArc24Context4074.check raw20UniformArc24Jobs130=true := by decide +kernel
theorem raw20_six_checked_131 : raw20UniformArc24Context4074.check raw20UniformArc24Jobs131=true := by decide +kernel
theorem raw20_six_checked_132 : raw20UniformArc24Context4722.check raw20UniformArc24Jobs132=true := by decide +kernel
theorem raw20_six_checked_133 : raw20UniformArc24Context4722.check raw20UniformArc24Jobs133=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw20_chunk_evidence_4722 : raw20UniformArc24Context4722.E raw20ChunkNode4722 :=
  PatternContext.step (ctx:=raw20UniformArc24Context4722) raw20_chunk_children_4722 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_132) (PatternContext.evidence raw20_six_checked_133))
theorem raw20_chunk_evidence_4721 : raw20UniformArc24Context4721.E raw20ChunkNode4721 :=
  PatternContext.step (ctx:=raw20UniformArc24Context4721) raw20_chunk_children_4721 (refinementEvidence_singleton raw20_chunk_evidence_4722)
theorem raw20_chunk_evidence_4074 : raw20UniformArc24Context4074.E raw20ChunkNode4074 :=
  PatternContext.step (ctx:=raw20UniformArc24Context4074) raw20_chunk_children_4074 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_129) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_130) (PatternContext.evidence raw20_six_checked_131)))
theorem raw20_chunk_evidence_4073 : raw20UniformArc24Context4073.E raw20ChunkNode4073 :=
  PatternContext.step (ctx:=raw20UniformArc24Context4073) raw20_chunk_children_4073 (refinementEvidence_singleton raw20_chunk_evidence_4074)
theorem raw20_chunk_evidence_3936 : raw20UniformArc24Context3936.E raw20ChunkNode3936 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3936) raw20_chunk_children_3936 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_six_checked_125) (PatternContext.evidence raw20_six_checked_126)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_127) (PatternContext.evidence raw20_six_checked_128)))
theorem raw20_chunk_evidence_3935 : raw20UniformArc24Context3935.E raw20ChunkNode3935 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3935) raw20_chunk_children_3935 (refinementEvidence_singleton raw20_chunk_evidence_3936)
theorem raw20_chunk_evidence_3893 : raw20UniformArc24Context3893.E raw20ChunkNode3893 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3893) raw20_chunk_children_3893 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_123) (PatternContext.evidence raw20_six_checked_124))
theorem raw20_chunk_evidence_3892 : raw20UniformArc24Context3892.E raw20ChunkNode3892 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3892) raw20_chunk_children_3892 (refinementEvidence_singleton raw20_chunk_evidence_3893)
theorem raw20_chunk_evidence_3814 : raw20UniformArc24Context3814.E raw20ChunkNode3814 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3814) raw20_chunk_children_3814 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_121) (PatternContext.evidence raw20_six_checked_122))
theorem raw20_chunk_evidence_3813 : raw20UniformArc24Context3813.E raw20ChunkNode3813 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3813) raw20_chunk_children_3813 (refinementEvidence_singleton raw20_chunk_evidence_3814)
theorem raw20_chunk_evidence_3735 : raw20UniformArc24Context3735.E raw20ChunkNode3735 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3735) raw20_chunk_children_3735 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_119) (PatternContext.evidence raw20_six_checked_120))
theorem raw20_chunk_evidence_3734 : raw20UniformArc24Context3734.E raw20ChunkNode3734 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3734) raw20_chunk_children_3734 (refinementEvidence_singleton raw20_chunk_evidence_3735)
theorem raw20_chunk_evidence_3642 : raw20UniformArc24Context3642.E raw20ChunkNode3642 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3642) raw20_chunk_children_3642 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_116) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_117) (PatternContext.evidence raw20_six_checked_118)))
theorem raw20_chunk_evidence_3641 : raw20UniformArc24Context3641.E raw20ChunkNode3641 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3641) raw20_chunk_children_3641 (refinementEvidence_singleton raw20_chunk_evidence_3642)
theorem raw20_chunk_evidence_3537 : raw20UniformArc24Context3537.E raw20ChunkNode3537 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3537) raw20_chunk_children_3537 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_113) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_114) (PatternContext.evidence raw20_six_checked_115)))
theorem raw20_chunk_evidence_3536 : raw20UniformArc24Context3536.E raw20ChunkNode3536 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3536) raw20_chunk_children_3536 (refinementEvidence_singleton raw20_chunk_evidence_3537)
theorem raw20_chunk_evidence_3432 : raw20UniformArc24Context3432.E raw20ChunkNode3432 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3432) raw20_chunk_children_3432 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_110) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_111) (PatternContext.evidence raw20_six_checked_112)))
theorem raw20_chunk_evidence_3431 : raw20UniformArc24Context3431.E raw20ChunkNode3431 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3431) raw20_chunk_children_3431 (refinementEvidence_singleton raw20_chunk_evidence_3432)
theorem raw20_chunk_evidence_3273 : raw20UniformArc24Context3273.E raw20ChunkNode3273 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3273) raw20_chunk_children_3273 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_108) (PatternContext.evidence raw20_six_checked_109))
theorem raw20_chunk_evidence_3272 : raw20UniformArc24Context3272.E raw20ChunkNode3272 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3272) raw20_chunk_children_3272 (refinementEvidence_singleton raw20_chunk_evidence_3273)
theorem raw20_chunk_evidence_3224 : raw20UniformArc24Context3224.E raw20ChunkNode3224 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3224) raw20_chunk_children_3224 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_106) (PatternContext.evidence raw20_six_checked_107))
theorem raw20_chunk_evidence_3223 : raw20UniformArc24Context3223.E raw20ChunkNode3223 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3223) raw20_chunk_children_3223 (refinementEvidence_singleton raw20_chunk_evidence_3224)
theorem raw20_chunk_evidence_3175 : raw20UniformArc24Context3175.E raw20ChunkNode3175 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3175) raw20_chunk_children_3175 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_104) (PatternContext.evidence raw20_six_checked_105))
theorem raw20_chunk_evidence_3174 : raw20UniformArc24Context3174.E raw20ChunkNode3174 :=
  PatternContext.step (ctx:=raw20UniformArc24Context3174) raw20_chunk_children_3174 (refinementEvidence_singleton raw20_chunk_evidence_3175)
theorem raw20_chunk_evidence_2970 : raw20UniformArc24Context2970.E raw20ChunkNode2970 :=
  PatternContext.step (ctx:=raw20UniformArc24Context2970) raw20_chunk_children_2970 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_six_checked_99) (PatternContext.evidence raw20_six_checked_100)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_101) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_102) (PatternContext.evidence raw20_six_checked_103))))
theorem raw20_chunk_evidence_2969 : raw20UniformArc24Context2969.E raw20ChunkNode2969 :=
  PatternContext.step (ctx:=raw20UniformArc24Context2969) raw20_chunk_children_2969 (refinementEvidence_singleton raw20_chunk_evidence_2970)
theorem raw20_chunk_evidence_2968 : raw20UniformArc24Context2968.E raw20ChunkNode2968 :=
  PatternContext.step (ctx:=raw20UniformArc24Context2968) raw20_chunk_children_2968 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2969) (PatternContext.evidence raw20_six_checked_95)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3174) (refinementEvidence_singleton raw20_chunk_evidence_3223))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3272) (PatternContext.evidence raw20_six_checked_96)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_97) (PatternContext.evidence raw20_six_checked_98)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3431) (refinementEvidence_singleton raw20_chunk_evidence_3536)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3641) (refinementEvidence_singleton raw20_chunk_evidence_3734))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3813) (refinementEvidence_singleton raw20_chunk_evidence_3892)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3935) (refinementEvidence_singleton raw20_chunk_evidence_4073)))))
theorem raw20_chunk_evidence_2967 : raw20UniformArc24Context2967.E raw20ChunkNode2967 :=
  PatternContext.step (ctx:=raw20UniformArc24Context2967) raw20_chunk_children_2967 (refinementEvidence_singleton raw20_chunk_evidence_2968)
theorem raw20_chunk_evidence_2966 : raw20UniformArc24Context2966.E raw20ChunkNode2966 :=
  PatternContext.step (ctx:=raw20UniformArc24Context2966) raw20_chunk_children_2966 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2967) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_85) (PatternContext.evidence raw20_six_checked_86))) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_87) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_88) (PatternContext.evidence raw20_six_checked_89)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_six_checked_90) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_91) (PatternContext.evidence raw20_six_checked_92))) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_93) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_94) (refinementEvidence_singleton raw20_chunk_evidence_4721)))))
theorem raw20_chunk_evidence_2898 : raw20UniformArc24Context2898.E raw20ChunkNode2898 :=
  PatternContext.step (ctx:=raw20UniformArc24Context2898) raw20_chunk_children_2898 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_83) (PatternContext.evidence raw20_six_checked_84))
theorem raw20_chunk_evidence_2897 : raw20UniformArc24Context2897.E raw20ChunkNode2897 :=
  PatternContext.step (ctx:=raw20UniformArc24Context2897) raw20_chunk_children_2897 (refinementEvidence_singleton raw20_chunk_evidence_2898)
theorem raw20_chunk_evidence_2896 : raw20UniformArc24Context2896.E raw20ChunkNode2896 :=
  PatternContext.step (ctx:=raw20UniformArc24Context2896) raw20_chunk_children_2896 (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2897) (PatternContext.evidence raw20_six_checked_82))
theorem raw20_chunk_evidence_2892 : raw20UniformArc24Context2892.E raw20ChunkNode2892 :=
  PatternContext.step (ctx:=raw20UniformArc24Context2892) raw20_chunk_children_2892 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_81) (refinementEvidence_singleton raw20_chunk_evidence_2896))
theorem raw20_chunk_evidence_2814 : raw20UniformArc24Context2814.E raw20ChunkNode2814 :=
  PatternContext.step (ctx:=raw20UniformArc24Context2814) raw20_chunk_children_2814 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_79) (PatternContext.evidence raw20_six_checked_80))
theorem raw20_chunk_evidence_2810 : raw20UniformArc24Context2810.E raw20ChunkNode2810 :=
  PatternContext.step (ctx:=raw20UniformArc24Context2810) raw20_chunk_children_2810 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_78) (refinementEvidence_singleton raw20_chunk_evidence_2814))
theorem raw20_chunk_evidence_2756 : raw20UniformArc24Context2756.E raw20ChunkNode2756 :=
  PatternContext.step (ctx:=raw20UniformArc24Context2756) raw20_chunk_children_2756 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_76) (PatternContext.evidence raw20_six_checked_77))
theorem raw20_chunk_evidence_2752 : raw20UniformArc24Context2752.E raw20ChunkNode2752 :=
  PatternContext.step (ctx:=raw20UniformArc24Context2752) raw20_chunk_children_2752 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_75) (refinementEvidence_singleton raw20_chunk_evidence_2756))
theorem raw20_chunk_evidence_1538 : raw20UniformArc24Context1538.E raw20ChunkNode1538 :=
  PatternContext.step (ctx:=raw20UniformArc24Context1538) raw20_chunk_children_1538 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_72) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_73) (PatternContext.evidence raw20_six_checked_74)))
theorem raw20_chunk_evidence_1537 : raw20UniformArc24Context1537.E raw20ChunkNode1537 :=
  PatternContext.step (ctx:=raw20UniformArc24Context1537) raw20_chunk_children_1537 (refinementEvidence_singleton raw20_chunk_evidence_1538)
theorem raw20_chunk_evidence_1376 : raw20UniformArc24Context1376.E raw20ChunkNode1376 :=
  PatternContext.step (ctx:=raw20UniformArc24Context1376) raw20_chunk_children_1376 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_six_checked_67) (PatternContext.evidence raw20_six_checked_68)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_69) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_70) (PatternContext.evidence raw20_six_checked_71))))
theorem raw20_chunk_evidence_1375 : raw20UniformArc24Context1375.E raw20ChunkNode1375 :=
  PatternContext.step (ctx:=raw20UniformArc24Context1375) raw20_chunk_children_1375 (refinementEvidence_singleton raw20_chunk_evidence_1376)
theorem raw20_chunk_evidence_1330 : raw20UniformArc24Context1330.E raw20ChunkNode1330 :=
  PatternContext.step (ctx:=raw20UniformArc24Context1330) raw20_chunk_children_1330 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_65) (PatternContext.evidence raw20_six_checked_66))
theorem raw20_chunk_evidence_1329 : raw20UniformArc24Context1329.E raw20ChunkNode1329 :=
  PatternContext.step (ctx:=raw20UniformArc24Context1329) raw20_chunk_children_1329 (refinementEvidence_singleton raw20_chunk_evidence_1330)
theorem raw20_chunk_evidence_1245 : raw20UniformArc24Context1245.E raw20ChunkNode1245 :=
  PatternContext.step (ctx:=raw20UniformArc24Context1245) raw20_chunk_children_1245 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_62) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_63) (PatternContext.evidence raw20_six_checked_64)))
theorem raw20_chunk_evidence_1244 : raw20UniformArc24Context1244.E raw20ChunkNode1244 :=
  PatternContext.step (ctx:=raw20UniformArc24Context1244) raw20_chunk_children_1244 (refinementEvidence_singleton raw20_chunk_evidence_1245)
theorem raw20_chunk_evidence_1163 : raw20UniformArc24Context1163.E raw20ChunkNode1163 :=
  PatternContext.step (ctx:=raw20UniformArc24Context1163) raw20_chunk_children_1163 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_59) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_60) (PatternContext.evidence raw20_six_checked_61)))
theorem raw20_chunk_evidence_1162 : raw20UniformArc24Context1162.E raw20ChunkNode1162 :=
  PatternContext.step (ctx:=raw20UniformArc24Context1162) raw20_chunk_children_1162 (refinementEvidence_singleton raw20_chunk_evidence_1163)
theorem raw20_chunk_evidence_1061 : raw20UniformArc24Context1061.E raw20ChunkNode1061 :=
  PatternContext.step (ctx:=raw20UniformArc24Context1061) raw20_chunk_children_1061 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_56) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_57) (PatternContext.evidence raw20_six_checked_58)))
theorem raw20_chunk_evidence_1060 : raw20UniformArc24Context1060.E raw20ChunkNode1060 :=
  PatternContext.step (ctx:=raw20UniformArc24Context1060) raw20_chunk_children_1060 (refinementEvidence_singleton raw20_chunk_evidence_1061)
theorem raw20_chunk_evidence_950 : raw20UniformArc24Context950.E raw20ChunkNode950 :=
  PatternContext.step (ctx:=raw20UniformArc24Context950) raw20_chunk_children_950 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_53) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_54) (PatternContext.evidence raw20_six_checked_55)))
theorem raw20_chunk_evidence_949 : raw20UniformArc24Context949.E raw20ChunkNode949 :=
  PatternContext.step (ctx:=raw20UniformArc24Context949) raw20_chunk_children_949 (refinementEvidence_singleton raw20_chunk_evidence_950)
theorem raw20_chunk_evidence_833 : raw20UniformArc24Context833.E raw20ChunkNode833 :=
  PatternContext.step (ctx:=raw20UniformArc24Context833) raw20_chunk_children_833 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_six_checked_49) (PatternContext.evidence raw20_six_checked_50)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_51) (PatternContext.evidence raw20_six_checked_52)))
theorem raw20_chunk_evidence_832 : raw20UniformArc24Context832.E raw20ChunkNode832 :=
  PatternContext.step (ctx:=raw20UniformArc24Context832) raw20_chunk_children_832 (refinementEvidence_singleton raw20_chunk_evidence_833)
theorem raw20_chunk_evidence_764 : raw20UniformArc24Context764.E raw20ChunkNode764 :=
  PatternContext.step (ctx:=raw20UniformArc24Context764) raw20_chunk_children_764 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_47) (PatternContext.evidence raw20_six_checked_48))
theorem raw20_chunk_evidence_763 : raw20UniformArc24Context763.E raw20ChunkNode763 :=
  PatternContext.step (ctx:=raw20UniformArc24Context763) raw20_chunk_children_763 (refinementEvidence_singleton raw20_chunk_evidence_764)
theorem raw20_chunk_evidence_706 : raw20UniformArc24Context706.E raw20ChunkNode706 :=
  PatternContext.step (ctx:=raw20UniformArc24Context706) raw20_chunk_children_706 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_45) (PatternContext.evidence raw20_six_checked_46))
theorem raw20_chunk_evidence_705 : raw20UniformArc24Context705.E raw20ChunkNode705 :=
  PatternContext.step (ctx:=raw20UniformArc24Context705) raw20_chunk_children_705 (refinementEvidence_singleton raw20_chunk_evidence_706)
theorem raw20_chunk_evidence_587 : raw20UniformArc24Context587.E raw20ChunkNode587 :=
  PatternContext.step (ctx:=raw20UniformArc24Context587) raw20_chunk_children_587 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_43) (PatternContext.evidence raw20_six_checked_44))
theorem raw20_chunk_evidence_586 : raw20UniformArc24Context586.E raw20ChunkNode586 :=
  PatternContext.step (ctx:=raw20UniformArc24Context586) raw20_chunk_children_586 (refinementEvidence_singleton raw20_chunk_evidence_587)
theorem raw20_chunk_evidence_535 : raw20UniformArc24Context535.E raw20ChunkNode535 :=
  PatternContext.step (ctx:=raw20UniformArc24Context535) raw20_chunk_children_535 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_41) (PatternContext.evidence raw20_six_checked_42))
theorem raw20_chunk_evidence_534 : raw20UniformArc24Context534.E raw20ChunkNode534 :=
  PatternContext.step (ctx:=raw20UniformArc24Context534) raw20_chunk_children_534 (refinementEvidence_singleton raw20_chunk_evidence_535)
theorem raw20_chunk_evidence_465 : raw20UniformArc24Context465.E raw20ChunkNode465 :=
  PatternContext.step (ctx:=raw20UniformArc24Context465) raw20_chunk_children_465 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_39) (PatternContext.evidence raw20_six_checked_40))
theorem raw20_chunk_evidence_464 : raw20UniformArc24Context464.E raw20ChunkNode464 :=
  PatternContext.step (ctx:=raw20UniformArc24Context464) raw20_chunk_children_464 (refinementEvidence_singleton raw20_chunk_evidence_465)
theorem raw20_chunk_evidence_422 : raw20UniformArc24Context422.E raw20ChunkNode422 :=
  PatternContext.step (ctx:=raw20UniformArc24Context422) raw20_chunk_children_422 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_37) (PatternContext.evidence raw20_six_checked_38))
theorem raw20_chunk_evidence_421 : raw20UniformArc24Context421.E raw20ChunkNode421 :=
  PatternContext.step (ctx:=raw20UniformArc24Context421) raw20_chunk_children_421 (refinementEvidence_singleton raw20_chunk_evidence_422)
theorem raw20_chunk_evidence_343 : raw20UniformArc24Context343.E raw20ChunkNode343 :=
  PatternContext.step (ctx:=raw20UniformArc24Context343) raw20_chunk_children_343 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_34) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_35) (PatternContext.evidence raw20_six_checked_36)))
theorem raw20_chunk_evidence_342 : raw20UniformArc24Context342.E raw20ChunkNode342 :=
  PatternContext.step (ctx:=raw20UniformArc24Context342) raw20_chunk_children_342 (refinementEvidence_singleton raw20_chunk_evidence_343)
theorem raw20_chunk_evidence_300 : raw20UniformArc24Context300.E raw20ChunkNode300 :=
  PatternContext.step (ctx:=raw20UniformArc24Context300) raw20_chunk_children_300 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_32) (PatternContext.evidence raw20_six_checked_33))
theorem raw20_chunk_evidence_299 : raw20UniformArc24Context299.E raw20ChunkNode299 :=
  PatternContext.step (ctx:=raw20UniformArc24Context299) raw20_chunk_children_299 (refinementEvidence_singleton raw20_chunk_evidence_300)
theorem raw20_chunk_evidence_25 : raw20UniformArc24Context25.E raw20ChunkNode25 :=
  PatternContext.step (ctx:=raw20UniformArc24Context25) raw20_chunk_children_25 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_six_checked_24) (PatternContext.evidence raw20_six_checked_25)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_26) (PatternContext.evidence raw20_six_checked_27))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_six_checked_28) (PatternContext.evidence raw20_six_checked_29)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_30) (PatternContext.evidence raw20_six_checked_31))))
theorem raw20_chunk_evidence_24 : raw20UniformArc24Context24.E raw20ChunkNode24 :=
  PatternContext.step (ctx:=raw20UniformArc24Context24) raw20_chunk_children_24 (refinementEvidence_singleton raw20_chunk_evidence_25)
theorem raw20_chunk_evidence_23 : raw20UniformArc24Context23.E raw20ChunkNode23 :=
  PatternContext.step (ctx:=raw20UniformArc24Context23) raw20_chunk_children_23 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_24) (refinementEvidence_singleton raw20_chunk_evidence_299)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_342) (refinementEvidence_singleton raw20_chunk_evidence_421))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_464) (refinementEvidence_singleton raw20_chunk_evidence_534)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_586) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_22) (refinementEvidence_singleton raw20_chunk_evidence_705))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_763) (PatternContext.evidence raw20_six_checked_23)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_832) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_949) (refinementEvidence_singleton raw20_chunk_evidence_1060)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1162) (refinementEvidence_singleton raw20_chunk_evidence_1244)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1329) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1375) (refinementEvidence_singleton raw20_chunk_evidence_1537))))))
theorem raw20_chunk_evidence_2 : raw20UniformArc24Context2.E raw20ChunkNode2 :=
  PatternContext.step (ctx:=raw20UniformArc24Context2) raw20_chunk_children_2 (refinementEvidence_append (PatternContext.evidence raw20_six_checked_20) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_23) (PatternContext.evidence raw20_six_checked_21)))
theorem raw20_chunk_evidence_1 : raw20UniformArc24Context1.E raw20ChunkNode1 :=
  PatternContext.step (ctx:=raw20UniformArc24Context1) raw20_chunk_children_1 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2) (PatternContext.evidence raw20_six_checked_1)) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_2) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_3) (PatternContext.evidence raw20_six_checked_4)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_six_checked_5) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_6) (PatternContext.evidence raw20_six_checked_7))) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_8) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_9) (PatternContext.evidence raw20_six_checked_10))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_six_checked_11) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_12) (PatternContext.evidence raw20_six_checked_13))) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_14) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_15) (PatternContext.evidence raw20_six_checked_16)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_six_checked_17) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_18) (refinementEvidence_singleton raw20_chunk_evidence_2752))) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2810) (refinementEvidence_append (PatternContext.evidence raw20_six_checked_19) (refinementEvidence_singleton raw20_chunk_evidence_2892))))))
theorem raw20_chunk_evidence_0 : raw20UniformArc24Context0.E raw20ChunkNode0 :=
  PatternContext.step (ctx:=raw20UniformArc24Context0) raw20_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2966) (PatternContext.evidence raw20_six_checked_0)))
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
