import RankInputs18
import ArcPrune
import PackedSixHybrid

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
abbrev raw18EdgeValues : List (ℕ×ℕ) := rawPatch18.target.edges
def raw18_edge_values : PLift (rawPatch18.target.edges=raw18EdgeValues) := ⟨rfl⟩

def raw18ChunkTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw18ChunkPrune : PartialState (Fin 44) → Bool :=
  arcPrune raw18CompactLengthOracle
def raw18ChunkRoot : Fin 12 → Option (Fin 44) := patchRootAssignment rawPatch18 rawPatch18_positive

def raw18ChunkSupport0 : Finset (Fin 44) := {21,22,26}
def raw18ChunkSupport1 : Finset (Fin 44) := {0,1,2,3,4,5,6,7,8,9,10,11,21,22,26}
def raw18ChunkSupport2 : Finset (Fin 44) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,26}
def raw18ChunkSupport3 : Finset (Fin 44) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26}
def raw18ChunkSupport4 : Finset (Fin 44) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29}
def raw18ChunkSupport5 : Finset (Fin 44) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36}
def raw18ChunkSupport6 : Finset (Fin 44) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36}
def raw18ChunkSupport7 : Finset (Fin 44) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36}
def raw18ChunkSupport8 : Finset (Fin 44) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43}

def raw18ChunkFace0 : Fin 12 → Fin 44 := ![0,1,2,3,4,5,6,7,8,9,10,11]
def raw18_chunk_face0_eq : PLift (patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,3,4,5,6,7,8,9,10,11]=raw18ChunkFace0) := ⟨by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,3,4,5,6,7,8,9,10,11] i).val=(raw18ChunkFace0 i).val) i⟩

def raw18ChunkRefFace0 : RefinementFace 44 :=
  ⟨{0,1,2,3,4,5,6,7,8,9,10,11},raw18ChunkSupport1,raw18ChunkFace0⟩

def raw18ChunkFace1 : Fin 12 → Fin 44 := ![0,1,2,12,13,14,15,16,17,18,19,20]
def raw18_chunk_face1_eq : PLift (patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,12,13,14,15,16,17,18,19,20]=raw18ChunkFace1) := ⟨by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,12,13,14,15,16,17,18,19,20] i).val=(raw18ChunkFace1 i).val) i⟩

def raw18ChunkRefFace1 : RefinementFace 44 :=
  ⟨{0,1,2,12,13,14,15,16,17,18,19,20},raw18ChunkSupport2,raw18ChunkFace1⟩

def raw18ChunkFace2 : Fin 12 → Fin 44 := ![0,1,21,22,23,24,25,7,8,9,10,11]
def raw18_chunk_face2_eq : PLift (patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,22,23,24,25,7,8,9,10,11]=raw18ChunkFace2) := ⟨by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,22,23,24,25,7,8,9,10,11] i).val=(raw18ChunkFace2 i).val) i⟩

def raw18ChunkRefFace2 : RefinementFace 44 :=
  ⟨{0,1,7,8,9,10,11,21,22,23,24,25},raw18ChunkSupport3,raw18ChunkFace2⟩

def raw18ChunkFace3 : Fin 12 → Fin 44 := ![0,1,21,26,27,28,29,16,17,18,19,20]
def raw18_chunk_face3_eq : PLift (patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,26,27,28,29,16,17,18,19,20]=raw18ChunkFace3) := ⟨by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,26,27,28,29,16,17,18,19,20] i).val=(raw18ChunkFace3 i).val) i⟩

def raw18ChunkRefFace3 : RefinementFace 44 :=
  ⟨{0,1,16,17,18,19,20,21,26,27,28,29},raw18ChunkSupport4,raw18ChunkFace3⟩

def raw18ChunkFace4 : Fin 12 → Fin 44 := ![0,11,10,36,35,34,33,32,31,30,19,20]
def raw18_chunk_face4_eq : PLift (patchFaceFunction rawPatch18 rawPatch18_positive [0,11,10,36,35,34,33,32,31,30,19,20]=raw18ChunkFace4) := ⟨by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [0,11,10,36,35,34,33,32,31,30,19,20] i).val=(raw18ChunkFace4 i).val) i⟩

def raw18ChunkRefFace4 : RefinementFace 44 :=
  ⟨{0,10,11,19,20,30,31,32,33,34,35,36},raw18ChunkSupport5,raw18ChunkFace4⟩

def raw18ChunkFace5 : Fin 12 → Fin 44 := ![1,2,3,4,5,6,7,25,24,23,22,21]
def raw18_chunk_face5_eq : PLift (patchFaceFunction rawPatch18 rawPatch18_positive [1,2,3,4,5,6,7,25,24,23,22,21]=raw18ChunkFace5) := ⟨by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [1,2,3,4,5,6,7,25,24,23,22,21] i).val=(raw18ChunkFace5 i).val) i⟩

def raw18ChunkRefFace5 : RefinementFace 44 :=
  ⟨{1,2,3,4,5,6,7,21,22,23,24,25},raw18ChunkSupport6,raw18ChunkFace5⟩

def raw18ChunkFace6 : Fin 12 → Fin 44 := ![1,2,12,13,14,15,16,29,28,27,26,21]
def raw18_chunk_face6_eq : PLift (patchFaceFunction rawPatch18 rawPatch18_positive [1,2,12,13,14,15,16,29,28,27,26,21]=raw18ChunkFace6) := ⟨by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [1,2,12,13,14,15,16,29,28,27,26,21] i).val=(raw18ChunkFace6 i).val) i⟩

def raw18ChunkRefFace6 : RefinementFace 44 :=
  ⟨{1,2,12,13,14,15,16,21,26,27,28,29},raw18ChunkSupport7,raw18ChunkFace6⟩

def raw18ChunkFace7 : Fin 12 → Fin 44 := ![2,3,4,43,42,41,40,39,38,37,13,12]
def raw18_chunk_face7_eq : PLift (patchFaceFunction rawPatch18 rawPatch18_positive [2,3,4,43,42,41,40,39,38,37,13,12]=raw18ChunkFace7) := ⟨by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [2,3,4,43,42,41,40,39,38,37,13,12] i).val=(raw18ChunkFace7 i).val) i⟩

def raw18ChunkRefFace7 : RefinementFace 44 :=
  ⟨{2,3,4,12,13,37,38,39,40,41,42,43},raw18ChunkSupport8,raw18ChunkFace7⟩

def raw18ChunkPlan8 : List (RefinementFace 44) := []
def raw18ChunkPlan7 : List (RefinementFace 44) := raw18ChunkRefFace7::raw18ChunkPlan8
def raw18ChunkPlan6 : List (RefinementFace 44) := raw18ChunkRefFace6::raw18ChunkPlan7
def raw18ChunkPlan5 : List (RefinementFace 44) := raw18ChunkRefFace5::raw18ChunkPlan6
def raw18ChunkPlan4 : List (RefinementFace 44) := raw18ChunkRefFace4::raw18ChunkPlan5
def raw18ChunkPlan3 : List (RefinementFace 44) := raw18ChunkRefFace3::raw18ChunkPlan4
def raw18ChunkPlan2 : List (RefinementFace 44) := raw18ChunkRefFace2::raw18ChunkPlan3
def raw18ChunkPlan1 : List (RefinementFace 44) := raw18ChunkRefFace1::raw18ChunkPlan2
def raw18ChunkPlan0 : List (RefinementFace 44) := raw18ChunkRefFace0::raw18ChunkPlan1

def raw18_chunk_root_support : PLift (raw18ChunkSupport0=assignmentSupport raw18ChunkRoot) := ⟨by decide +kernel⟩

def raw18_chunk_plan_valid : PLift (SupportPlanValid raw18ChunkSupport0 raw18ChunkPlan0) := ⟨by
  decide +kernel⟩

def raw18_chunk_plan_faces : PLift (raw18ChunkPlan0.map RefinementFace.face=patchFaceFunctions rawPatch18 rawPatch18_positive) := ⟨by
  change [raw18ChunkFace0,raw18ChunkFace1,raw18ChunkFace2,raw18ChunkFace3,raw18ChunkFace4,raw18ChunkFace5,raw18ChunkFace6,raw18ChunkFace7] = [patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,3,4,5,6,7,8,9,10,11],patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,12,13,14,15,16,17,18,19,20],patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,22,23,24,25,7,8,9,10,11],patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,26,27,28,29,16,17,18,19,20],patchFaceFunction rawPatch18 rawPatch18_positive [0,11,10,36,35,34,33,32,31,30,19,20],patchFaceFunction rawPatch18 rawPatch18_positive [1,2,3,4,5,6,7,25,24,23,22,21],patchFaceFunction rawPatch18 rawPatch18_positive [1,2,12,13,14,15,16,29,28,27,26,21],patchFaceFunction rawPatch18 rawPatch18_positive [2,3,4,43,42,41,40,39,38,37,13,12]]
  simp only [raw18_chunk_face0_eq.down,raw18_chunk_face1_eq.down,raw18_chunk_face2_eq.down,raw18_chunk_face3_eq.down,raw18_chunk_face4_eq.down,raw18_chunk_face5_eq.down,raw18_chunk_face6_eq.down,raw18_chunk_face7_eq.down]
  rfl⟩

def raw18PooledWords : List (List ℕ) := [[0x3f31000108312baa97e08628e428b,0x3f31000108312baa98e28607de4d4,0x3f31000108312baa9a208628e428b,0x3f31000108312baa9a228607de4d4,0x3f31000108312baa9a278607de4d4,0x3f31000108312baa9a279a07de4d4,0x3f31000108312baa9a279a28e428b,0x3f31000108c3659a77e08628e428b,0x3f31000108c3659a78e28607de4d4,0x3f31000108c3659a7a298607de4d4,0x3f31000108c3659a7a29aa07de4d4,0x3f31000108c3659a7a29aa28e428b,0xfd835e4d400108312baa981f,0xfd836428b00108312baa98a3,0x3f31000108312baa9a27ce07de4d4,0x3f31000108312baa9a27ce28e428b],[0x3f31000108312baa9ce08628e428b,0x3f31000108312baa9ce28607de4d4,0xfd835f79350004230d9669e0,0xfd836390a2c004230d9669e2,0xfd83706da54108312baa9a31,0xfd8370bda54108312baa9a31,0xfd83765d654108312baa9a35,0xfd8376dd654108312baa9a35,0x3f3100015565f6d747e08628e428b,0x3f3100015565f6d748e28607de4d4,0x3f310001556df6d747e08628e428b,0x3f310001556df6d748e28607de4d4,0x3f31000155a6f0c727e08628e428b,0x3f31000155a6f0c728e28607de4d4,0x3f31000155abf0c727e08628e428b,0x3f31000155abf0c728e28607de4d4],[0x3f31000b2892076585f6d607de4d4,0x3f3100420c4aeaa689e6cb1c1b695,0x3f3100420c4aeaa689e6cb1c2f695,0x3f3100420c4aeaa689e6d35d97595,0x3f3100420c4aeaa689e6d35db7595,0x3f31004230d9669e8a6acb1c1b695,0x3f31004230d9669e8a6acb1c2f695,0x3f31004230d9669e8a6ad35d97595,0x3f31004230d9669e8a6ad35db7595,0x3f3100831051876585f6d679a534c,0xfd83628e428b0015565f6d61,0xfd83628e428b001556df6d61,0xfd83628e428b00155a6f0c61,0xfd83628e428b00155abf0c61,0x3f31000b2a48e2c706dc7504524d4,0x3f31008312baa9c706dc7503ce34c],[0x3f3101051876585d655abf0c69aab,0x3f3101c824a9238a1835db7597619,0x3f3101c824a9238a1d35db7597619,0x3f32000108312baa9a279a534e3d075c6da5565f6d628607de4d4,0x3f32000108312baa9a279a534e3d075c6da556df6d628607de4d4,0x3f32000108312baa9a27c706da5565d86472092a48e28607de4d4,0x3f32000108312baa9a27c70bda5565d86472092a48e28607de4d4,0x3f3100015565f6d74ce08628e428b,0x3f3100015565f6d74ce28607de4d4,0x3f310001556df6d74ce08628e428b,0x3f310001556df6d74ce28607de4d4,0x3f31000155a6f0c72ce08628e428b,0x3f31000155a6f0c72ce28607de4d4,0x3f31000155abf0c72ce08628e428b,0x3f31000155abf0c72ce28607de4d4,0x3f3100420c4aeaa689f3cb1c1b695],[0x3f3100420c4aeaa689f3cb1c2f695,0x3f3100420c4aeaa689f3d35d97595,0x3f3100420c4aeaa689f3d35db7595,0x3f31004230d9669e8a73cb1c1b695,0x3f31004230d9669e8a73cb1c2f695,0x3f31004230d9669e8a73d35d97595,0x3f31004230d9669e8a73d35db7595,0x3f3101051876585d6df6d67a29aab,0x3f3101051876585d6df6d74a29aab,0x3f31034e3d075c6dabf0c72a279a5,0x3f31041149379f821cb1c2f69b71d,0x3f32000108312baa9a279a534e3d075c6da5565f6d748607de4d4,0x3f32000108312baa9a32c706da5565d86472092a48e28607de4d4,0xfd83706da54108312baa9cb1,0xfd8370bda54108312baa9cb1,0x3f3101c824a9238b1c2f695597619],[0x3f3200015565f6d74cf2c70bda6dc7503ce34c08310518720928b,0x3f320001556df6d74cf2c70bda6dc7503ce34c08310518720928b,0x3f32000155a6f0c72cf4d76dd65d864718510308c34e3d04524d4,0xfd70800420c41461c824a2cc34e3d04524d45565d865a6dc75e7e08628e49669e8a6aaf0c72cf4d76]]
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18Arc24Stage : HybridStage 44 := ⟨raw18EdgeValues,raw18ChunkTargets,raw18PooledWords,raw18ChunkPrune,7⟩
def raw18Arc24Context0 : PatternContext 44 := ⟨raw18Arc24Stage,raw18ChunkSupport0,raw18ChunkRefFace0,raw18ChunkPlan1,packedAssignment 0xfffffffffffffda556⟩
def raw18Arc24Context1 : PatternContext 44 := ⟨raw18Arc24Stage,raw18ChunkSupport1,raw18ChunkRefFace1,raw18ChunkPlan2,packedAssignment 0xfffffffffffffda556⟩
def raw18Arc24Context2 : PatternContext 44 := ⟨raw18Arc24Stage,raw18ChunkSupport2,raw18ChunkRefFace2,raw18ChunkPlan3,packedAssignment 0xfffffffffffffda556⟩
def raw18Arc24Context3 : PatternContext 44 := ⟨raw18Arc24Stage,raw18ChunkSupport3,raw18ChunkRefFace3,raw18ChunkPlan4,packedAssignment 0xfffffffffffffda556⟩
def raw18Arc24Context4 : PatternContext 44 := ⟨raw18Arc24Stage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0xfffffffffffffda556⟩
def raw18Arc24Context191 : PatternContext 44 := ⟨raw18Arc24Stage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0xffffffffffff6da556⟩
def raw18Arc24Context378 : PatternContext 44 := ⟨raw18Arc24Stage,raw18ChunkSupport3,raw18ChunkRefFace3,raw18ChunkPlan4,packedAssignment 0x5ffffffffffffda556⟩
def raw18Arc24Context379 : PatternContext 44 := ⟨raw18Arc24Stage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0x5ffffffffffffda556⟩
def raw18Arc24Context566 : PatternContext 44 := ⟨raw18Arc24Stage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0x5fffffffffff6da556⟩
def raw18Arc24Jobs0 : List ℕ := [0x21d,0x22c]
def raw18Arc24Jobs1 : List ℕ := [0x1db,0x1de]
def raw18Arc24Jobs2 : List ℕ := [0x102222445e4c79c993369090a9550c18288c921515c00]
def raw18Arc24Jobs3 : List ℕ := [0x388050a5c10218285392d8d,0x1c01a0d8e]
def raw18Arc24Jobs4 : List ℕ := [0x3c8860c5c1831a2c5ba2d90,0x2009b0d91,0x104b20dcf,0x3105d0,0x2009b0dd2,0x4862d0dd5]
def raw18Arc24Jobs5 : List ℕ := [0x4c6ad0dd8,0x1c01a0ddb,0x104b20dde,0x3405df,0x441f0e11,0x441f0e12,0x349ab0e17,0x242310e1d]
def raw18Arc24Jobs6 : List ℕ := [0x2424a0e20,0x3092b0e26,0x39e0e2c,0x39e0e2d,0xc30d2a2c18b22187be2e5f]
def raw18Arc24Jobs7 : List ℕ := [0x828c2a2810a201473d2e6e]
def raw18Arc24Jobs8 : List ℕ := [0xfe1a1425e6479a952b59090a1450bd7a88c921525c00]
def raw18Arc24Jobs9 : List ℕ := [0x388050a5c10218285392d8d,0x1c01a0d8e]
def raw18Arc24Jobs10 : List ℕ := [0x3c8860c5c1831a2c5ba2d90,0x2009b0d91,0x104ae0dcf,0x2e05d0,0x2009b0dd2,0x4862c0dd5]
def raw18Arc24Jobs11 : List ℕ := [0x4c6ac0dd8,0x1c01a0ddb,0x104b20dde,0x3405df,0x441d0e11,0x441d0e12,0x349ab0e17,0x242310e1d]
def raw18Arc24Jobs12 : List ℕ := [0x242340e20,0x3092b0e26,0x39c0e2c,0x39c0e2d,0xc30d282c18b22187bc2e5f]
def raw18Arc24Jobs13 : List ℕ := [0x828c282810a201473b2e6e]
def raw18Arc24Jobs14 : List ℕ := [0x102222445a4a99c993366c8ca954ea58278a8e0d05c00]
def raw18Arc24Jobs15 : List ℕ := [0x388050a5810218285372d8d,0x1c0180d8e]
def raw18Arc24Jobs16 : List ℕ := [0x3c8860c581831a2c5b82d90,0x200990d91,0x104cf0dcf,0x2005d0,0x200990dd2,0x4862d0dd5]
def raw18Arc24Jobs17 : List ℕ := [0x4c6ad0dd8,0x1c0180ddb,0x104cb0dde,0x3305df,0x441f0e11,0x441f0e12,0x349aa0e17,0x242200e1d]
def raw18Arc24Jobs18 : List ℕ := [0x2424a0e20,0x3092a0e26,0x39e0e2c,0x39e0e2d,0xc30d2a2c18b22187be2e5f]
def raw18Arc24Jobs19 : List ℕ := [0x828c2a2810a201473d2e6e]
def raw18Arc24Jobs20 : List ℕ := [0xfe1a1425a6299a952b56a8ca144ea57a78a8e0d35c00]
def raw18Arc24Jobs21 : List ℕ := [0x388050a5810218285372d8d,0x1c0180d8e]
def raw18Arc24Jobs22 : List ℕ := [0x3c8860c581831a2c5b82d90,0x200990d91,0x104ae0dcf,0x2005d0,0x200990dd2,0x4862c0dd5]
def raw18Arc24Jobs23 : List ℕ := [0x4c6ac0dd8,0x1c0180ddb,0x104cb0dde,0x3305df,0x441d0e11,0x441d0e12,0x349aa0e17,0x242200e1d]
def raw18Arc24Jobs24 : List ℕ := [0x242330e20,0x3092a0e26,0x39c0e2c,0x39c0e2d,0xc30d282c18b22187bc2e5f]
def raw18Arc24Jobs25 : List ℕ := [0x828c282810a201473b2e6e]
def raw18ChunkNode566 : AssignmentTree 44 := raw18Arc24Context566.node (((raw18Arc24Jobs20.map raw18Arc24Context566.tree)++((raw18Arc24Jobs21.map raw18Arc24Context566.tree)++(raw18Arc24Jobs22.map raw18Arc24Context566.tree)))++((raw18Arc24Jobs23.map raw18Arc24Context566.tree)++((raw18Arc24Jobs24.map raw18Arc24Context566.tree)++(raw18Arc24Jobs25.map raw18Arc24Context566.tree))))
def raw18ChunkNode379 : AssignmentTree 44 := raw18Arc24Context379.node (((raw18Arc24Jobs14.map raw18Arc24Context379.tree)++((raw18Arc24Jobs15.map raw18Arc24Context379.tree)++(raw18Arc24Jobs16.map raw18Arc24Context379.tree)))++((raw18Arc24Jobs17.map raw18Arc24Context379.tree)++((raw18Arc24Jobs18.map raw18Arc24Context379.tree)++(raw18Arc24Jobs19.map raw18Arc24Context379.tree))))
def raw18ChunkNode378 : AssignmentTree 44 := raw18Arc24Context378.node ([raw18ChunkNode379]++[raw18ChunkNode566])
def raw18ChunkNode191 : AssignmentTree 44 := raw18Arc24Context191.node (((raw18Arc24Jobs8.map raw18Arc24Context191.tree)++((raw18Arc24Jobs9.map raw18Arc24Context191.tree)++(raw18Arc24Jobs10.map raw18Arc24Context191.tree)))++((raw18Arc24Jobs11.map raw18Arc24Context191.tree)++((raw18Arc24Jobs12.map raw18Arc24Context191.tree)++(raw18Arc24Jobs13.map raw18Arc24Context191.tree))))
def raw18ChunkNode4 : AssignmentTree 44 := raw18Arc24Context4.node (((raw18Arc24Jobs2.map raw18Arc24Context4.tree)++((raw18Arc24Jobs3.map raw18Arc24Context4.tree)++(raw18Arc24Jobs4.map raw18Arc24Context4.tree)))++((raw18Arc24Jobs5.map raw18Arc24Context4.tree)++((raw18Arc24Jobs6.map raw18Arc24Context4.tree)++(raw18Arc24Jobs7.map raw18Arc24Context4.tree))))
def raw18ChunkNode3 : AssignmentTree 44 := raw18Arc24Context3.node ([raw18ChunkNode4]++[raw18ChunkNode191])
def raw18ChunkNode2 : AssignmentTree 44 := raw18Arc24Context2.node ([raw18ChunkNode3]++[raw18ChunkNode378])
def raw18ChunkNode1 : AssignmentTree 44 := raw18Arc24Context1.node ([raw18ChunkNode2]++(raw18Arc24Jobs1.map raw18Arc24Context1.tree))
def raw18ChunkNode0 : AssignmentTree 44 := raw18Arc24Context0.node ([raw18ChunkNode1]++(raw18Arc24Jobs0.map raw18Arc24Context0.tree))
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18_chunk_root_eq : PLift (raw18ChunkNode0.assignment=raw18ChunkRoot) := ⟨by
  apply assignmentEqBool_sound
  decide +kernel⟩

end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18_chunk_children_0 : PLift (raw18Arc24Context0.c raw18ChunkNode0.children=true) := ⟨by decide +kernel⟩

def raw18_chunk_children_1 : PLift (raw18Arc24Context1.c raw18ChunkNode1.children=true) := ⟨by decide +kernel⟩

def raw18_chunk_children_2 : PLift (raw18Arc24Context2.c raw18ChunkNode2.children=true) := ⟨by decide +kernel⟩

def raw18_chunk_children_3 : PLift (raw18Arc24Context3.c raw18ChunkNode3.children=true) := ⟨by decide +kernel⟩

def raw18_chunk_children_4 : PLift (raw18Arc24Context4.c raw18ChunkNode4.children=true) := ⟨by decide +kernel⟩

def raw18_chunk_children_191 : PLift (raw18Arc24Context191.c raw18ChunkNode191.children=true) := ⟨by decide +kernel⟩

def raw18_chunk_children_378 : PLift (raw18Arc24Context378.c raw18ChunkNode378.children=true) := ⟨by decide +kernel⟩

def raw18_chunk_children_379 : PLift (raw18Arc24Context379.c raw18ChunkNode379.children=true) := ⟨by decide +kernel⟩

def raw18_chunk_children_566 : PLift (raw18Arc24Context566.c raw18ChunkNode566.children=true) := ⟨by decide +kernel⟩

end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18_six_checked_0 : PLift (raw18Arc24Context0.check raw18Arc24Jobs0=true) := ⟨by decide +kernel⟩

def raw18_six_checked_1 : PLift (raw18Arc24Context1.check raw18Arc24Jobs1=true) := ⟨by decide +kernel⟩

def raw18_six_checked_2 : PLift (raw18Arc24Context4.check raw18Arc24Jobs2=true) := ⟨by decide +kernel⟩

def raw18_six_checked_3 : PLift (raw18Arc24Context4.check raw18Arc24Jobs3=true) := ⟨by decide +kernel⟩

def raw18_six_checked_4 : PLift (raw18Arc24Context4.check raw18Arc24Jobs4=true) := ⟨by decide +kernel⟩

def raw18_six_checked_5 : PLift (raw18Arc24Context4.check raw18Arc24Jobs5=true) := ⟨by decide +kernel⟩

def raw18_six_checked_6 : PLift (raw18Arc24Context4.check raw18Arc24Jobs6=true) := ⟨by decide +kernel⟩

def raw18_six_checked_7 : PLift (raw18Arc24Context4.check raw18Arc24Jobs7=true) := ⟨by decide +kernel⟩

def raw18_six_checked_8 : PLift (raw18Arc24Context191.check raw18Arc24Jobs8=true) := ⟨by decide +kernel⟩

def raw18_six_checked_9 : PLift (raw18Arc24Context191.check raw18Arc24Jobs9=true) := ⟨by decide +kernel⟩

def raw18_six_checked_10 : PLift (raw18Arc24Context191.check raw18Arc24Jobs10=true) := ⟨by decide +kernel⟩

def raw18_six_checked_11 : PLift (raw18Arc24Context191.check raw18Arc24Jobs11=true) := ⟨by decide +kernel⟩

def raw18_six_checked_12 : PLift (raw18Arc24Context191.check raw18Arc24Jobs12=true) := ⟨by decide +kernel⟩

def raw18_six_checked_13 : PLift (raw18Arc24Context191.check raw18Arc24Jobs13=true) := ⟨by decide +kernel⟩

def raw18_six_checked_14 : PLift (raw18Arc24Context379.check raw18Arc24Jobs14=true) := ⟨by decide +kernel⟩

def raw18_six_checked_15 : PLift (raw18Arc24Context379.check raw18Arc24Jobs15=true) := ⟨by decide +kernel⟩

def raw18_six_checked_16 : PLift (raw18Arc24Context379.check raw18Arc24Jobs16=true) := ⟨by decide +kernel⟩

def raw18_six_checked_17 : PLift (raw18Arc24Context379.check raw18Arc24Jobs17=true) := ⟨by decide +kernel⟩

def raw18_six_checked_18 : PLift (raw18Arc24Context379.check raw18Arc24Jobs18=true) := ⟨by decide +kernel⟩

def raw18_six_checked_19 : PLift (raw18Arc24Context379.check raw18Arc24Jobs19=true) := ⟨by decide +kernel⟩

def raw18_six_checked_20 : PLift (raw18Arc24Context566.check raw18Arc24Jobs20=true) := ⟨by decide +kernel⟩

def raw18_six_checked_21 : PLift (raw18Arc24Context566.check raw18Arc24Jobs21=true) := ⟨by decide +kernel⟩

def raw18_six_checked_22 : PLift (raw18Arc24Context566.check raw18Arc24Jobs22=true) := ⟨by decide +kernel⟩

def raw18_six_checked_23 : PLift (raw18Arc24Context566.check raw18Arc24Jobs23=true) := ⟨by decide +kernel⟩

def raw18_six_checked_24 : PLift (raw18Arc24Context566.check raw18Arc24Jobs24=true) := ⟨by decide +kernel⟩

def raw18_six_checked_25 : PLift (raw18Arc24Context566.check raw18Arc24Jobs25=true) := ⟨by decide +kernel⟩

end FullTurnCertificate

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw18_chunk_evidence_566 : raw18Arc24Context566.E raw18ChunkNode566 :=
  PatternContext.step (ctx:=raw18Arc24Context566) raw18_chunk_children_566.down (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw18_six_checked_20.down) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_21.down) (PatternContext.evidence raw18_six_checked_22.down))) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_23.down) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_24.down) (PatternContext.evidence raw18_six_checked_25.down))))
theorem raw18_chunk_evidence_379 : raw18Arc24Context379.E raw18ChunkNode379 :=
  PatternContext.step (ctx:=raw18Arc24Context379) raw18_chunk_children_379.down (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw18_six_checked_14.down) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_15.down) (PatternContext.evidence raw18_six_checked_16.down))) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_17.down) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_18.down) (PatternContext.evidence raw18_six_checked_19.down))))
theorem raw18_chunk_evidence_378 : raw18Arc24Context378.E raw18ChunkNode378 :=
  PatternContext.step (ctx:=raw18Arc24Context378) raw18_chunk_children_378.down (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_379) (refinementEvidence_singleton raw18_chunk_evidence_566))
theorem raw18_chunk_evidence_191 : raw18Arc24Context191.E raw18ChunkNode191 :=
  PatternContext.step (ctx:=raw18Arc24Context191) raw18_chunk_children_191.down (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw18_six_checked_8.down) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_9.down) (PatternContext.evidence raw18_six_checked_10.down))) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_11.down) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_12.down) (PatternContext.evidence raw18_six_checked_13.down))))
theorem raw18_chunk_evidence_4 : raw18Arc24Context4.E raw18ChunkNode4 :=
  PatternContext.step (ctx:=raw18Arc24Context4) raw18_chunk_children_4.down (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw18_six_checked_2.down) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_3.down) (PatternContext.evidence raw18_six_checked_4.down))) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_5.down) (refinementEvidence_append (PatternContext.evidence raw18_six_checked_6.down) (PatternContext.evidence raw18_six_checked_7.down))))
theorem raw18_chunk_evidence_3 : raw18Arc24Context3.E raw18ChunkNode3 :=
  PatternContext.step (ctx:=raw18Arc24Context3) raw18_chunk_children_3.down (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_4) (refinementEvidence_singleton raw18_chunk_evidence_191))
theorem raw18_chunk_evidence_2 : raw18Arc24Context2.E raw18ChunkNode2 :=
  PatternContext.step (ctx:=raw18Arc24Context2) raw18_chunk_children_2.down (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_3) (refinementEvidence_singleton raw18_chunk_evidence_378))
theorem raw18_chunk_evidence_1 : raw18Arc24Context1.E raw18ChunkNode1 :=
  PatternContext.step (ctx:=raw18Arc24Context1) raw18_chunk_children_1.down (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_2) (PatternContext.evidence raw18_six_checked_1.down))
theorem raw18_chunk_evidence_0 : raw18Arc24Context0.E raw18ChunkNode0 :=
  PatternContext.step (ctx:=raw18Arc24Context0) raw18_chunk_children_0.down (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_1) (PatternContext.evidence raw18_six_checked_0.down))
theorem raw18_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch18.target.vertexCount rawPatch18.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw18ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune raw18ChunkSupport0 raw18ChunkPlan0 raw18ChunkNode0 := raw18_chunk_evidence_0
  rw [←raw18_edge_values.down] at hcert
  exact rawPatch_transition_of_arcEvidence avoid cover rawPatch18 rawPatch18_positive
    raw18FastOracle raw18CompactLengthOracle
    raw18_fast_oracle_valid raw18_compact_length_summary
    raw18ChunkTargets raw18ChunkSupport0 raw18ChunkPlan0 raw18ChunkNode0
    raw18_chunk_root_support.down raw18_chunk_root_eq.down raw18_chunk_plan_valid.down raw18_chunk_plan_faces.down hcert f

#print axioms raw18_chunked_transition
end FullTurnCertificate
