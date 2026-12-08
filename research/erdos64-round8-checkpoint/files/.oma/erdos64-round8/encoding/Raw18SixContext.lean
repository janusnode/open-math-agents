import Raw18FastInputs
import Raw18CompactLengthInputs
import PackedSixHybrid

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw18ChunkTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw18ChunkPrune : PartialState (Fin 44) → Bool :=
  lengthDegreePrune raw18FastNeighbors raw18CompactLengthOracle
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
theorem raw18_chunk_face0_eq :
    patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,3,4,5,6,7,8,9,10,11]=raw18ChunkFace0 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,3,4,5,6,7,8,9,10,11] i).val=(raw18ChunkFace0 i).val) i
def raw18ChunkRefFace0 : RefinementFace 44 :=
  ⟨{0,1,2,3,4,5,6,7,8,9,10,11},raw18ChunkSupport1,raw18ChunkFace0⟩

def raw18ChunkFace1 : Fin 12 → Fin 44 := ![0,1,2,12,13,14,15,16,17,18,19,20]
theorem raw18_chunk_face1_eq :
    patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,12,13,14,15,16,17,18,19,20]=raw18ChunkFace1 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,12,13,14,15,16,17,18,19,20] i).val=(raw18ChunkFace1 i).val) i
def raw18ChunkRefFace1 : RefinementFace 44 :=
  ⟨{0,1,2,12,13,14,15,16,17,18,19,20},raw18ChunkSupport2,raw18ChunkFace1⟩

def raw18ChunkFace2 : Fin 12 → Fin 44 := ![0,1,21,22,23,24,25,7,8,9,10,11]
theorem raw18_chunk_face2_eq :
    patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,22,23,24,25,7,8,9,10,11]=raw18ChunkFace2 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,22,23,24,25,7,8,9,10,11] i).val=(raw18ChunkFace2 i).val) i
def raw18ChunkRefFace2 : RefinementFace 44 :=
  ⟨{0,1,7,8,9,10,11,21,22,23,24,25},raw18ChunkSupport3,raw18ChunkFace2⟩

def raw18ChunkFace3 : Fin 12 → Fin 44 := ![0,1,21,26,27,28,29,16,17,18,19,20]
theorem raw18_chunk_face3_eq :
    patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,26,27,28,29,16,17,18,19,20]=raw18ChunkFace3 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,26,27,28,29,16,17,18,19,20] i).val=(raw18ChunkFace3 i).val) i
def raw18ChunkRefFace3 : RefinementFace 44 :=
  ⟨{0,1,16,17,18,19,20,21,26,27,28,29},raw18ChunkSupport4,raw18ChunkFace3⟩

def raw18ChunkFace4 : Fin 12 → Fin 44 := ![0,11,10,36,35,34,33,32,31,30,19,20]
theorem raw18_chunk_face4_eq :
    patchFaceFunction rawPatch18 rawPatch18_positive [0,11,10,36,35,34,33,32,31,30,19,20]=raw18ChunkFace4 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [0,11,10,36,35,34,33,32,31,30,19,20] i).val=(raw18ChunkFace4 i).val) i
def raw18ChunkRefFace4 : RefinementFace 44 :=
  ⟨{0,10,11,19,20,30,31,32,33,34,35,36},raw18ChunkSupport5,raw18ChunkFace4⟩

def raw18ChunkFace5 : Fin 12 → Fin 44 := ![1,2,3,4,5,6,7,25,24,23,22,21]
theorem raw18_chunk_face5_eq :
    patchFaceFunction rawPatch18 rawPatch18_positive [1,2,3,4,5,6,7,25,24,23,22,21]=raw18ChunkFace5 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [1,2,3,4,5,6,7,25,24,23,22,21] i).val=(raw18ChunkFace5 i).val) i
def raw18ChunkRefFace5 : RefinementFace 44 :=
  ⟨{1,2,3,4,5,6,7,21,22,23,24,25},raw18ChunkSupport6,raw18ChunkFace5⟩

def raw18ChunkFace6 : Fin 12 → Fin 44 := ![1,2,12,13,14,15,16,29,28,27,26,21]
theorem raw18_chunk_face6_eq :
    patchFaceFunction rawPatch18 rawPatch18_positive [1,2,12,13,14,15,16,29,28,27,26,21]=raw18ChunkFace6 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [1,2,12,13,14,15,16,29,28,27,26,21] i).val=(raw18ChunkFace6 i).val) i
def raw18ChunkRefFace6 : RefinementFace 44 :=
  ⟨{1,2,12,13,14,15,16,21,26,27,28,29},raw18ChunkSupport7,raw18ChunkFace6⟩

def raw18ChunkFace7 : Fin 12 → Fin 44 := ![2,3,4,43,42,41,40,39,38,37,13,12]
theorem raw18_chunk_face7_eq :
    patchFaceFunction rawPatch18 rawPatch18_positive [2,3,4,43,42,41,40,39,38,37,13,12]=raw18ChunkFace7 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [2,3,4,43,42,41,40,39,38,37,13,12] i).val=(raw18ChunkFace7 i).val) i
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

theorem raw18_chunk_root_support :
    raw18ChunkSupport0=assignmentSupport raw18ChunkRoot := by decide +kernel
theorem raw18_chunk_plan_valid : SupportPlanValid raw18ChunkSupport0 raw18ChunkPlan0 := by
  decide +kernel
theorem raw18_chunk_plan_faces :
    raw18ChunkPlan0.map RefinementFace.face=patchFaceFunctions rawPatch18 rawPatch18_positive := by
  change [raw18ChunkFace0,raw18ChunkFace1,raw18ChunkFace2,raw18ChunkFace3,raw18ChunkFace4,raw18ChunkFace5,raw18ChunkFace6,raw18ChunkFace7] = [patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,3,4,5,6,7,8,9,10,11],patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,12,13,14,15,16,17,18,19,20],patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,22,23,24,25,7,8,9,10,11],patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,26,27,28,29,16,17,18,19,20],patchFaceFunction rawPatch18 rawPatch18_positive [0,11,10,36,35,34,33,32,31,30,19,20],patchFaceFunction rawPatch18 rawPatch18_positive [1,2,3,4,5,6,7,25,24,23,22,21],patchFaceFunction rawPatch18 rawPatch18_positive [1,2,12,13,14,15,16,29,28,27,26,21],patchFaceFunction rawPatch18 rawPatch18_positive [2,3,4,43,42,41,40,39,38,37,13,12]]
  simp only [raw18_chunk_face0_eq,raw18_chunk_face1_eq,raw18_chunk_face2_eq,raw18_chunk_face3_eq,raw18_chunk_face4_eq,raw18_chunk_face5_eq,raw18_chunk_face6_eq,raw18_chunk_face7_eq]
  rfl

def raw18PooledWords : List (List ℕ) := [[0x3f31000108312baa97e08628e428b,0x3f31000108312baa98e28607de4d4,0x3f31000108312baa9a208628e428b,0x3f31000108312baa9a228607de4d4,0x3f31000108312baa9a278607de4d4,0x3f31000108312baa9a279a07de4d4,0x3f31000108312baa9a279a28e428b,0x3f31000108c3659a77e08628e428b,0x3f31000108c3659a78e28607de4d4,0x3f31000108c3659a7a298607de4d4,0x3f31000108c3659a7a29aa07de4d4,0x3f31000108c3659a7a29aa28e428b,0xfd835e4d400108312baa981f,0xfd836428b00108312baa98a3,0x3f31000108312baa9a27ce07de4d4,0x3f31000108312baa9a27ce28e428b],[0x3f31000108312baa9ce08628e428b,0x3f31000108312baa9ce28607de4d4,0xfd835f79350004230d9669e0,0xfd836390a2c004230d9669e2,0xfd83706da54108312baa9a31,0xfd8370bda54108312baa9a31,0xfd83765d654108312baa9a35,0xfd8376dd654108312baa9a35,0x3f3100015565f6d747e08628e428b,0x3f3100015565f6d748e28607de4d4,0x3f310001556df6d747e08628e428b,0x3f310001556df6d748e28607de4d4,0x3f31000155a6f0c727e08628e428b,0x3f31000155a6f0c728e28607de4d4,0x3f31000155abf0c727e08628e428b,0x3f31000155abf0c728e28607de4d4],[0x3f31000b2892076585f6d607de4d4,0x3f3100420c4aeaa689e6cb1c1b695,0x3f3100420c4aeaa689e6cb1c2f695,0x3f3100420c4aeaa689e6d35d97595,0x3f3100420c4aeaa689e6d35db7595,0x3f31004230d9669e8a6acb1c1b695,0x3f31004230d9669e8a6acb1c2f695,0x3f31004230d9669e8a6ad35d97595,0x3f31004230d9669e8a6ad35db7595,0x3f3100831051876585f6d679a534c,0xfd83628e428b0015565f6d61,0xfd83628e428b001556df6d61,0xfd83628e428b00155a6f0c61,0xfd83628e428b00155abf0c61,0x3f31000b2a48e2c706dc7504524d4,0x3f31008312baa9c706dc7503ce34c],[0x3f3101051876585d655abf0c69aab,0x3f3101c824a9238a1835db7597619,0x3f3101c824a9238a1d35db7597619,0x3f32000108312baa9a279a534e3d075c6da5565f6d628607de4d4,0x3f32000108312baa9a279a534e3d075c6da556df6d628607de4d4,0x3f32000108312baa9a27c706da5565d86472092a48e28607de4d4,0x3f32000108312baa9a27c70bda5565d86472092a48e28607de4d4,0x3f3100015565f6d74ce08628e428b,0x3f3100015565f6d74ce28607de4d4,0x3f310001556df6d74ce08628e428b,0x3f310001556df6d74ce28607de4d4,0x3f31000155a6f0c72ce08628e428b,0x3f31000155a6f0c72ce28607de4d4,0x3f31000155abf0c72ce08628e428b,0x3f31000155abf0c72ce28607de4d4,0x3f3100420c4aeaa689f3cb1c1b695],[0x3f3100420c4aeaa689f3cb1c2f695,0x3f3100420c4aeaa689f3d35d97595,0x3f3100420c4aeaa689f3d35db7595,0x3f31004230d9669e8a73cb1c1b695,0x3f31004230d9669e8a73cb1c2f695,0x3f31004230d9669e8a73d35d97595,0x3f31004230d9669e8a73d35db7595,0x3f3101051876585d6df6d67a29aab,0x3f3101051876585d6df6d74a29aab,0x3f31034e3d075c6dabf0c72a279a5,0x3f31041149379f821cb1c2f69b71d,0x3f32000108312baa9a279a534e3d075c6da5565f6d748607de4d4,0x3f32000108312baa9a32c706da5565d86472092a48e28607de4d4,0xfd83706da54108312baa9cb1,0xfd8370bda54108312baa9cb1,0x3f3101c824a9238b1c2f695597619],[0x3f3200015565f6d74cf2c70bda6dc7503ce34c08310518720928b,0x3f320001556df6d74cf2c70bda6dc7503ce34c08310518720928b,0x3f32000155a6f0c72cf4d76dd65d864718510308c34e3d04524d4,0xfd70800420c41461c824a2cc34e3d04524d45565d865a6dc75e7e08628e49669e8a6aaf0c72cf4d76]]
end FullTurnCertificate
