import Raw18FastInputs
import Raw18CompactLengthInputs
import PackedWordHybrid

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

def raw18PooledWords : List (List ℕ) := [[0x3f2ca9238a181fa6aac40c204040c,0x3f51379f8218a3a6aac40c204040c,0x3f2ca9238a1828a6aac40c204040c,0x3f51379f8218a8a6aac40c204040c,0x3f51379f8219e8a6aac40c204040c,0x3f51379f8269e8a6aac40c204040c,0x3f2ca9238a69e8a6aac40c204040c,0x3f2ca9238a181f9e694d30204040c,0x3f51379f8218a39e694d30204040c,0x3f51379f821a689e694d30204040c,0x3f51379f82aa689e694d30204040c,0x3f2ca9238aaa689e694d30204040c,0xfdf829aab1030810144de358,0xfe38a9aab10308100b2a4358,0x3f51379f8339e8a6aac40c204040c,0x3f2ca9238b39e8a6aac40c204040c],[0x3f2ca9238a1833a6aac40c204040c,0x3f51379f8218b3a6aac40c204040c,0xfe09e694d30204051379f358,0xfe29e694d3020402ca923358,0xff1a29aab10308155a6f0358,0xff1a29aab10308155abf0358,0xff5a29aab1030815565f6358,0xff5a29aab103081556df6358,0x3f2ca9238a181fd35d9759504040c,0x3f51379f8218a3d35d9759504040c,0x3f2ca9238a181fd35db759504040c,0x3f51379f8218a3d35db759504040c,0x3f2ca9238a181fcb1c1b69504040c,0x3f51379f8218a3cb1c1b69504040c,0x3f2ca9238a181fcb1c2f69504040c,0x3f51379f8218a3cb1c2f69504040c],[0x3f51379f835d976191c824a2c040c,0x3f55a6f0c729a7a29aab10308140c,0x3f55abf0c729a7a29aab10308140c,0x3f5565f6d749a7a29aab10308140c,0x3f556df6d749a7a29aab10308140c,0x3f55a6f0c72aa9a279a534c08140c,0x3f55abf0c72aa9a279a534c08140c,0x3f5565f6d74aa9a279a534c08140c,0x3f556df6d74aa9a279a534c08140c,0x3f30d9669f5d976191c61440c240c,0xfe1d765d654100b2a48e2358,0xfe1d76dd654100b2a48e2358,0xfe1c706da54100b2a48e2358,0xfe1c70bda54100b2a48e2358,0x3f51349141d71bc318a390a2c040c,0x3f30d38f41d71bc31a6aac40c240c],[0x3faeaa71c2f6955976191c614440c,0x3f6585d6df6d608628e428920740c,0x3f6585d6df6d748628e428920740c,0x3f51379f8218b5d9759569b71d40f38d9669e8a6aac40c204080c,0x3f51379f8218b5db759569b71d40f38d9669e8a6aac40c204080c,0x3f51379f8218a390a2481d961759569bc319e8a6aac40c204080c,0x3f51379f8218a390a2481d96175956afc319e8a6aac40c204080c,0x3f2ca9238a1833d35d9759504040c,0x3f51379f8218b3d35d9759504040c,0x3f2ca9238a1833d35db759504040c,0x3f51379f8218b3d35db759504040c,0x3f2ca9238a1833cb1c1b69504040c,0x3f51379f8218b3cb1c1b69504040c,0x3f2ca9238a1833cb1c2f69504040c,0x3f51379f8218b3cb1c2f69504040c,0x3f55a6f0c72ce7a29aab10308140c],[0x3f55abf0c72ce7a29aab10308140c,0x3f5565f6d74ce7a29aab10308140c,0x3f556df6d74ce7a29aab10308140c,0x3f55a6f0c72ce9a279a534c08140c,0x3f55abf0c72ce9a279a534c08140c,0x3f5565f6d74ce9a279a534c08140c,0x3f556df6d74ce9a279a534c08140c,0x3faeaa689f5db75976191c614440c,0x3faeaa68d35db75976191c614440c,0x3f9669e8cb1c2f69b71d40f38d40c,0x3f75c6dabf0c728607de4d245040c,0x3f51379f821d35d9759569b71d40f38d9669e8a6aac40c204080c,0x3f51379f8218a390a2481d961759569bc31ca8a6aac40c204080c,0xff1ca9aab10308155a6f0358,0xff1ca9aab10308155abf0358,0x3f6585d655abf0c628e428920740c],[0x3f2ca2481c61440c230d38f41d71b6afc31cb3d35d9759504080c,0x3f2ca2481c61440c230d38f41d71b6afc31cb3d35db759504080c,0x3f51349140f38d3020c41461d96175b7db5d33cb1c1b69504080c,0xff6d74cf2c70aeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040097]]
end FullTurnCertificate
