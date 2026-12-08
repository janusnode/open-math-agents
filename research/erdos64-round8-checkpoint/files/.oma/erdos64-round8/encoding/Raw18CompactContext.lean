import Raw18FastInputs
import Raw18CompactLengthInputs
import PackedHybrid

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

def raw18PooledWords : List (List ℕ) := [[0x1fe1c760c593369a33e6ad5ec59b5860c2,0x1fe1c760c593369a33e6b566c57ad5654b,0x1fe1c760c593369a33e6cb5ec59b5860c2,0x1fe1c760c593369a33e6cb66c57ad5654b,0x1fe1c760c593369a33e6cb92c57ad5654b,0x1fe1c760c593369a33e6cb931d7ad5654b,0x1fe1c760c593369a33e6cb931d9b5860c2,0x1fe1c760c5943898b1e4ad5ec59b5860c2,0x1fe1c760c5943898b1e4b566c57ad5654b,0x1fe1c760c5943898b1e4cb9ac57ad5654b,0x1fe1c760c5943898b1e4cb9b3d7ad5654b,0x1fe1c760c5943898b1e4cb9b3d9b5860c2,0xff3e255952d83164cda68cf9abd6,0xff3e261830983164cda68cf9acda,0x1fe1c760c593369a33e6cb93857ad5654b,0x1fe1c760c593369a33e6cb93859b5860c2],[0x1fe1c760c593369a33e6e15ec59b5860c2,0x1fe1c760c593369a33e6e166c57ad5654b,0xff3e256ab2a5b062ca1c4c58f257,0xff3e25ac30613062ca1c4c58f259,0xff3e26da54663164cda68cf9b2ee,0xff3e26dd94663164cda68cf9b2ee,0xff3e2739d3663164cda68cf9b2f2,0xff3e273e93663164cda68cf9b2f2,0x1fe1c760c664d9dcf971ad5ec59b5860c2,0x1fe1c760c664d9dcf971b566c57ad5654b,0x1fe1c760c664de9cf971ad5ec59b5860c2,0x1fe1c760c664de9cf971b566c57ad5654b,0x1fe1c760c6651a5b776fad5ec59b5860c2,0x1fe1c760c6651a5b776fb566c57ad5654b,0x1fe1c760c6651d9b776fad5ec59b5860c2,0x1fe1c760c6651d9b776fb566c57ad5654b],[0x1fe1c7610a0b970de84f9dcf957ad5654b,0x1fe1c762c99b4d19f365c98f7eedb4a8cc,0x1fe1c762c99b4d19f365c98f7eedbb28cc,0x1fe1c762c99b4d19f365c98f8f2e73a6cc,0x1fe1c762c99b4d19f365c98f8f2e7d26cc,0x1fe1c762ca1c4c58f265cd9f7eedb4a8cc,0x1fe1c762ca1c4c58f265cd9f7eedbb28cc,0x1fe1c762ca1c4c58f265cd9f8f2e73a6cc,0x1fe1c762ca1c4c58f265cd9f8f2e7d26cc,0x1fe1c764cda356cde84f9dcf964c78a243,0xff3e259b5860c260c664d9dcf958,0xff3e259b5860c260c664de9cf958,0xff3e259b5860c260c6651a5b7758,0xff3e259b5860c260c6651d9b7758,0x1fe1c7610a0e1b56776da54ea47912654b,0x1fe1c764cda68cf9b76da54ea478d16243],[0x1fe1c768d5b37a13e74d994766ddd9b3e8,0x1fe1c76ee1cc1c36acd8afcb9f49b3a7d0,0x1fe1c76ee1cc1c36acd8e3cb9f49b3a7d0,0x1fe1d760c593369a33e6cb931e28916347a94e9519936773e566c57ad5654b,0x1fe1d760c593369a33e6cb931e28916347a94e9519937a73e566c57ad5654b,0x1fe1d760c593369a33e6cb9376da54664d9d3e83770e60e1b566c57ad5654b,0x1fe1d760c593369a33e6cb9376dd94664d9d3e83770e60e1b566c57ad5654b,0x1fe1c760c664d9dcf971e15ec59b5860c2,0x1fe1c760c664d9dcf971e166c57ad5654b,0x1fe1c760c664de9cf971e15ec59b5860c2,0x1fe1c760c664de9cf971e166c57ad5654b,0x1fe1c760c6651a5b776fe15ec59b5860c2,0x1fe1c760c6651a5b776fe166c57ad5654b,0x1fe1c760c6651d9b776fe15ec59b5860c2,0x1fe1c760c6651d9b776fe166c57ad5654b,0x1fe1c762c99b4d19f365c9c37eedb4a8cc],[0x1fe1c762c99b4d19f365c9c37eedbb28cc,0x1fe1c762c99b4d19f365c9c38f2e73a6cc,0x1fe1c762c99b4d19f365c9c38f2e7d26cc,0x1fe1c762ca1c4c58f265cdc37eedb4a8cc,0x1fe1c762ca1c4c58f265cdc37eedbb28cc,0x1fe1c762ca1c4c58f265cdc38f2e73a6cc,0x1fe1c762ca1c4c58f265cdc38f2e7d26cc,0x1fe1c768d5b37a13e74de9cf964cb9b3e8,0x1fe1c768d5b37a13e74de9cf971cb9b3e8,0x1fe1c78916347a94e951d9b776fcb931e2,0x1fe1c78f224caab5abd8dfbb6eca34a9d4,0x1fe1d760c593369a33e6cb931e28916347a94e9519936773e5c6c57ad5654b,0x1fe1d760c593369a33e6cbbf76da54664d9d3e83770e60e1b566c57ad5654b,0xff3e26da54663164cda68cf9b7ee,0xff3e26dd94663164cda68cf9b7ee,0x1fe1c76ee1cc1c36aceedbb28cc9b3a7d0],[0x1fe1d760c664d9dcf971e1bf76dd946953a91e345890d93368d5b3770e60c2,0x1fe1d760c664de9cf971e1bf76dd946953a91e345890d93368d5b3770e60c2,0x1fe1d760c6651a5b776fe1c7973e93674fa0ddb3568cd9438916347912654b,0x3fce64c18b266d1ab66ee1cc1850e2458d1e449952e64d9d3e851a54ea55ad5ec59b587163c997367d1b776fe1c7973]]
end FullTurnCertificate
