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

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw18PatternAssignment0 : Fin 12 → Option (Fin 44) := packedAssignment 0xfffffffffffffda556
def raw18PatternAssignment1 : Fin 12 → Option (Fin 44) := packedAssignment 0xfffffffffffffda556
def raw18PatternAssignment2 : Fin 12 → Option (Fin 44) := packedAssignment 0xfffffffffffffda556
def raw18PatternAssignment3 : Fin 12 → Option (Fin 44) := packedAssignment 0xfffffffffffffda556
def raw18PatternAssignment4 : Fin 12 → Option (Fin 44) := packedAssignment 0xfffffffffffffda556
def raw18PatternAssignment191 : Fin 12 → Option (Fin 44) := packedAssignment 0xffffffffffff6da556
def raw18PatternAssignment378 : Fin 12 → Option (Fin 44) := packedAssignment 0x5ffffffffffffda556
def raw18PatternAssignment379 : Fin 12 → Option (Fin 44) := packedAssignment 0x5ffffffffffffda556
def raw18PatternAssignment566 : Fin 12 → Option (Fin 44) := packedAssignment 0x5fffffffffff6da556
def raw18PatternJobs0 : List (ℕ×List ℕ) := [(541,[]),(556,[])]
def raw18PatternJobs1 : List (ℕ×List ℕ) := [(475,[]),(478,[])]
def raw18PatternJobs2 : List (ℕ×List ℕ) := [(0,[81,66,36,70,40,48,48,40,21,21,36,72,54,38,38,78,71,73,23,34,34,68,64]),(397,[57,10,10,12,2,2,23,5,5,16,14]),(398,[26,0,7]),(400,[58,11,11,13,3,3,23,6,6,17,15])]
def raw18PatternJobs3 : List (ℕ×List ℕ) := [(401,[27,1,8]),(463,[50,9,4]),(464,[49]),(466,[27,1,8])]
def raw18PatternJobs4 : List (ℕ×List ℕ) := [(469,[45,12,18]),(472,[45,13,19]),(475,[26,0,7]),(478,[50,9,4])]
def raw18PatternJobs5 : List (ℕ×List ℕ) := [(479,[52]),(529,[31,8,1]),(530,[31,8,1]),(535,[43,19,13])]
def raw18PatternJobs6 : List (ℕ×List ℕ) := [(541,[49,4,9]),(544,[74,4,9]),(550,[43,18,12]),(556,[30,7,0])]
def raw18PatternJobs7 : List (ℕ×List ℕ) := [(557,[30,7,0]),(607,[62,15,6,17,11,3,11,21,13,6,3]),(622,[61,14,5,16,10,2,10,21,12,5,2])]
def raw18PatternJobs8 : List (ℕ×List ℕ) := [(0,[82,66,36,70,40,47,47,40,20,20,36,72,53,37,37,77,71,76,23,33,33,67,63]),(397,[57,10,10,12,2,2,23,5,5,16,14]),(398,[26,0,7]),(400,[58,11,11,13,3,3,23,6,6,17,15])]
def raw18PatternJobs9 : List (ℕ×List ℕ) := [(401,[27,1,8]),(463,[46,9,4]),(464,[46]),(466,[27,1,8])]
def raw18PatternJobs10 : List (ℕ×List ℕ) := [(469,[44,12,18]),(472,[44,13,19]),(475,[26,0,7]),(478,[50,9,4])]
def raw18PatternJobs11 : List (ℕ×List ℕ) := [(479,[52]),(529,[29,8,1]),(530,[29,8,1]),(535,[43,19,13])]
def raw18PatternJobs12 : List (ℕ×List ℕ) := [(541,[49,4,9]),(544,[52,4,9]),(550,[43,18,12]),(556,[28,7,0])]
def raw18PatternJobs13 : List (ℕ×List ℕ) := [(557,[28,7,0]),(607,[60,15,6,17,11,3,11,20,13,6,3]),(622,[59,14,5,16,10,2,10,20,12,5,2])]
def raw18PatternJobs14 : List (ℕ×List ℕ) := [(0,[80,65,35,69,39,48,41,39,21,21,35,54,54,38,38,78,41,73,22,34,34,68,64]),(397,[55,10,10,12,2,2,22,5,5,16,14]),(398,[24,0,7]),(400,[56,11,11,13,3,3,22,6,6,17,15])]
def raw18PatternJobs15 : List (ℕ×List ℕ) := [(401,[25,1,8]),(463,[79,9,4]),(464,[32]),(466,[25,1,8])]
def raw18PatternJobs16 : List (ℕ×List ℕ) := [(469,[45,12,18]),(472,[45,13,19]),(475,[24,0,7]),(478,[75,9,4])]
def raw18PatternJobs17 : List (ℕ×List ℕ) := [(479,[51]),(529,[31,8,1]),(530,[31,8,1]),(535,[42,19,13])]
def raw18PatternJobs18 : List (ℕ×List ℕ) := [(541,[32,4,9]),(544,[74,4,9]),(550,[42,18,12]),(556,[30,7,0])]
def raw18PatternJobs19 : List (ℕ×List ℕ) := [(557,[30,7,0]),(607,[62,15,6,17,11,3,11,21,13,6,3]),(622,[61,14,5,16,10,2,10,21,12,5,2])]
def raw18PatternJobs20 : List (ℕ×List ℕ) := [(0,[83,65,35,69,39,47,41,39,20,20,35,53,53,37,37,77,41,76,22,33,33,67,63]),(397,[55,10,10,12,2,2,22,5,5,16,14]),(398,[24,0,7]),(400,[56,11,11,13,3,3,22,6,6,17,15])]
def raw18PatternJobs21 : List (ℕ×List ℕ) := [(401,[25,1,8]),(463,[46,9,4]),(464,[32]),(466,[25,1,8])]
def raw18PatternJobs22 : List (ℕ×List ℕ) := [(469,[44,12,18]),(472,[44,13,19]),(475,[24,0,7]),(478,[75,9,4])]
def raw18PatternJobs23 : List (ℕ×List ℕ) := [(479,[51]),(529,[29,8,1]),(530,[29,8,1]),(535,[42,19,13])]
def raw18PatternJobs24 : List (ℕ×List ℕ) := [(541,[32,4,9]),(544,[51,4,9]),(550,[42,18,12]),(556,[28,7,0])]
def raw18PatternJobs25 : List (ℕ×List ℕ) := [(557,[28,7,0]),(607,[60,15,6,17,11,3,11,20,13,6,3]),(622,[59,14,5,16,10,2,10,20,12,5,2])]
def raw18ChunkNode566 : AssignmentTree 44 := .node raw18PatternAssignment566 (((raw18PatternJobs20.map (patternJobTree raw18PatternAssignment566 raw18ChunkFace4))++((raw18PatternJobs21.map (patternJobTree raw18PatternAssignment566 raw18ChunkFace4))++(raw18PatternJobs22.map (patternJobTree raw18PatternAssignment566 raw18ChunkFace4))))++((raw18PatternJobs23.map (patternJobTree raw18PatternAssignment566 raw18ChunkFace4))++((raw18PatternJobs24.map (patternJobTree raw18PatternAssignment566 raw18ChunkFace4))++(raw18PatternJobs25.map (patternJobTree raw18PatternAssignment566 raw18ChunkFace4)))))
def raw18ChunkNode379 : AssignmentTree 44 := .node raw18PatternAssignment379 (((raw18PatternJobs14.map (patternJobTree raw18PatternAssignment379 raw18ChunkFace4))++((raw18PatternJobs15.map (patternJobTree raw18PatternAssignment379 raw18ChunkFace4))++(raw18PatternJobs16.map (patternJobTree raw18PatternAssignment379 raw18ChunkFace4))))++((raw18PatternJobs17.map (patternJobTree raw18PatternAssignment379 raw18ChunkFace4))++((raw18PatternJobs18.map (patternJobTree raw18PatternAssignment379 raw18ChunkFace4))++(raw18PatternJobs19.map (patternJobTree raw18PatternAssignment379 raw18ChunkFace4)))))
def raw18ChunkNode378 : AssignmentTree 44 := .node raw18PatternAssignment378 ([raw18ChunkNode379]++[raw18ChunkNode566])
def raw18ChunkNode191 : AssignmentTree 44 := .node raw18PatternAssignment191 (((raw18PatternJobs8.map (patternJobTree raw18PatternAssignment191 raw18ChunkFace4))++((raw18PatternJobs9.map (patternJobTree raw18PatternAssignment191 raw18ChunkFace4))++(raw18PatternJobs10.map (patternJobTree raw18PatternAssignment191 raw18ChunkFace4))))++((raw18PatternJobs11.map (patternJobTree raw18PatternAssignment191 raw18ChunkFace4))++((raw18PatternJobs12.map (patternJobTree raw18PatternAssignment191 raw18ChunkFace4))++(raw18PatternJobs13.map (patternJobTree raw18PatternAssignment191 raw18ChunkFace4)))))
def raw18ChunkNode4 : AssignmentTree 44 := .node raw18PatternAssignment4 (((raw18PatternJobs2.map (patternJobTree raw18PatternAssignment4 raw18ChunkFace4))++((raw18PatternJobs3.map (patternJobTree raw18PatternAssignment4 raw18ChunkFace4))++(raw18PatternJobs4.map (patternJobTree raw18PatternAssignment4 raw18ChunkFace4))))++((raw18PatternJobs5.map (patternJobTree raw18PatternAssignment4 raw18ChunkFace4))++((raw18PatternJobs6.map (patternJobTree raw18PatternAssignment4 raw18ChunkFace4))++(raw18PatternJobs7.map (patternJobTree raw18PatternAssignment4 raw18ChunkFace4)))))
def raw18ChunkNode3 : AssignmentTree 44 := .node raw18PatternAssignment3 ([raw18ChunkNode4]++[raw18ChunkNode191])
def raw18ChunkNode2 : AssignmentTree 44 := .node raw18PatternAssignment2 ([raw18ChunkNode3]++[raw18ChunkNode378])
def raw18ChunkNode1 : AssignmentTree 44 := .node raw18PatternAssignment1 ([raw18ChunkNode2]++(raw18PatternJobs1.map (patternJobTree raw18PatternAssignment1 raw18ChunkFace1)))
def raw18ChunkNode0 : AssignmentTree 44 := .node raw18PatternAssignment0 ([raw18ChunkNode1]++(raw18PatternJobs0.map (patternJobTree raw18PatternAssignment0 raw18ChunkFace0)))
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw18_chunk_root_eq : raw18ChunkNode0.assignment=raw18ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw18_chunk_children_0 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport0 raw18ChunkNode0.assignment
      raw18ChunkRefFace0 (candidatePatterns raw18ChunkRefFace0.face raw18ChunkNode0.assignment)
      raw18ChunkNode0.children=true := by decide +kernel
theorem raw18_chunk_children_1 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport1 raw18ChunkNode1.assignment
      raw18ChunkRefFace1 (candidatePatterns raw18ChunkRefFace1.face raw18ChunkNode1.assignment)
      raw18ChunkNode1.children=true := by decide +kernel
theorem raw18_chunk_children_2 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport2 raw18ChunkNode2.assignment
      raw18ChunkRefFace2 (candidatePatterns raw18ChunkRefFace2.face raw18ChunkNode2.assignment)
      raw18ChunkNode2.children=true := by decide +kernel
theorem raw18_chunk_children_3 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport3 raw18ChunkNode3.assignment
      raw18ChunkRefFace3 (candidatePatterns raw18ChunkRefFace3.face raw18ChunkNode3.assignment)
      raw18ChunkNode3.children=true := by decide +kernel
theorem raw18_chunk_children_4 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport4 raw18ChunkNode4.assignment
      raw18ChunkRefFace4 (candidatePatterns raw18ChunkRefFace4.face raw18ChunkNode4.assignment)
      raw18ChunkNode4.children=true := by decide +kernel
theorem raw18_chunk_children_191 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport4 raw18ChunkNode191.assignment
      raw18ChunkRefFace4 (candidatePatterns raw18ChunkRefFace4.face raw18ChunkNode191.assignment)
      raw18ChunkNode191.children=true := by decide +kernel
theorem raw18_chunk_children_378 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport3 raw18ChunkNode378.assignment
      raw18ChunkRefFace3 (candidatePatterns raw18ChunkRefFace3.face raw18ChunkNode378.assignment)
      raw18ChunkNode378.children=true := by decide +kernel
theorem raw18_chunk_children_379 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport4 raw18ChunkNode379.assignment
      raw18ChunkRefFace4 (candidatePatterns raw18ChunkRefFace4.face raw18ChunkNode379.assignment)
      raw18ChunkNode379.children=true := by decide +kernel
theorem raw18_chunk_children_566 :
    checkRefinementChildren raw18ChunkPrune raw18ChunkSupport4 raw18ChunkNode566.assignment
      raw18ChunkRefFace4 (candidatePatterns raw18ChunkRefFace4.face raw18ChunkNode566.assignment)
      raw18ChunkNode566.children=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw18_pattern_checked_0 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport1 raw18ChunkPlan1 raw18PatternAssignment0
      raw18ChunkFace0 raw18PatternJobs0=true := by decide +kernel
theorem raw18_pattern_checked_1 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport2 raw18ChunkPlan2 raw18PatternAssignment1
      raw18ChunkFace1 raw18PatternJobs1=true := by decide +kernel
theorem raw18_pattern_checked_2 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment4
      raw18ChunkFace4 raw18PatternJobs2=true := by decide +kernel
theorem raw18_pattern_checked_3 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment4
      raw18ChunkFace4 raw18PatternJobs3=true := by decide +kernel
theorem raw18_pattern_checked_4 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment4
      raw18ChunkFace4 raw18PatternJobs4=true := by decide +kernel
theorem raw18_pattern_checked_5 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment4
      raw18ChunkFace4 raw18PatternJobs5=true := by decide +kernel
theorem raw18_pattern_checked_6 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment4
      raw18ChunkFace4 raw18PatternJobs6=true := by decide +kernel
theorem raw18_pattern_checked_7 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment4
      raw18ChunkFace4 raw18PatternJobs7=true := by decide +kernel
theorem raw18_pattern_checked_8 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment191
      raw18ChunkFace4 raw18PatternJobs8=true := by decide +kernel
theorem raw18_pattern_checked_9 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment191
      raw18ChunkFace4 raw18PatternJobs9=true := by decide +kernel
theorem raw18_pattern_checked_10 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment191
      raw18ChunkFace4 raw18PatternJobs10=true := by decide +kernel
theorem raw18_pattern_checked_11 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment191
      raw18ChunkFace4 raw18PatternJobs11=true := by decide +kernel
theorem raw18_pattern_checked_12 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment191
      raw18ChunkFace4 raw18PatternJobs12=true := by decide +kernel
theorem raw18_pattern_checked_13 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment191
      raw18ChunkFace4 raw18PatternJobs13=true := by decide +kernel
theorem raw18_pattern_checked_14 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment379
      raw18ChunkFace4 raw18PatternJobs14=true := by decide +kernel
theorem raw18_pattern_checked_15 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment379
      raw18ChunkFace4 raw18PatternJobs15=true := by decide +kernel
theorem raw18_pattern_checked_16 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment379
      raw18ChunkFace4 raw18PatternJobs16=true := by decide +kernel
theorem raw18_pattern_checked_17 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment379
      raw18ChunkFace4 raw18PatternJobs17=true := by decide +kernel
theorem raw18_pattern_checked_18 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment379
      raw18ChunkFace4 raw18PatternJobs18=true := by decide +kernel
theorem raw18_pattern_checked_19 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment379
      raw18ChunkFace4 raw18PatternJobs19=true := by decide +kernel
theorem raw18_pattern_checked_20 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment566
      raw18ChunkFace4 raw18PatternJobs20=true := by decide +kernel
theorem raw18_pattern_checked_21 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment566
      raw18ChunkFace4 raw18PatternJobs21=true := by decide +kernel
theorem raw18_pattern_checked_22 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment566
      raw18ChunkFace4 raw18PatternJobs22=true := by decide +kernel
theorem raw18_pattern_checked_23 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment566
      raw18ChunkFace4 raw18PatternJobs23=true := by decide +kernel
theorem raw18_pattern_checked_24 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment566
      raw18ChunkFace4 raw18PatternJobs24=true := by decide +kernel
theorem raw18_pattern_checked_25 :
    checkPatternJobs raw18EdgeValues raw18ChunkTargets raw18PooledWords raw18ChunkPrune
      raw18ChunkSupport5 raw18ChunkPlan5 raw18PatternAssignment566
      raw18ChunkFace4 raw18PatternJobs25=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw18_chunk_evidence_566 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport4 raw18ChunkPlan4 raw18ChunkNode566 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace4 raw18ChunkPlan5
    raw18ChunkNode566 raw18_chunk_children_566
  exact (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_20) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_21) (patternJobs_evidence raw18_pattern_checked_22))) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_23) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_24) (patternJobs_evidence raw18_pattern_checked_25))))
theorem raw18_chunk_evidence_379 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport4 raw18ChunkPlan4 raw18ChunkNode379 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace4 raw18ChunkPlan5
    raw18ChunkNode379 raw18_chunk_children_379
  exact (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_14) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_15) (patternJobs_evidence raw18_pattern_checked_16))) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_17) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_18) (patternJobs_evidence raw18_pattern_checked_19))))
theorem raw18_chunk_evidence_378 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport3 raw18ChunkPlan3 raw18ChunkNode378 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace3 raw18ChunkPlan4
    raw18ChunkNode378 raw18_chunk_children_378
  exact (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_379) (refinementEvidence_singleton raw18_chunk_evidence_566))
theorem raw18_chunk_evidence_191 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport4 raw18ChunkPlan4 raw18ChunkNode191 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace4 raw18ChunkPlan5
    raw18ChunkNode191 raw18_chunk_children_191
  exact (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_8) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_9) (patternJobs_evidence raw18_pattern_checked_10))) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_11) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_12) (patternJobs_evidence raw18_pattern_checked_13))))
theorem raw18_chunk_evidence_4 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport4 raw18ChunkPlan4 raw18ChunkNode4 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace4 raw18ChunkPlan5
    raw18ChunkNode4 raw18_chunk_children_4
  exact (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_2) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_3) (patternJobs_evidence raw18_pattern_checked_4))) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_5) (refinementEvidence_append (patternJobs_evidence raw18_pattern_checked_6) (patternJobs_evidence raw18_pattern_checked_7))))
theorem raw18_chunk_evidence_3 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport3 raw18ChunkPlan3 raw18ChunkNode3 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace3 raw18ChunkPlan4
    raw18ChunkNode3 raw18_chunk_children_3
  exact (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_4) (refinementEvidence_singleton raw18_chunk_evidence_191))
theorem raw18_chunk_evidence_2 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport2 raw18ChunkPlan2 raw18ChunkNode2 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace2 raw18ChunkPlan3
    raw18ChunkNode2 raw18_chunk_children_2
  exact (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_3) (refinementEvidence_singleton raw18_chunk_evidence_378))
theorem raw18_chunk_evidence_1 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport1 raw18ChunkPlan1 raw18ChunkNode1 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace1 raw18ChunkPlan2
    raw18ChunkNode1 raw18_chunk_children_1
  exact (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_2) (patternJobs_evidence raw18_pattern_checked_1))
theorem raw18_chunk_evidence_0 :
    RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune
      raw18ChunkSupport0 raw18ChunkPlan0 raw18ChunkNode0 := by
  apply refinementEvidence_node _ _ _ _ raw18ChunkRefFace0 raw18ChunkPlan1
    raw18ChunkNode0 raw18_chunk_children_0
  exact (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_1) (patternJobs_evidence raw18_pattern_checked_0))
theorem raw18_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch18.target.vertexCount rawPatch18.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw18ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert := raw18_chunk_evidence_0
  rw [←raw18_edge_values] at hcert
  exact rawPatch_transition_of_lengthEvidence avoid cover rawPatch18 rawPatch18_positive
    raw18FastNeighbors raw18FastOracle raw18CompactLengthOracle
    raw18_fast_neighbors_valid raw18_fast_oracle_valid raw18_compact_length_summary
    raw18ChunkTargets raw18ChunkSupport0 raw18ChunkPlan0 raw18ChunkNode0
    raw18_chunk_root_support raw18_chunk_root_eq raw18_chunk_plan_valid raw18_chunk_plan_faces hcert f

#print axioms raw18_chunked_transition
end FullTurnCertificate
