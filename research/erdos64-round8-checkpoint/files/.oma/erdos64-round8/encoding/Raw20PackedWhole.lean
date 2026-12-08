import Raw20FastInputs
import Raw20CompactLengthInputs
import PackedHybrid

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw20ChunkTargets : List NextTarget := []
def raw20ChunkPrune : PartialState (Fin 48) → Bool :=
  lengthDegreePrune raw20FastNeighbors raw20CompactLengthOracle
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

def raw20PooledWords : List (List ℕ) := [[0x1fe1c764c584282e5c37a16b0e2c7932b3,0xff3e23971b2d59b1121b262c2141,0x1fe1c764c584282e5c6cb36b0e2c7932b3,0x1fe1c764c584282e5c6cd78b0dab362243,0x1fe1c764c584282e5c6ce18b0dab362243,0x1fe1c764c584282e5c6cd76b0e2c7932b3,0x1fe1c764c584282e5c6ce16b0e2c7932b3,0x1fe1c764c584282e5c37a1df0dab362243,0xff3e23971b3859b1121b262c2141,0xff3e251a586d59b1121b262c25ca,0xff3e251a54ed59b1121b262c25ca,0x1fe1c764c5842835eb55a94e9776cd5a33,0x1fe1c764c584282e5c376dde4478d16243,0x1fe1c764c584282e5c37a1de4478d16243,0x3fcf8ce3670c36acd8890d931610a0b9,0xff3e24fa1ded59b1121b263326ce],[0xff3e23971b35d9b1121b262c2141,0x1fe1c764c584282e5c6cd7c70dab362243,0x1fe1c764c584282e5c6ce1c70dab362243,0x1fe1c764c5842835eb55a94e95ab362243,0x3fcf8ce366bc36acd8890d931610a0b9,0x3fcf8d4a9e2c36acd8890d931612e551,0x1fe1c764c5842835eb55a96b0e2c7932b3,0x1fe1c764c584282e5c37a1dfb62c7932b3,0x1fe1c764c5842835eb55a94fb776cd5a33,0x1fe1c764c5842835eb55a94e962c7932b3,0xff3e23971b35f1b1121b262c2141,0xff3e23971b3871b1121b262c2141,0xff3e24e9b318b287122c68fde84f,0x3fcf8ce366be36acd8890d931610a0b9,0x3fcf8ce3670e36acd8890d931610a0b9,0x1fe1c764c584282e5c376ddfb5ab362243],[0x1fe1c764c584282e5c37a1dfb5ab362243,0x1fe1c764c5842835eb66cfa34ead762243,0x1fe1c764c584282e5c376ddfb478d16243,0x1fe1c764c584282e5c37a1dfb478d16243,0x1fe1c764c584b95264478dde8376cd5a33,0x1fe1c764c584b9546953edde8376cd5a33,0x1fe1c764c5842835eb55a94e973b362243,0x1fe1c764c664d9d3e83771b30dab362243,0xff3e24fa1dfb59b1121b263326ce,0xff3e251a5ced59b1121b262c25ca,0x1fe9b48b12c74,0x1fe9b49547a49,0x1fe9b4e946549,0x1fe1c764c5842835eb55a94f0dab362243,0x1fe1c764c584b9546953b36b0e2c7932b3,0xff3e251a54f9d9b1121b262c25ca],[0xff3e251e786d59b1121b262c25ca,0xff3e251e986d59b1121b262c25ca,0x3fcf8d4a9f3c36acd8890d931612e551,0x1fe9b48b12c72,0x1fe9b48b12c73,0x1fe1c764c584282e5c376dde953b362243,0x1fe1c764c584282e5c376ddfb758d16243,0x1fe1c764c584282e5c376ddfb75b362243,0x1fe1c764c584282e5c37a1de953b362243,0x1fe1c764c584282e5c37a1dfb758d16243,0x1fe1c764c584282e5c37a1dfb75b362243,0x1fe1c764c584282e5c6cd7c64478d16243,0x1fe1c764c584282e5c6ce1c64478d16243,0x1fe1c764c5842835eb55a98b0dab362243,0x1fe1c764c5842835eb55a9d7b776cd5a33,0x1fe1c764c584b95264478db1c376cd5a33],[0xff3e24fa1dfb75b1121b263326ce,0xff3e251a54ea59b1121b262c25ca,0xff3e251a5cad59b1121b262c25ca,0xff3e251e586d59b1121b262c25ca,0x3fcf8d43bf6c36acd8890d931993674f,0x1fe1c764c584282e5c376dde953a962243,0x1fe1c764c584282e5c376dde953e962243,0x1fe1c764c584282e5c376ddfb53a962243,0x1fe1c764c584282e5c376ddfb75e916243,0x1fe1c764c584282e5c376ddfb75e962243,0x1fe1c764c584282e5c37a1de953a962243,0x1fe1c764c584282e5c37a1de953e962243,0x1fe1c764c584282e5c37a1dfb53a962243,0x1fe1c764c584282e5c37a1dfb75e916243,0x1fe1c764c584282e5c37a1dfb75e962243,0x1fe1c764c584282e5c6cd7c795ab362243],[0x1fe1c764c584282e5c6ce1c795ab362243,0x1fe1c764c584b9546971d7b1c376cd5a33,0x1fe1c764c584b9546971e1b1c376cd5a33,0x1fe1c764c664d9d3e83771b35f1b362243,0x1fe1c764c664d9d3e83771b35f1c7932b3,0x1fe1c764c664d9d3e83771b3871b362243,0x1fe1c764c664d9d3e83771b3871c7932b3,0xff3e251a54fa59b1121b262c25ca,0xff3e273c586d59b1122c68f224f4,0x1fe1c762c2141af5aad4a74bbd09f3a6cc,0x1fe1c764c584282e5c37a11e475c7932b3,0x1fe1c764c584282e5c37a1de953c7932b3,0x1fe1c764c584282e5c37a1dfb75c7932b3,0x1fe1c764c584282e5c6cd7c7962c7932b3,0x1fe1c764c584282e5c6ce1c7962c7932b3,0x1fe1c764c5842835eb55a94f95ab362243],[0x1fe1c764c5842835eb55a94f962c7932b3,0x1fe1c764c5842835eb55a94fa5ab362243,0x1fe1c764c584b9526447d7b1c376cd5a33,0x1fe1c764c584b9526447e1b1c376cd5a33,0x1fe1c764c584b9546975edde8376cd5a33,0xff3e2366ad19b287122c68f23b77,0xff3e24184c18b287122c6d7b1c39,0xff3e24184c18b287122c6e1b1c39,0xff3e24e9b318b287122c6edde84f,0xff3e251a54ea73b1121b262c25ca,0xff3e251a54f959b1121b262c25ca,0xff3e251e9ced59b1121b262c25ca,0xff3e277edd6d59b1121b266d1ab6,0xff3e453e78f161b566c4486c98b0972a8d2,0x7fa6db9f4a32a4c8,0x7fa6dba458962cf3],[0x1fe1c764c584282e5c6cd7c79478d16243,0x1fe1c764c584282e5c6ce1c79478d16243,0x1fe1c764c5842835eb66cfa34ead716243,0x1fe1c764c584b9526475edde8376cd5a33,0x1fe1c764c584b9546953c78b0dab362243,0x3fcf8ce60c260c59438916347e3af638,0x3fcf8ce60c260c59438916347e3c3638,0xff3e46cd7c7161b566c4486c98b08505cb8,0xff3e46ce1c7161b566c4486c98b08505cb8,0x1fe1c764c584282e5c37a11e475e9932b3,0x1fe1c764c584282e5c37a1de953a9932b3,0x1fe1c764c584282e5c37a1de953e9932b3,0x1fe1c764c584282e5c37a1dfb53a9932b3,0x1fe1c764c584282e5c37a1dfb75e9932b3,0x1fe1c764c5842835eb55a94e973c7932b3,0x1fe1c764c584b9527962c3b1c376cd5a33],[0x1fe1c764c584b9527971d7b1c376cd5a33,0x1fe1c764c584b9527971e1b1c376cd5a33,0x1fe1c764c664d9d3e83771b35f18d16243,0x1fe1c764c664d9d3e83771b38718d16243,0x1fe1c764c664d9d3e877b36b0e2c7932b3,0x1fe1c764cda356ddfb5195264478d16243,0x1fe1c782e5c37a11e4499546953a956b57,0x1fe2448716c71,0xff3e23063326ce9f42d61a54654b,0xff3e2366ad19b287122c68fd7b77,0xff3e24184c18b287122f1d7b1c39,0xff3e24184c18b287122f1e1b1c39,0xff3e24e9b318b287122f5edde84f,0xff3e251a54fa73b1121b262c25ca,0xff3e251a5cf959b1121b262c25ca,0xff3e251e7cad59b1121b262c25ca],[0xff3e252a32a5b062c99b46adbbf6,0xff3e276a54654b60c664d9d3e877,0xff3e277a54ea59b1121b266d1ab6,0xff3e277a54ed59b1121b266d1ab6,0xff3e277ed4a9d9b1121b266d1ab6,0xff3e277ed4ea59b1121b266d1ab6,0xff3e277edd7a59b1121b266d1ab6,0x3fcf8d43bf6eb6acd8890d931993674f,0x3fcf8d43bf6ebd2cd8890d931993674f,0x3fcf8d4a9d4c36acd8890d931612e551,0x3fcf8d4a9d4e76acd8890d931612e551,0x3fcf8d4a9f3e56acd8890d931612e551,0x3fcf8d4b962c36acd8890d931612e551,0x3fcf8d4b9e2c36acd8890d931612e551,0x1fe9b48963a45,0x7fa6da3458963973],[0x7fa6da3458963a75,0x1fe9b86cd5a33cbd7b77,0x7fa7062c68f41bb8d966c44,0x7fa706c59b541bb8d91a2c4,0x7fa707bb66ad19e5c9529d2,0x7fa707bb66ad19e5c9529f6,0x7fa707bb66ad19e5c9d29d2,0x7fa707bb66ad19e5c9d3af6,0x1fe1c7610a0b971b38588916347912654b,0x1fe1c764c5842835eb55a94fa73b362243,0x1fe1c764c584b9526447e9d7b776cd5a33,0x1fe1c764c584b9546977a0ddc6ce162243,0x1fe1c764c584b954795ac3b1c376cd5a33,0x1fe1c764c584b9547962c3b1c376cd5a33,0x1fe1c764c584b9547971d7b1c376cd5a33,0x1fe1c764c584b9547971e1b1c376cd5a33],[0xff3e263c586d59b1122c68f23a73,0xff3e263c586d59b1122c68f23af4,0xff3e26ce186d59b1122c68f41bb8,0xff3e272c586d59b1122c68f224f3,0xff3e277a54ea73b1121b266d1ab6,0xff3e277a54fa59b1121b266d1ab6,0xff3e277ed4a9f3b1121b266d1ab6,0xff3e277ed4ea73b1121b266d1ab6,0xff3e277edd7a73b1121b266d1ab6,0x3fcf8d4a9f4c36acd8890d931612e551,0x3fcf8d4a9f4e76acd8890d931612e551,0x7fa6da34589639f4,0x7fa6db9458962cf3,0x7fa6dba75b362245,0x1fe9b8eb1a2c4b1679f4,0x1fe1c762c2141af5aad4ebdbbd09f3a6cc],[0x1fe1c762c25caa34baf6eed9bd09f3a6cc,0x1fe1c764c584282e5c6cd7ab4e8cf16243,0x1fe1c764c584282e5c6cd7c7973e916243,0x1fe1c764c584282e5c6ce1c7973e916243,0x1fe1c764c5842835eb55a94fa62c7932b3,0x1fe1c764c5842835eb55a9cf95ab362243,0x1fe1c764c5842835eb55a9cf962c7932b3,0x1fe1c764c5842835eb66cfa34ead7c7943,0x1fe1c764c584b9526473c78b0dab362243,0x1fe1c764c584b9526473e58b0dab362243,0x1fe1c764c584b9526475e98b0dab362243,0x1fe1c764c584b9546953e9d7b776cd5a33,0x1fe1c764c584b9546973e56b0e2c7932b3,0x1fe1c764c584b9546973e58b0dab362243,0x1fe1c764c584b95470dab3de8376cd5a33,0x1fe1c764c664d9d3e83771b35f1e516243],[0x1fe1c764c664d9d3e83771b3871e516243,0x1fe1c764c664d9d3e877ed264478d16243,0x1fe1c782e5c376ddfb499546953a956b57,0x1fe2448716c75,0xff3e23063326ce9f42d61eb4654b,0xff3e23287122c68f23b776cd5a33,0xff3e2366ad19b287122c6e9d7b77,0xff3e24c62c25ca9323b77a13e74d,0xff3e251a54f9f2b1121b262c25ca,0xff3e251e9cf959b1121b262c25ca,0xff3e255a94f161b541bb87306bd6,0xff3e255a94fad9b541bb87306bd6,0xff3e255a94fae1b541bb87306bd6,0xff3e273e586d59b1122c68f224f4,0xff3e275a32a5b062c99b46adbbf6,0xff3e276eb4654b60c664d9d3e877],[0xff3e277a54fa73b1121b266d1ab6,0x3fcf8ce366be3cacd8890d931610a0b9,0x3fcf8ce3670e3cacd8890d931610a0b9,0x3fcf8ce60c260c59438916372e3af638,0x3fcf8ce60c260c59438916372e3c3638,0x3fcf8d3e74d98c5943891634791dbbd0,0x3fcf8d3e74d98c59438916347ebdbbd0,0x3fcf8d4a9d4c36acd8890d93368d5b77,0x3fcf8d4a9d4e76acd8890d93368d5b77,0x3fcf8d4e951952d83164cda356ddfb75,0x3fcf8dcf962c36acd8890d931612e551,0x3fcf8dd39e2c36acd8890d931612e551,0x3fcf8dda951c36acd8890d93368d5b77,0x3fcf8dda951e76acd8890d93368d5b77,0x3fcf8dda953c36acd8890d93368d5b77,0x3fcf8dda953e76acd8890d93368d5b77],[0x3fcf8dda9d4c36acd8890d93368d5b77,0x3fcf8dda9d4e76acd8890d93368d5b77,0x3fcf8ddbad1a56acd8890d93368d5b77,0x3fcf8ddbad3a56acd8890d93368d5b77,0x3fcf8ddbaf4c36acd8890d93368d5b77,0x3fcf8ddbaf4e76acd8890d93368d5b77,0x3fcf8dddb3568cd94389163479127af6,0xff3e453e7cb161b566c4486c98b0972a8d2,0xff3e477ed4a8e1b566c4486c98cc9b3a7d0,0xff3e477ed4a9e1b566c4486c98cc9b3a7d0,0xff3e477edd7161b566c4486c98cc9b3a7d0,0xff3e477edd7a61b566c4486c98cc9b3a7d0,0x7fa6da2c4b1d39c6,0x7fa6da3458963a73,0x7fa6da4caa3d3ac8,0x7fa6db9c58962cf2],[0x7fa6db9c58962cf4,0x7fa6dbaf4a32a4c8,0x1fe9b88f1a2c4b1cb9f4,0x1fe9b8e5cfa519526447,0x1fe9b8e7d22c4b166d72,0x1fe9b8e7d3ad9b1122c6,0x7fa705ab466ca1f4ebdbbb6,0x7fa707bb66ad19b287d3af6,0x1fe1c7610a0b971b35f1e5cfa75912654b,0x1fe1c7610a0b971b3871e5cfa75912654b,0x1fe1c762c2141af5b367eb1a3d09f3a6cc,0x1fe1c762c2141af5b367ebdbbd09f3a6cc,0x1fe1c762c25ca93223c68bdbbd09f3a6cc,0x1fe1c764c584282e5c6cd7ab4e8cf62243,0x1fe1c764c584282e5c6cd7c6953a962243,0x1fe1c764c584282e5c6cd7c6953b362243],[0x1fe1c764c584282e5c6cd7c6953e962243,0x1fe1c764c584282e5c6cd7c7953a962243,0x1fe1c764c584282e5c6cd7c79738d16243,0x1fe1c764c584282e5c6cd7c7973b362243,0x1fe1c764c584282e5c6cd7c7973e962243,0x1fe1c764c584282e5c6ce1c6953a962243,0x1fe1c764c584282e5c6ce1c6953b362243,0x1fe1c764c584282e5c6ce1c6953e962243,0x1fe1c764c584282e5c6ce1c7953a962243,0x1fe1c764c584282e5c6ce1c79738d16243,0x1fe1c764c584282e5c6ce1c7973b362243,0x1fe1c764c584282e5c6ce1c7973e962243,0x1fe1c764c5842835eb55a94fa73c7932b3,0x1fe1c764c5842835eb55a94fa73e516243,0x1fe1c764c5842835eb66cf6b0e2c7932b3,0x1fe1c764c5842835eb66cfd64478d16243],[0x1fe1c764c5842835eb66cfd7b776cd5a33,0x1fe1c764c584b95264478dd7a73c7932b3,0x1fe1c764c584b9526475e9cf95ab362243,0x1fe1c764c584b9526475e9cf962c7932b3,0x1fe1c764c584b9527a73c78b0dab362243,0x1fe1c764c584b9527a73e56b0e2c7932b3,0x1fe1c764c584b9527a73e58b0dab362243,0x1fe1c764c584b9546953e9cf95ab362243,0x1fe1c764c584b9546953e9cf962c7932b3,0x1fe1c764c584b9547a73b36b0e2c7932b3,0x1fe1c764c584b9547a73c78b0dab362243,0x1fe1c764c584b9547a73e56b0e2c7932b3,0x1fe1c764c584b9547a73e58b0dab362243,0x1fe1c764c664d9d3e83771b35f1e562243,0x1fe1c764c664d9d3e83771b3871e562243,0x1fe1c764c664d9d3e877edd7a478d16243],[0x1fe1c764c664d9d3e877edd7a5ab362243,0x1fe1c764c664d9d3e877edd7a738d16243,0x1fe1c764c664d9d3e877edd7a73b362243,0x1fe1c76ed9ab46797263c586d59b1dbbd0,0x1fe1c7a54ea55ad9b3e8d3ab5ece1c7973,0x1fe1d764c584282e5c6cd7c7953a547b77a0ddb3568cf2e4c78b0dab362243,0x1fe1d764c584282e5c6cd7c7973a547b77a0ddb3568cf2e4c78b0dab362243,0x1fe1d764c584282e5c6cd7c7973e9d7b77a0ddb3568cf2e4c78b0dab362243,0x1fe1d764c584282e5c6ce1c7953a547b77a0ddb3568cf2e4c78b0dab362243,0x1fe1d764c584282e5c6ce1c7973e9d7b77a0ddb3568cf2e4c78b0dab362243,0x1fe1d764c5842835eb66cfa34ead7b1c37a1dfb75e90e258b36b0e2c7932b3,0x1fe1d764c584b95264478dcfa75edddb3770e60d7ad9b3e8d3ab5ece116243,0x1fe1d764c664d9d3e83770e60d7ad9b3e8d3ab5ece1c7973e9d7b776cd5a33,0x1fe1d764c664d9d3e83771b35f1e5cfa75edddb3568cf2e4c78b0dab362243,0xff3e24184c18b287122c6cf9ab57,0xff3e24d9d3e8778f224ca96c18cc],[0xff3e257ad9b3d9b1121b262c2141,0xff3e26bd8e1cc184c25caa34b971,0xff3e270d8e1cc184c25caa34b971,0xff3e272c586d59b1122c68f23a73,0xff3e273c586d59b1122c68f23af4,0x3fcf8d4a9f4c36acd8890d93368d5b77,0x3fcf8d4a9f4e76acd8890d93368d5b77,0xff3e438730613062ca1c48b1a3c8e5c75ec,0xff3e438730613062ca1c48b1a3c8e5c786c,0xff3e46cd7c7961b566c4486c98b08505cb8,0xff3e46ce1c7961b566c4486c98b08505cb8,0x1fe9b4a32a4f4,0x7fa6da258b3d7a45,0x7fa6dba519526475,0x1fe9b8e7ca2c4b166d74,0x1fe9b8e91a2c4b167973],[0x7fa707a758d16258b36b973]]
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw20PatternAssignment0 : Fin 12 → Option (Fin 48) := packedAssignment 0xfffffffffffffef207
def raw20PatternAssignment1 : Fin 12 → Option (Fin 48) := packedAssignment 0xfffffffffffffef207
def raw20PatternAssignment2 : Fin 12 → Option (Fin 48) := packedAssignment 0xfffffffffffffef207
def raw20PatternAssignment23 : Fin 12 → Option (Fin 48) := packedAssignment 0x67fffffffffffef207
def raw20PatternAssignment24 : Fin 12 → Option (Fin 48) := packedAssignment 0x67fffffffffffef207
def raw20PatternAssignment25 : Fin 12 → Option (Fin 48) := packedAssignment 0x67fffffffffffef207
def raw20PatternAssignment342 : Fin 12 → Option (Fin 48) := packedAssignment 0x67fffffdc6fffef207
def raw20PatternAssignment343 : Fin 12 → Option (Fin 48) := packedAssignment 0x67fffffdc6fffef207
def raw20PatternAssignment832 : Fin 12 → Option (Fin 48) := packedAssignment 0x67ffdc77fffffef207
def raw20PatternAssignment833 : Fin 12 → Option (Fin 48) := packedAssignment 0x67ffdc77fffffef207
def raw20PatternAssignment949 : Fin 12 → Option (Fin 48) := packedAssignment 0x67f6dc77fffffef207
def raw20PatternAssignment950 : Fin 12 → Option (Fin 48) := packedAssignment 0x67f6dc77fffffef207
def raw20PatternAssignment1060 : Fin 12 → Option (Fin 48) := packedAssignment 0x67ffdb73fffffef207
def raw20PatternAssignment1061 : Fin 12 → Option (Fin 48) := packedAssignment 0x67ffdb73fffffef207
def raw20PatternAssignment1162 : Fin 12 → Option (Fin 48) := packedAssignment 0x67ffda6ffffffef207
def raw20PatternAssignment1163 : Fin 12 → Option (Fin 48) := packedAssignment 0x67ffda6ffffffef207
def raw20PatternAssignment1244 : Fin 12 → Option (Fin 48) := packedAssignment 0x67ffdc6ffffffef207
def raw20PatternAssignment1245 : Fin 12 → Option (Fin 48) := packedAssignment 0x67ffdc6ffffffef207
def raw20PatternAssignment1375 : Fin 12 → Option (Fin 48) := packedAssignment 0x67f6dcfffffffef207
def raw20PatternAssignment1376 : Fin 12 → Option (Fin 48) := packedAssignment 0x67f6dcfffffffef207
def raw20PatternAssignment1537 : Fin 12 → Option (Fin 48) := packedAssignment 0x67f6dafffffffef207
def raw20PatternAssignment1538 : Fin 12 → Option (Fin 48) := packedAssignment 0x67f6dafffffffef207
def raw20PatternAssignment2966 : Fin 12 → Option (Fin 48) := packedAssignment 0x1bfffffffffffef207
def raw20PatternAssignment2967 : Fin 12 → Option (Fin 48) := packedAssignment 0x1bfffffffffffef207
def raw20PatternAssignment2968 : Fin 12 → Option (Fin 48) := packedAssignment 0x1bfffffffffffef207
def raw20PatternAssignment2969 : Fin 12 → Option (Fin 48) := packedAssignment 0x1bfffffffffffef207
def raw20PatternAssignment2970 : Fin 12 → Option (Fin 48) := packedAssignment 0x1bfffffffffffef207
def raw20PatternAssignment3431 : Fin 12 → Option (Fin 48) := packedAssignment 0x1bffdc77fffffef207
def raw20PatternAssignment3432 : Fin 12 → Option (Fin 48) := packedAssignment 0x1bffdc77fffffef207
def raw20PatternAssignment3536 : Fin 12 → Option (Fin 48) := packedAssignment 0x1bf6dc77fffffef207
def raw20PatternAssignment3537 : Fin 12 → Option (Fin 48) := packedAssignment 0x1bf6dc77fffffef207
def raw20PatternAssignment3641 : Fin 12 → Option (Fin 48) := packedAssignment 0x1bffdb73fffffef207
def raw20PatternAssignment3642 : Fin 12 → Option (Fin 48) := packedAssignment 0x1bffdb73fffffef207
def raw20PatternAssignment3935 : Fin 12 → Option (Fin 48) := packedAssignment 0x1bf6dcfffffffef207
def raw20PatternAssignment3936 : Fin 12 → Option (Fin 48) := packedAssignment 0x1bf6dcfffffffef207
def raw20PatternAssignment4073 : Fin 12 → Option (Fin 48) := packedAssignment 0x1bf6dafffffffef207
def raw20PatternAssignment4074 : Fin 12 → Option (Fin 48) := packedAssignment 0x1bf6dafffffffef207
def raw20PatternJobs0 : List (ℕ×List ℕ) := [(519,[])]
def raw20PatternJobs1 : List (ℕ×List ℕ) := [(176,[63,23,7,7,163,163,259]),(254,[63,23,7,7,163,163,110]),(191,[63,51,51,188,188,334,63,63,285,51]),(257,[78,58,76,74,75,56])]
def raw20PatternJobs2 : List (ℕ×List ℕ) := [(319,[305,114]),(320,[303,114]),(322,[78,78,58,58,76,76,74,74,75,75,56,56]),(323,[314,114])]
def raw20PatternJobs3 : List (ℕ×List ℕ) := [(325,[103,102]),(326,[103,102]),(328,[103,102,52,52,52,52,256,256]),(329,[64,64,40,40])]
def raw20PatternJobs4 : List (ℕ×List ℕ) := [(331,[99,98,23,23,7,7,7,7,0,0,0,0,110,110]),(332,[99,98,7,7,0,0,0,0,44,43]),(334,[99,98,253,253,252,252,261,261]),(335,[77,77,42,42,158,158,189,332])]
def raw20PatternJobs5 : List (ℕ×List ℕ) := [(385,[77,77,77]),(386,[57,57,57]),(388,[135,135,168,33]),(391,[139,138])]
def raw20PatternJobs6 : List (ℕ×List ℕ) := [(392,[139,138]),(394,[64,64,40,40]),(397,[131,130]),(398,[115,115])]
def raw20PatternJobs7 : List (ℕ×List ℕ) := [(400,[77,77,42,42,158,158,189,189]),(401,[131,130,131,130]),(403,[118,117]),(404,[118,117])]
def raw20PatternJobs8 : List (ℕ×List ℕ) := [(406,[118,117]),(407,[140,140]),(409,[60,59,7,7,0,0,0,0,44,44]),(410,[60,59,0,0,60,59])]
def raw20PatternJobs9 : List (ℕ×List ℕ) := [(412,[60,59]),(413,[57,57]),(451,[211,211,307,199]),(452,[268,199])]
def raw20PatternJobs10 : List (ℕ×List ℕ) := [(457,[27,26,8,16]),(458,[27,26,8,16]),(463,[57,57,51]),(464,[35,35,51])]
def raw20PatternJobs11 : List (ℕ×List ℕ) := [(466,[208,207,208,207]),(469,[228,227]),(470,[228,227]),(472,[140,140])]
def raw20PatternJobs12 : List (ℕ×List ℕ) := [(475,[113,112]),(476,[113,112]),(478,[57,57]),(479,[113,112])]
def raw20PatternJobs13 : List (ℕ×List ℕ) := [(481,[328,327]),(484,[230,230]),(485,[104,104]),(487,[129,128,127,0,0,129,128,127])]
def raw20PatternJobs14 : List (ℕ×List ℕ) := [(490,[115,115,115]),(491,[35,35,35]),(529,[302,301,85,83]),(530,[36,36,36,36])]
def raw20PatternJobs15 : List (ℕ×List ℕ) := [(535,[104,104,255,52,52,52]),(536,[28,28,255,52,52,52]),(541,[35,35,159]),(542,[13,13,159])]
def raw20PatternJobs16 : List (ℕ×List ℕ) := [(544,[281,274]),(547,[215,229]),(550,[104,104]),(553,[209,209,201,200,4,3])]
def raw20PatternJobs17 : List (ℕ×List ℕ) := [(556,[35,35,35,35,35,35]),(557,[36,36,36,36,4,3]),(562,[215,229,179,1,1,14,20]),(563,[28,28,179,1,1,28,28])]
def raw20PatternJobs18 : List (ℕ×List ℕ) := [(568,[175,174,172,173,67,2,2,4,3,6,5,82,81,19,25,9,2]),(569,[13,13,13,13,67,13,13,13,13,13,13,13,13,13,13,9,13]),(607,[195,194,193,260,111,111,111,42,42,42,42]),(608,[195,194,193,260,111,111,111,42,42,42,42])]
def raw20PatternJobs19 : List (ℕ×List ℕ) := [(613,[28,28,318,335,187,187,187]),(619,[13,13,13,13,13,258,13,13]),(622,[36,36,36,36,36,4,3]),(628,[319,28,323,176,1,1,176,176,28,28,28,28,28,28])]
def raw20PatternJobs20 : List (ℕ×List ℕ) := [(634,[13,13,13,13,13,221,88,13,13,13,13,13,13,88,88,13,13,13,13,13,13,13,13,44,44,43,43,43,43]),(635,[134,134,293,294,292,162,162,4,3,4,3,178,88,6,5,6,5,86,84,18,17,44,44,43,43,331]),(685,[134,134,266,336,190,39,289,4,3,190,190,160,160,160,160]),(700,[265,264,287,290,291,39,162,162,4,3,4,3,121,121,178,324,178,177,6,5,6,5,202,202,121,121,177,177,18,17,90,90,90,90,90,90,257,257,254,254,333])]
def raw20PatternJobs21 : List (ℕ×List ℕ) := [(0,[])]
def raw20PatternJobs22 : List (ℕ×List ℕ) := [(519,[])]
def raw20PatternJobs23 : List (ℕ×List ℕ) := [(409,[82,81,19,25,9,2,32,32,206,206,23,23,7,7,0,0,15,15,82,81,7,7,0,0,0,0])]
def raw20PatternJobs24 : List (ℕ×List ℕ) := [(413,[82,81,19,25,9,2,7,7,0,0,15,15,22,22,7,7,15,15,277,270,0,0,0,0,0,0]),(475,[100,100,95,46,96,116,106,1,1,2,2,2,4,3,4,3,10,10,14,21,6,5,6,5,8,10,46,33,7,7,0,0,15,15,19,19,7,7,0,0,0,0]),(476,[312,309,95,46,96,116,106,1,1,2,2,2,4,3,4,3,10,10,14,21,6,5,6,5,8,10,46,33,0,0]),(478,[191,191,95,46,96,116,106,1,1,2,2,2,4,3,4,3,10,10,14,21,6,5,6,5,8,10,46,33,7,7,0,0,15,15,22,22,7,7,15,15,280,273,0,0,0,0,0,0])]
def raw20PatternJobs25 : List (ℕ×List ℕ) := [(481,[223,223,66,156,1,1,1,66,9,9,9,14,20,14,20,9,9,8,16,15,15,212,212]),(484,[322,321,66,156,1,1,1,66,9,9,9,14,20,14,20,9,9,8,16,21,21,218,218,15,15,10,10,10,10,15,15,220,220,219,219]),(490,[100,100,100,100,67,2,2,4,3,6,5,7,7,0,0,15,15,19,19,7,7,0,0,0,0]),(491,[37,37,37,37,67,2,2,4,3,6,5,0,0,0,0])]
def raw20PatternJobs26 : List (ℕ×List ℕ) := [(562,[145,145,143,234,1,1,1,143,48,48,48,14,20,14,20,48,48,8,16,8,16,248,248,30,29,136,136])]
def raw20PatternJobs27 : List (ℕ×List ℕ) := [(0,[313,311,267]),(176,[39]),(254,[39]),(191,[39])]
def raw20PatternJobs28 : List (ℕ×List ℕ) := [(257,[39]),(182,[1]),(260,[1]),(197,[1])]
def raw20PatternJobs29 : List (ℕ×List ℕ) := [(263,[1]),(188,[2]),(203,[2]),(269,[2])]
def raw20PatternJobs30 : List (ℕ×List ℕ) := [(319,[4,3]),(320,[4,3]),(322,[4,3]),(323,[125,125])]
def raw20PatternJobs31 : List (ℕ×List ℕ) := [(325,[14,20]),(326,[152,152]),(328,[14,20]),(329,[14,20])]
def raw20PatternJobs32 : List (ℕ×List ℕ) := [(331,[6,5]),(332,[78,78]),(334,[6,5]),(335,[6,5])]
def raw20PatternJobs33 : List (ℕ×List ℕ) := [(337,[8,16]),(340,[8,16]),(341,[8,16]),(346,[306,33])]
def raw20PatternJobs34 : List (ℕ×List ℕ) := [(347,[304,33]),(385,[86,84]),(386,[86,84]),(388,[125,125])]
def raw20PatternJobs35 : List (ℕ×List ℕ) := [(391,[251,251]),(392,[151,151]),(394,[120,119]),(397,[18,17])]
def raw20PatternJobs36 : List (ℕ×List ℕ) := [(398,[58,58]),(400,[18,17]),(401,[92,92]),(403,[152,152])]
def raw20PatternJobs37 : List (ℕ×List ℕ) := [(404,[64,64]),(406,[30,29]),(407,[30,29]),(409,[78,78])]
def raw20PatternJobs38 : List (ℕ×List ℕ) := [(412,[85,83]),(413,[85,83]),(418,[27,26]),(419,[27,26])]
def raw20PatternJobs39 : List (ℕ×List ℕ) := [(451,[92,92]),(452,[23,23]),(457,[250,250]),(458,[68,68])]
def raw20PatternJobs40 : List (ℕ×List ℕ) := [(463,[94,93]),(464,[32,32]),(466,[92,92]),(469,[151,151])]
def raw20PatternJobs41 : List (ℕ×List ℕ) := [(470,[40,40]),(472,[330,329]),(475,[58,58]),(476,[80,79])]
def raw20PatternJobs42 : List (ℕ×List ℕ) := [(478,[80,79]),(479,[23,23]),(481,[64,64]),(484,[226,225])]
def raw20PatternJobs43 : List (ℕ×List ℕ) := [(485,[226,225]),(490,[58,58]),(491,[32,32]),(529,[23,23])]
def raw20PatternJobs44 : List (ℕ×List ℕ) := [(530,[7,7]),(535,[68,68]),(536,[15,15]),(541,[32,32])]
def raw20PatternJobs45 : List (ℕ×List ℕ) := [(542,[132,132]),(544,[23,23]),(547,[40,40]),(550,[68,68])]
def raw20PatternJobs46 : List (ℕ×List ℕ) := [(553,[282,275]),(556,[32,32]),(557,[7,7]),(562,[40,40])]
def raw20PatternJobs47 : List (ℕ×List ℕ) := [(563,[15,15]),(607,[7,7,7]),(608,[0,0,0]),(613,[15,15,15])]
def raw20PatternJobs48 : List (ℕ×List ℕ) := [(619,[132,132,286]),(622,[7,7,7]),(628,[15,15,320]),(634,[283,276,269])]
def raw20PatternJobs49 : List (ℕ×List ℕ) := [(635,[0,0,0]),(685,[0,0,0]),(700,[0,0,0])]
def raw20PatternJobs50 : List (ℕ×List ℕ) := [(0,[82,81]),(21,[19]),(60,[25]),(66,[9])]
def raw20PatternJobs51 : List (ℕ×List ℕ) := [(72,[2]),(452,[23,23]),(530,[7,7]),(458,[68,68])]
def raw20PatternJobs52 : List (ℕ×List ℕ) := [(536,[15,15]),(464,[32,32]),(542,[45,45]),(479,[23,23])]
def raw20PatternJobs53 : List (ℕ×List ℕ) := [(470,[40,40]),(485,[10,10]),(476,[278,271]),(491,[32,32])]
def raw20PatternJobs54 : List (ℕ×List ℕ) := [(557,[7,7]),(607,[7,7]),(608,[0,0]),(613,[15,15])]
def raw20PatternJobs55 : List (ℕ×List ℕ) := [(619,[97,97]),(622,[7,7]),(628,[87,87]),(634,[279,272])]
def raw20PatternJobs56 : List (ℕ×List ℕ) := [(635,[0,0]),(685,[0,0]),(700,[0,0])]
def raw20PatternJobs57 : List (ℕ×List ℕ) := [(0,[37,37]),(176,[197]),(254,[37]),(191,[198])]
def raw20PatternJobs58 : List (ℕ×List ℕ) := [(257,[37]),(182,[1]),(260,[105]),(197,[1])]
def raw20PatternJobs59 : List (ℕ×List ℕ) := [(263,[1]),(188,[2]),(203,[2]),(269,[2])]
def raw20PatternJobs60 : List (ℕ×List ℕ) := [(319,[4,3]),(320,[4,3]),(322,[4,3]),(323,[124,124])]
def raw20PatternJobs61 : List (ℕ×List ℕ) := [(325,[154,154]),(326,[65,65]),(328,[14,20]),(329,[14,20])]
def raw20PatternJobs62 : List (ℕ×List ℕ) := [(331,[6,5]),(332,[76,76]),(334,[6,5]),(335,[6,5])]
def raw20PatternJobs63 : List (ℕ×List ℕ) := [(337,[105,105]),(340,[8,16]),(341,[8,16]),(346,[37,33])]
def raw20PatternJobs64 : List (ℕ×List ℕ) := [(347,[22,22]),(385,[61,61]),(388,[124,124]),(391,[153,153])]
def raw20PatternJobs65 : List (ℕ×List ℕ) := [(394,[120,119]),(397,[18,17]),(400,[18,17]),(403,[65,65])]
def raw20PatternJobs66 : List (ℕ×List ℕ) := [(406,[30,29]),(409,[76,76]),(412,[22,22]),(418,[27,26])]
def raw20PatternJobs67 : List (ℕ×List ℕ) := [(531,[0,0]),(570,[0,0])]
def raw20PatternJobs68 : List (ℕ×List ℕ) := [(0,[89,89]),(176,[197]),(254,[39]),(191,[198])]
def raw20PatternJobs69 : List (ℕ×List ℕ) := [(257,[39]),(182,[1]),(260,[105]),(197,[1])]
def raw20PatternJobs70 : List (ℕ×List ℕ) := [(263,[1]),(188,[2]),(203,[2]),(269,[2])]
def raw20PatternJobs71 : List (ℕ×List ℕ) := [(319,[4,3]),(320,[4,3]),(322,[4,3]),(323,[122,122])]
def raw20PatternJobs72 : List (ℕ×List ℕ) := [(325,[154,154]),(326,[65,65]),(328,[14,20]),(329,[14,20])]
def raw20PatternJobs73 : List (ℕ×List ℕ) := [(331,[6,5]),(332,[74,74]),(334,[6,5]),(335,[6,5])]
def raw20PatternJobs74 : List (ℕ×List ℕ) := [(337,[105,105]),(340,[8,16]),(341,[8,16]),(346,[171,33])]
def raw20PatternJobs75 : List (ℕ×List ℕ) := [(347,[22,22]),(385,[61,61]),(388,[122,122]),(391,[153,153])]
def raw20PatternJobs76 : List (ℕ×List ℕ) := [(394,[120,119]),(397,[18,17]),(400,[18,17]),(403,[65,65])]
def raw20PatternJobs77 : List (ℕ×List ℕ) := [(406,[30,29]),(409,[74,74]),(412,[22,22]),(418,[27,26])]
def raw20PatternJobs78 : List (ℕ×List ℕ) := [(0,[145,145]),(176,[155]),(254,[47]),(191,[247])]
def raw20PatternJobs79 : List (ℕ×List ℕ) := [(257,[109]),(182,[1]),(260,[1]),(197,[1])]
def raw20PatternJobs80 : List (ℕ×List ℕ) := [(263,[1]),(188,[216]),(203,[155]),(269,[50])]
def raw20PatternJobs81 : List (ℕ×List ℕ) := [(319,[50,50]),(320,[10,10]),(322,[109,109]),(325,[14,20])]
def raw20PatternJobs82 : List (ℕ×List ℕ) := [(326,[14,20]),(328,[14,20]),(329,[14,20]),(331,[47,47])]
def raw20PatternJobs83 : List (ℕ×List ℕ) := [(334,[50,50]),(335,[21,21]),(337,[8,16]),(340,[8,16])]
def raw20PatternJobs84 : List (ℕ×List ℕ) := [(341,[8,16]),(346,[47,47]),(347,[10,10]),(385,[21,21])]
def raw20PatternJobs85 : List (ℕ×List ℕ) := [(391,[249,249]),(394,[120,119]),(397,[10,10]),(400,[21,21])]
def raw20PatternJobs86 : List (ℕ×List ℕ) := [(403,[30,29]),(406,[30,29]),(412,[10,10]),(418,[27,26])]
def raw20PatternJobs87 : List (ℕ×List ℕ) := [(531,[136,136])]
def raw20PatternJobs88 : List (ℕ×List ℕ) := [(0,[308,310]),(176,[204]),(254,[38]),(191,[205])]
def raw20PatternJobs89 : List (ℕ×List ℕ) := [(257,[126]),(182,[142]),(197,[1]),(263,[1])]
def raw20PatternJobs90 : List (ℕ×List ℕ) := [(188,[2]),(203,[2]),(269,[2]),(319,[4,3])]
def raw20PatternJobs91 : List (ℕ×List ℕ) := [(320,[4,3]),(322,[4,3]),(325,[41,41]),(328,[14,157])]
def raw20PatternJobs92 : List (ℕ×List ℕ) := [(331,[6,5]),(334,[6,5]),(335,[6,5]),(340,[8,41])]
def raw20PatternJobs93 : List (ℕ×List ℕ) := [(341,[8,9]),(346,[38,38]),(347,[19,19]),(385,[25,25])]
def raw20PatternJobs94 : List (ℕ×List ℕ) := [(391,[9,9]),(397,[18,17]),(400,[18,17]),(406,[9,9])]
def raw20PatternJobs95 : List (ℕ×List ℕ) := [(412,[19,19]),(531,[0,0])]
def raw20PatternJobs96 : List (ℕ×List ℕ) := [(0,[37,37]),(176,[37]),(254,[38]),(191,[37])]
def raw20PatternJobs97 : List (ℕ×List ℕ) := [(257,[126]),(182,[142]),(197,[1]),(263,[1])]
def raw20PatternJobs98 : List (ℕ×List ℕ) := [(188,[2]),(203,[2]),(269,[2]),(319,[4,3])]
def raw20PatternJobs99 : List (ℕ×List ℕ) := [(320,[4,3]),(322,[4,3]),(325,[41,41]),(328,[14,157])]
def raw20PatternJobs100 : List (ℕ×List ℕ) := [(331,[6,5]),(334,[6,5]),(335,[6,5]),(340,[8,41])]
def raw20PatternJobs101 : List (ℕ×List ℕ) := [(341,[8,9]),(346,[38,38]),(347,[19,19]),(385,[25,25])]
def raw20PatternJobs102 : List (ℕ×List ℕ) := [(391,[9,9]),(397,[18,17]),(400,[18,17]),(406,[9,9])]
def raw20PatternJobs103 : List (ℕ×List ℕ) := [(412,[19,19]),(531,[0,0]),(570,[0,0])]
def raw20PatternJobs104 : List (ℕ×List ℕ) := [(0,[89,89]),(176,[295]),(254,[169]),(191,[296])]
def raw20PatternJobs105 : List (ℕ×List ℕ) := [(257,[284]),(182,[1]),(260,[141]),(197,[1])]
def raw20PatternJobs106 : List (ℕ×List ℕ) := [(263,[1]),(188,[2]),(203,[2]),(269,[2])]
def raw20PatternJobs107 : List (ℕ×List ℕ) := [(319,[4,3]),(320,[4,3]),(322,[4,3]),(323,[123,123])]
def raw20PatternJobs108 : List (ℕ×List ℕ) := [(325,[186,186]),(326,[87,87]),(328,[14,20]),(329,[14,20])]
def raw20PatternJobs109 : List (ℕ×List ℕ) := [(331,[6,5]),(332,[75,75]),(334,[6,5]),(335,[6,5])]
def raw20PatternJobs110 : List (ℕ×List ℕ) := [(337,[141,141]),(340,[8,16]),(341,[8,16]),(346,[169,169])]
def raw20PatternJobs111 : List (ℕ×List ℕ) := [(347,[97,97]),(385,[196,196]),(386,[45,45]),(388,[123,123])]
def raw20PatternJobs112 : List (ℕ×List ℕ) := [(391,[185,185]),(392,[10,10]),(394,[120,119]),(397,[18,17])]
def raw20PatternJobs113 : List (ℕ×List ℕ) := [(398,[56,56]),(400,[18,17]),(401,[91,91]),(403,[87,87])]
def raw20PatternJobs114 : List (ℕ×List ℕ) := [(406,[30,29]),(407,[30,29]),(409,[75,75]),(412,[97,97])]
def raw20PatternJobs115 : List (ℕ×List ℕ) := [(413,[45,45]),(418,[27,26]),(419,[27,26]),(451,[91,91])]
def raw20PatternJobs116 : List (ℕ×List ℕ) := [(457,[21,21]),(463,[94,93]),(466,[91,91]),(469,[10,10])]
def raw20PatternJobs117 : List (ℕ×List ℕ) := [(472,[21,21]),(475,[56,56]),(478,[80,79]),(484,[10,10])]
def raw20PatternJobs118 : List (ℕ×List ℕ) := [(490,[56,56])]
def raw20PatternJobs119 : List (ℕ×List ℕ) := [(0,[89,89]),(176,[299]),(254,[297]),(191,[300])]
def raw20PatternJobs120 : List (ℕ×List ℕ) := [(257,[298]),(182,[217]),(197,[1]),(263,[1])]
def raw20PatternJobs121 : List (ℕ×List ℕ) := [(188,[2]),(203,[2]),(269,[2]),(319,[4,3])]
def raw20PatternJobs122 : List (ℕ×List ℕ) := [(320,[4,3]),(322,[4,3]),(325,[107,107]),(328,[14,235])]
def raw20PatternJobs123 : List (ℕ×List ℕ) := [(331,[6,5]),(334,[6,5]),(335,[6,5]),(340,[8,107])]
def raw20PatternJobs124 : List (ℕ×List ℕ) := [(341,[8,49]),(346,[171,33]),(347,[171,33]),(385,[86,84])]
def raw20PatternJobs125 : List (ℕ×List ℕ) := [(386,[86,84]),(391,[49,49]),(397,[18,17]),(400,[18,17])]
def raw20PatternJobs126 : List (ℕ×List ℕ) := [(406,[49,49]),(412,[85,83]),(413,[85,83]),(463,[94,93])]
def raw20PatternJobs127 : List (ℕ×List ℕ) := [(478,[80,79])]
def raw20PatternJobs128 : List (ℕ×List ℕ) := [(176,[63,259]),(254,[63,110]),(191,[63,51,51,188,24,11,11,51]),(257,[73,55,71,69,70,53])]
def raw20PatternJobs129 : List (ℕ×List ℕ) := [(319,[315,114]),(320,[170,114]),(322,[73,73,55,55,71,71,69,69,70,70,53,53]),(323,[262,262])]
def raw20PatternJobs130 : List (ℕ×List ℕ) := [(325,[103,102]),(326,[103,102]),(328,[103,102]),(331,[99,98,110,110])]
def raw20PatternJobs131 : List (ℕ×List ℕ) := [(332,[99,98,44,43]),(334,[99,98]),(335,[72,72]),(385,[72,72,72])]
def raw20PatternJobs132 : List (ℕ×List ℕ) := [(386,[54,54,54]),(388,[135,135,263,263]),(391,[139,138]),(392,[139,138])]
def raw20PatternJobs133 : List (ℕ×List ℕ) := [(397,[170,170]),(398,[131,130]),(400,[72,72]),(403,[118,117])]
def raw20PatternJobs134 : List (ℕ×List ℕ) := [(404,[118,117]),(406,[214,214]),(409,[60,59,44,44]),(410,[60,59,60,59])]
def raw20PatternJobs135 : List (ℕ×List ℕ) := [(412,[60,59]),(413,[54,54]),(463,[54,54,51]),(464,[34,34,51])]
def raw20PatternJobs136 : List (ℕ×List ℕ) := [(469,[137,137]),(470,[101,101]),(475,[113,112]),(476,[113,112])]
def raw20PatternJobs137 : List (ℕ×List ℕ) := [(478,[54,54]),(481,[246,246]),(484,[137,137]),(487,[129,128,127,11,11,11])]
def raw20PatternJobs138 : List (ℕ×List ℕ) := [(490,[129,128,127]),(491,[34,34,34]),(541,[34,34,159]),(542,[12,12,159])]
def raw20PatternJobs139 : List (ℕ×List ℕ) := [(547,[213,101]),(553,[210,210,201,200,4,3]),(556,[34,34,34,34,34,34]),(562,[213,101,179,1,1,101,101])]
def raw20PatternJobs140 : List (ℕ×List ℕ) := [(568,[175,174,172,173,67,2,2,4,3,6,5,82,81,19,25,9,2]),(569,[12,12,12,12,67,12,12,12,12,12,12,12,12,12,12,9,12]),(619,[12,12,12,12,12,258,12,12]),(634,[12,12,12,12,12,221,88,12,12,12,12,12,12,88,88,12,12,12,12,12,12,12,12,44,44,43,43,43,43])]
def raw20PatternJobs141 : List (ℕ×List ℕ) := [(409,[82,81,19,25,9,2,31,31]),(412,[203,203,19,25,9,2,31,31,31,31]),(413,[62,62,19,25,9,2]),(475,[192,192,95,46,96,116,106,1,1,2,2,2,4,3,4,3,10,10,14,21,6,5,6,5,8,10,46,33])]
def raw20PatternJobs142 : List (ℕ×List ℕ) := [(476,[133,133,95,46,96,116,106,1,1,2,2,2,4,3,4,3,10,10,14,21,6,5,6,5,8,10,46,33]),(478,[62,62,95,62,96,62,106,1,1,2,2,2,4,3,4,3,10,10,14,21,6,5,6,5,8,10,62,62]),(481,[222,222,66,156,1,1,1,66,9,9,9,242,242,14,20,9,9,8,16]),(484,[233,233,66,156,1,1,1,66,9,9,9,243,243,14,20,9,9,8,16])]
def raw20PatternJobs143 : List (ℕ×List ℕ) := [(490,[175,174,172,173,67,2,2,4,3,6,5]),(491,[24,24,24,24,67,2,2,4,3,6,5])]
def raw20PatternJobs144 : List (ℕ×List ℕ) := [(553,[133,133,204,38,205,126,142,1,1,2,2,2,4,3,4,3,4,3,41,41,14,157,6,5,6,5,6,5,8,41,8,9,38,38,19,19,25,25,9,9,18,17,18,17,9,9,19,19]),(556,[24,24,24,38,24,126,142,1,1,2,2,2,4,3,4,3,4,3,41,41,14,157,6,5,6,5,6,5,8,41,8,9,38,38,19,19,25,25,9,9,18,17,18,17,9,9,19,19]),(562,[144,144,143,234,1,1,1,143,48,48,48,237,237,14,20,48,48,8,16,8,16,236,236,30,29])]
def raw20PatternJobs145 : List (ℕ×List ℕ) := [(0,[316,317,288]),(176,[39]),(254,[39]),(191,[39])]
def raw20PatternJobs146 : List (ℕ×List ℕ) := [(257,[39]),(182,[1]),(260,[184]),(197,[1])]
def raw20PatternJobs147 : List (ℕ×List ℕ) := [(263,[1]),(188,[2]),(203,[2]),(269,[2])]
def raw20PatternJobs148 : List (ℕ×List ℕ) := [(319,[4,3]),(320,[4,3]),(322,[4,3]),(323,[167,167])]
def raw20PatternJobs149 : List (ℕ×List ℕ) := [(325,[245,245]),(326,[150,150]),(328,[14,20]),(331,[6,5])]
def raw20PatternJobs150 : List (ℕ×List ℕ) := [(332,[73,73]),(334,[6,5]),(335,[6,5]),(337,[184,184])]
def raw20PatternJobs151 : List (ℕ×List ℕ) := [(340,[8,16]),(341,[8,16]),(346,[168,33]),(347,[168,33])]
def raw20PatternJobs152 : List (ℕ×List ℕ) := [(385,[86,84]),(386,[86,84]),(388,[167,167]),(389,[161,161])]
def raw20PatternJobs153 : List (ℕ×List ℕ) := [(391,[244,244]),(392,[108,108]),(397,[18,17]),(398,[55,55])]
def raw20PatternJobs154 : List (ℕ×List ℕ) := [(400,[18,17]),(403,[150,150]),(406,[30,29]),(409,[73,73])]
def raw20PatternJobs155 : List (ℕ×List ℕ) := [(412,[85,83]),(413,[85,83]),(418,[27,26]),(419,[27,26])]
def raw20PatternJobs156 : List (ℕ×List ℕ) := [(454,[161,161]),(463,[94,93]),(464,[31,31]),(469,[108,108])]
def raw20PatternJobs157 : List (ℕ×List ℕ) := [(475,[55,55]),(478,[80,79]),(484,[108,108]),(490,[55,55])]
def raw20PatternJobs158 : List (ℕ×List ℕ) := [(491,[31,31]),(541,[31,31]),(556,[31,31])]
def raw20PatternJobs159 : List (ℕ×List ℕ) := [(0,[24,24]),(176,[24]),(254,[24]),(191,[24])]
def raw20PatternJobs160 : List (ℕ×List ℕ) := [(257,[24]),(182,[1]),(260,[183]),(197,[1])]
def raw20PatternJobs161 : List (ℕ×List ℕ) := [(263,[1]),(188,[2]),(203,[2]),(269,[2])]
def raw20PatternJobs162 : List (ℕ×List ℕ) := [(319,[4,3]),(320,[4,3]),(322,[4,3]),(323,[165,165])]
def raw20PatternJobs163 : List (ℕ×List ℕ) := [(325,[241,241]),(326,[149,149]),(328,[14,20]),(331,[6,5])]
def raw20PatternJobs164 : List (ℕ×List ℕ) := [(332,[71,71]),(334,[6,5]),(335,[6,5]),(337,[183,183])]
def raw20PatternJobs165 : List (ℕ×List ℕ) := [(340,[8,16]),(341,[8,16]),(346,[24,24]),(347,[22,22])]
def raw20PatternJobs166 : List (ℕ×List ℕ) := [(385,[61,61]),(388,[165,165]),(391,[240,240]),(397,[18,17])]
def raw20PatternJobs167 : List (ℕ×List ℕ) := [(400,[18,17]),(403,[149,149]),(406,[30,29]),(409,[71,71])]
def raw20PatternJobs168 : List (ℕ×List ℕ) := [(412,[22,22]),(418,[27,26])]
def raw20PatternJobs169 : List (ℕ×List ℕ) := [(0,[11,11]),(176,[11]),(254,[11]),(191,[11])]
def raw20PatternJobs170 : List (ℕ×List ℕ) := [(257,[11]),(182,[1]),(260,[180]),(197,[1])]
def raw20PatternJobs171 : List (ℕ×List ℕ) := [(263,[1]),(188,[2]),(203,[2]),(269,[2])]
def raw20PatternJobs172 : List (ℕ×List ℕ) := [(319,[4,3]),(320,[4,3]),(322,[4,3]),(323,[164,164])]
def raw20PatternJobs173 : List (ℕ×List ℕ) := [(325,[232,232]),(326,[146,146]),(328,[14,20]),(331,[6,5])]
def raw20PatternJobs174 : List (ℕ×List ℕ) := [(332,[69,69]),(334,[6,5]),(335,[6,5]),(337,[180,180])]
def raw20PatternJobs175 : List (ℕ×List ℕ) := [(340,[8,16]),(341,[8,16]),(346,[11,11]),(347,[22,22])]
def raw20PatternJobs176 : List (ℕ×List ℕ) := [(385,[61,61]),(388,[164,164]),(391,[231,231]),(397,[18,17])]
def raw20PatternJobs177 : List (ℕ×List ℕ) := [(400,[18,17]),(403,[146,146]),(406,[30,29]),(409,[69,69])]
def raw20PatternJobs178 : List (ℕ×List ℕ) := [(412,[22,22]),(418,[27,26])]
def raw20PatternJobs179 : List (ℕ×List ℕ) := [(0,[144,144]),(176,[155]),(254,[47]),(191,[247])]
def raw20PatternJobs180 : List (ℕ×List ℕ) := [(257,[109]),(182,[1]),(260,[182]),(197,[1])]
def raw20PatternJobs181 : List (ℕ×List ℕ) := [(263,[1]),(188,[216]),(203,[155]),(269,[50])]
def raw20PatternJobs182 : List (ℕ×List ℕ) := [(319,[50,50]),(320,[10,10]),(322,[109,109]),(325,[239,239])]
def raw20PatternJobs183 : List (ℕ×List ℕ) := [(326,[148,148]),(328,[14,20]),(331,[47,47]),(334,[50,50])]
def raw20PatternJobs184 : List (ℕ×List ℕ) := [(335,[21,21]),(337,[182,182]),(340,[8,16]),(341,[8,16])]
def raw20PatternJobs185 : List (ℕ×List ℕ) := [(346,[47,47]),(347,[10,10]),(385,[21,21]),(391,[238,238])]
def raw20PatternJobs186 : List (ℕ×List ℕ) := [(397,[10,10]),(400,[21,21]),(403,[148,148]),(406,[30,29])]
def raw20PatternJobs187 : List (ℕ×List ℕ) := [(412,[10,10]),(418,[27,26])]
def raw20PatternJobs188 : List (ℕ×List ℕ) := [(0,[11,11]),(176,[11]),(254,[11]),(191,[11])]
def raw20PatternJobs189 : List (ℕ×List ℕ) := [(257,[11]),(182,[1]),(260,[224]),(197,[1])]
def raw20PatternJobs190 : List (ℕ×List ℕ) := [(263,[1]),(188,[2]),(203,[2]),(269,[2])]
def raw20PatternJobs191 : List (ℕ×List ℕ) := [(319,[4,3]),(320,[4,3]),(322,[4,3]),(323,[166,166])]
def raw20PatternJobs192 : List (ℕ×List ℕ) := [(325,[186,326]),(326,[181,181]),(328,[14,20]),(331,[6,5])]
def raw20PatternJobs193 : List (ℕ×List ℕ) := [(332,[70,70]),(334,[6,5]),(335,[6,5]),(337,[141,224])]
def raw20PatternJobs194 : List (ℕ×List ℕ) := [(340,[8,16]),(341,[8,16]),(346,[11,11]),(347,[11,11])]
def raw20PatternJobs195 : List (ℕ×List ℕ) := [(385,[11,11]),(386,[45,45]),(388,[166,166]),(391,[185,325])]
def raw20PatternJobs196 : List (ℕ×List ℕ) := [(392,[147,147]),(397,[18,17]),(398,[53,53]),(400,[18,17])]
def raw20PatternJobs197 : List (ℕ×List ℕ) := [(403,[87,181]),(406,[30,29]),(409,[70,70]),(412,[11,11])]
def raw20PatternJobs198 : List (ℕ×List ℕ) := [(413,[45,45]),(418,[27,26]),(419,[27,26]),(463,[94,93])]
def raw20PatternJobs199 : List (ℕ×List ℕ) := [(469,[10,147]),(475,[53,53]),(478,[80,79]),(484,[10,147])]
def raw20PatternJobs200 : List (ℕ×List ℕ) := [(490,[53,53])]
def raw20PatternJobs201 : List (ℕ×List ℕ) := [(0,[11,11]),(176,[11]),(254,[11]),(191,[11])]
def raw20PatternJobs202 : List (ℕ×List ℕ) := [(257,[11]),(182,[217]),(197,[1]),(263,[1])]
def raw20PatternJobs203 : List (ℕ×List ℕ) := [(188,[2]),(203,[2]),(269,[2]),(319,[4,3])]
def raw20PatternJobs204 : List (ℕ×List ℕ) := [(320,[4,3]),(322,[4,3]),(325,[107,107]),(328,[14,235])]
def raw20PatternJobs205 : List (ℕ×List ℕ) := [(331,[6,5]),(334,[6,5]),(335,[6,5]),(340,[8,107])]
def raw20PatternJobs206 : List (ℕ×List ℕ) := [(341,[8,49]),(346,[11,11]),(347,[11,11]),(385,[11,11])]
def raw20PatternJobs207 : List (ℕ×List ℕ) := [(386,[11,11]),(391,[49,49]),(397,[18,17]),(400,[18,17])]
def raw20PatternJobs208 : List (ℕ×List ℕ) := [(406,[49,49]),(412,[11,11]),(413,[11,11]),(463,[94,93])]
def raw20PatternJobs209 : List (ℕ×List ℕ) := [(478,[80,79])]
def raw20ChunkNode4074 : AssignmentTree 48 := .node raw20PatternAssignment4074 ((((raw20PatternJobs201.map (patternJobTree raw20PatternAssignment4074 raw20ChunkFace5))++(raw20PatternJobs202.map (patternJobTree raw20PatternAssignment4074 raw20ChunkFace5)))++((raw20PatternJobs203.map (patternJobTree raw20PatternAssignment4074 raw20ChunkFace5))++(raw20PatternJobs204.map (patternJobTree raw20PatternAssignment4074 raw20ChunkFace5))))++(((raw20PatternJobs205.map (patternJobTree raw20PatternAssignment4074 raw20ChunkFace5))++(raw20PatternJobs206.map (patternJobTree raw20PatternAssignment4074 raw20ChunkFace5)))++((raw20PatternJobs207.map (patternJobTree raw20PatternAssignment4074 raw20ChunkFace5))++((raw20PatternJobs208.map (patternJobTree raw20PatternAssignment4074 raw20ChunkFace5))++(raw20PatternJobs209.map (patternJobTree raw20PatternAssignment4074 raw20ChunkFace5))))))
def raw20ChunkNode4073 : AssignmentTree 48 := .node raw20PatternAssignment4073 [raw20ChunkNode4074]
def raw20ChunkNode3936 : AssignmentTree 48 := .node raw20PatternAssignment3936 ((((raw20PatternJobs188.map (patternJobTree raw20PatternAssignment3936 raw20ChunkFace5))++((raw20PatternJobs189.map (patternJobTree raw20PatternAssignment3936 raw20ChunkFace5))++(raw20PatternJobs190.map (patternJobTree raw20PatternAssignment3936 raw20ChunkFace5))))++((raw20PatternJobs191.map (patternJobTree raw20PatternAssignment3936 raw20ChunkFace5))++((raw20PatternJobs192.map (patternJobTree raw20PatternAssignment3936 raw20ChunkFace5))++(raw20PatternJobs193.map (patternJobTree raw20PatternAssignment3936 raw20ChunkFace5)))))++(((raw20PatternJobs194.map (patternJobTree raw20PatternAssignment3936 raw20ChunkFace5))++((raw20PatternJobs195.map (patternJobTree raw20PatternAssignment3936 raw20ChunkFace5))++(raw20PatternJobs196.map (patternJobTree raw20PatternAssignment3936 raw20ChunkFace5))))++(((raw20PatternJobs197.map (patternJobTree raw20PatternAssignment3936 raw20ChunkFace5))++(raw20PatternJobs198.map (patternJobTree raw20PatternAssignment3936 raw20ChunkFace5)))++((raw20PatternJobs199.map (patternJobTree raw20PatternAssignment3936 raw20ChunkFace5))++(raw20PatternJobs200.map (patternJobTree raw20PatternAssignment3936 raw20ChunkFace5))))))
def raw20ChunkNode3935 : AssignmentTree 48 := .node raw20PatternAssignment3935 [raw20ChunkNode3936]
def raw20ChunkNode3642 : AssignmentTree 48 := .node raw20PatternAssignment3642 ((((raw20PatternJobs179.map (patternJobTree raw20PatternAssignment3642 raw20ChunkFace5))++(raw20PatternJobs180.map (patternJobTree raw20PatternAssignment3642 raw20ChunkFace5)))++((raw20PatternJobs181.map (patternJobTree raw20PatternAssignment3642 raw20ChunkFace5))++(raw20PatternJobs182.map (patternJobTree raw20PatternAssignment3642 raw20ChunkFace5))))++(((raw20PatternJobs183.map (patternJobTree raw20PatternAssignment3642 raw20ChunkFace5))++(raw20PatternJobs184.map (patternJobTree raw20PatternAssignment3642 raw20ChunkFace5)))++((raw20PatternJobs185.map (patternJobTree raw20PatternAssignment3642 raw20ChunkFace5))++((raw20PatternJobs186.map (patternJobTree raw20PatternAssignment3642 raw20ChunkFace5))++(raw20PatternJobs187.map (patternJobTree raw20PatternAssignment3642 raw20ChunkFace5))))))
def raw20ChunkNode3641 : AssignmentTree 48 := .node raw20PatternAssignment3641 [raw20ChunkNode3642]
def raw20ChunkNode3537 : AssignmentTree 48 := .node raw20PatternAssignment3537 ((((raw20PatternJobs169.map (patternJobTree raw20PatternAssignment3537 raw20ChunkFace5))++(raw20PatternJobs170.map (patternJobTree raw20PatternAssignment3537 raw20ChunkFace5)))++((raw20PatternJobs171.map (patternJobTree raw20PatternAssignment3537 raw20ChunkFace5))++((raw20PatternJobs172.map (patternJobTree raw20PatternAssignment3537 raw20ChunkFace5))++(raw20PatternJobs173.map (patternJobTree raw20PatternAssignment3537 raw20ChunkFace5)))))++(((raw20PatternJobs174.map (patternJobTree raw20PatternAssignment3537 raw20ChunkFace5))++(raw20PatternJobs175.map (patternJobTree raw20PatternAssignment3537 raw20ChunkFace5)))++((raw20PatternJobs176.map (patternJobTree raw20PatternAssignment3537 raw20ChunkFace5))++((raw20PatternJobs177.map (patternJobTree raw20PatternAssignment3537 raw20ChunkFace5))++(raw20PatternJobs178.map (patternJobTree raw20PatternAssignment3537 raw20ChunkFace5))))))
def raw20ChunkNode3536 : AssignmentTree 48 := .node raw20PatternAssignment3536 [raw20ChunkNode3537]
def raw20ChunkNode3432 : AssignmentTree 48 := .node raw20PatternAssignment3432 ((((raw20PatternJobs159.map (patternJobTree raw20PatternAssignment3432 raw20ChunkFace5))++(raw20PatternJobs160.map (patternJobTree raw20PatternAssignment3432 raw20ChunkFace5)))++((raw20PatternJobs161.map (patternJobTree raw20PatternAssignment3432 raw20ChunkFace5))++((raw20PatternJobs162.map (patternJobTree raw20PatternAssignment3432 raw20ChunkFace5))++(raw20PatternJobs163.map (patternJobTree raw20PatternAssignment3432 raw20ChunkFace5)))))++(((raw20PatternJobs164.map (patternJobTree raw20PatternAssignment3432 raw20ChunkFace5))++(raw20PatternJobs165.map (patternJobTree raw20PatternAssignment3432 raw20ChunkFace5)))++((raw20PatternJobs166.map (patternJobTree raw20PatternAssignment3432 raw20ChunkFace5))++((raw20PatternJobs167.map (patternJobTree raw20PatternAssignment3432 raw20ChunkFace5))++(raw20PatternJobs168.map (patternJobTree raw20PatternAssignment3432 raw20ChunkFace5))))))
def raw20ChunkNode3431 : AssignmentTree 48 := .node raw20PatternAssignment3431 [raw20ChunkNode3432]
def raw20ChunkNode2970 : AssignmentTree 48 := .node raw20PatternAssignment2970 ((((raw20PatternJobs145.map (patternJobTree raw20PatternAssignment2970 raw20ChunkFace5))++((raw20PatternJobs146.map (patternJobTree raw20PatternAssignment2970 raw20ChunkFace5))++(raw20PatternJobs147.map (patternJobTree raw20PatternAssignment2970 raw20ChunkFace5))))++(((raw20PatternJobs148.map (patternJobTree raw20PatternAssignment2970 raw20ChunkFace5))++(raw20PatternJobs149.map (patternJobTree raw20PatternAssignment2970 raw20ChunkFace5)))++((raw20PatternJobs150.map (patternJobTree raw20PatternAssignment2970 raw20ChunkFace5))++(raw20PatternJobs151.map (patternJobTree raw20PatternAssignment2970 raw20ChunkFace5)))))++(((raw20PatternJobs152.map (patternJobTree raw20PatternAssignment2970 raw20ChunkFace5))++((raw20PatternJobs153.map (patternJobTree raw20PatternAssignment2970 raw20ChunkFace5))++(raw20PatternJobs154.map (patternJobTree raw20PatternAssignment2970 raw20ChunkFace5))))++(((raw20PatternJobs155.map (patternJobTree raw20PatternAssignment2970 raw20ChunkFace5))++(raw20PatternJobs156.map (patternJobTree raw20PatternAssignment2970 raw20ChunkFace5)))++((raw20PatternJobs157.map (patternJobTree raw20PatternAssignment2970 raw20ChunkFace5))++(raw20PatternJobs158.map (patternJobTree raw20PatternAssignment2970 raw20ChunkFace5))))))
def raw20ChunkNode2969 : AssignmentTree 48 := .node raw20PatternAssignment2969 [raw20ChunkNode2970]
def raw20ChunkNode2968 : AssignmentTree 48 := .node raw20PatternAssignment2968 ((([raw20ChunkNode2969]++(raw20PatternJobs141.map (patternJobTree raw20PatternAssignment2968 raw20ChunkFace3)))++((raw20PatternJobs142.map (patternJobTree raw20PatternAssignment2968 raw20ChunkFace3))++((raw20PatternJobs143.map (patternJobTree raw20PatternAssignment2968 raw20ChunkFace3))++[raw20ChunkNode3431])))++(([raw20ChunkNode3536]++[raw20ChunkNode3641])++((raw20PatternJobs144.map (patternJobTree raw20PatternAssignment2968 raw20ChunkFace3))++([raw20ChunkNode3935]++[raw20ChunkNode4073]))))
def raw20ChunkNode2967 : AssignmentTree 48 := .node raw20PatternAssignment2967 [raw20ChunkNode2968]
def raw20ChunkNode2966 : AssignmentTree 48 := .node raw20PatternAssignment2966 ((([raw20ChunkNode2967]++((raw20PatternJobs128.map (patternJobTree raw20PatternAssignment2966 raw20ChunkFace1))++(raw20PatternJobs129.map (patternJobTree raw20PatternAssignment2966 raw20ChunkFace1))))++(((raw20PatternJobs130.map (patternJobTree raw20PatternAssignment2966 raw20ChunkFace1))++(raw20PatternJobs131.map (patternJobTree raw20PatternAssignment2966 raw20ChunkFace1)))++((raw20PatternJobs132.map (patternJobTree raw20PatternAssignment2966 raw20ChunkFace1))++(raw20PatternJobs133.map (patternJobTree raw20PatternAssignment2966 raw20ChunkFace1)))))++(((raw20PatternJobs134.map (patternJobTree raw20PatternAssignment2966 raw20ChunkFace1))++((raw20PatternJobs135.map (patternJobTree raw20PatternAssignment2966 raw20ChunkFace1))++(raw20PatternJobs136.map (patternJobTree raw20PatternAssignment2966 raw20ChunkFace1))))++(((raw20PatternJobs137.map (patternJobTree raw20PatternAssignment2966 raw20ChunkFace1))++(raw20PatternJobs138.map (patternJobTree raw20PatternAssignment2966 raw20ChunkFace1)))++((raw20PatternJobs139.map (patternJobTree raw20PatternAssignment2966 raw20ChunkFace1))++(raw20PatternJobs140.map (patternJobTree raw20PatternAssignment2966 raw20ChunkFace1))))))
def raw20ChunkNode1538 : AssignmentTree 48 := .node raw20PatternAssignment1538 ((((raw20PatternJobs119.map (patternJobTree raw20PatternAssignment1538 raw20ChunkFace5))++(raw20PatternJobs120.map (patternJobTree raw20PatternAssignment1538 raw20ChunkFace5)))++((raw20PatternJobs121.map (patternJobTree raw20PatternAssignment1538 raw20ChunkFace5))++(raw20PatternJobs122.map (patternJobTree raw20PatternAssignment1538 raw20ChunkFace5))))++(((raw20PatternJobs123.map (patternJobTree raw20PatternAssignment1538 raw20ChunkFace5))++(raw20PatternJobs124.map (patternJobTree raw20PatternAssignment1538 raw20ChunkFace5)))++((raw20PatternJobs125.map (patternJobTree raw20PatternAssignment1538 raw20ChunkFace5))++((raw20PatternJobs126.map (patternJobTree raw20PatternAssignment1538 raw20ChunkFace5))++(raw20PatternJobs127.map (patternJobTree raw20PatternAssignment1538 raw20ChunkFace5))))))
def raw20ChunkNode1537 : AssignmentTree 48 := .node raw20PatternAssignment1537 [raw20ChunkNode1538]
def raw20ChunkNode1376 : AssignmentTree 48 := .node raw20PatternAssignment1376 ((((raw20PatternJobs104.map (patternJobTree raw20PatternAssignment1376 raw20ChunkFace5))++((raw20PatternJobs105.map (patternJobTree raw20PatternAssignment1376 raw20ChunkFace5))++(raw20PatternJobs106.map (patternJobTree raw20PatternAssignment1376 raw20ChunkFace5))))++(((raw20PatternJobs107.map (patternJobTree raw20PatternAssignment1376 raw20ChunkFace5))++(raw20PatternJobs108.map (patternJobTree raw20PatternAssignment1376 raw20ChunkFace5)))++((raw20PatternJobs109.map (patternJobTree raw20PatternAssignment1376 raw20ChunkFace5))++(raw20PatternJobs110.map (patternJobTree raw20PatternAssignment1376 raw20ChunkFace5)))))++((((raw20PatternJobs111.map (patternJobTree raw20PatternAssignment1376 raw20ChunkFace5))++(raw20PatternJobs112.map (patternJobTree raw20PatternAssignment1376 raw20ChunkFace5)))++((raw20PatternJobs113.map (patternJobTree raw20PatternAssignment1376 raw20ChunkFace5))++(raw20PatternJobs114.map (patternJobTree raw20PatternAssignment1376 raw20ChunkFace5))))++(((raw20PatternJobs115.map (patternJobTree raw20PatternAssignment1376 raw20ChunkFace5))++(raw20PatternJobs116.map (patternJobTree raw20PatternAssignment1376 raw20ChunkFace5)))++((raw20PatternJobs117.map (patternJobTree raw20PatternAssignment1376 raw20ChunkFace5))++(raw20PatternJobs118.map (patternJobTree raw20PatternAssignment1376 raw20ChunkFace5))))))
def raw20ChunkNode1375 : AssignmentTree 48 := .node raw20PatternAssignment1375 [raw20ChunkNode1376]
def raw20ChunkNode1245 : AssignmentTree 48 := .node raw20PatternAssignment1245 ((((raw20PatternJobs96.map (patternJobTree raw20PatternAssignment1245 raw20ChunkFace5))++(raw20PatternJobs97.map (patternJobTree raw20PatternAssignment1245 raw20ChunkFace5)))++((raw20PatternJobs98.map (patternJobTree raw20PatternAssignment1245 raw20ChunkFace5))++(raw20PatternJobs99.map (patternJobTree raw20PatternAssignment1245 raw20ChunkFace5))))++(((raw20PatternJobs100.map (patternJobTree raw20PatternAssignment1245 raw20ChunkFace5))++(raw20PatternJobs101.map (patternJobTree raw20PatternAssignment1245 raw20ChunkFace5)))++((raw20PatternJobs102.map (patternJobTree raw20PatternAssignment1245 raw20ChunkFace5))++(raw20PatternJobs103.map (patternJobTree raw20PatternAssignment1245 raw20ChunkFace5)))))
def raw20ChunkNode1244 : AssignmentTree 48 := .node raw20PatternAssignment1244 [raw20ChunkNode1245]
def raw20ChunkNode1163 : AssignmentTree 48 := .node raw20PatternAssignment1163 ((((raw20PatternJobs88.map (patternJobTree raw20PatternAssignment1163 raw20ChunkFace5))++(raw20PatternJobs89.map (patternJobTree raw20PatternAssignment1163 raw20ChunkFace5)))++((raw20PatternJobs90.map (patternJobTree raw20PatternAssignment1163 raw20ChunkFace5))++(raw20PatternJobs91.map (patternJobTree raw20PatternAssignment1163 raw20ChunkFace5))))++(((raw20PatternJobs92.map (patternJobTree raw20PatternAssignment1163 raw20ChunkFace5))++(raw20PatternJobs93.map (patternJobTree raw20PatternAssignment1163 raw20ChunkFace5)))++((raw20PatternJobs94.map (patternJobTree raw20PatternAssignment1163 raw20ChunkFace5))++(raw20PatternJobs95.map (patternJobTree raw20PatternAssignment1163 raw20ChunkFace5)))))
def raw20ChunkNode1162 : AssignmentTree 48 := .node raw20PatternAssignment1162 [raw20ChunkNode1163]
def raw20ChunkNode1061 : AssignmentTree 48 := .node raw20PatternAssignment1061 ((((raw20PatternJobs78.map (patternJobTree raw20PatternAssignment1061 raw20ChunkFace5))++(raw20PatternJobs79.map (patternJobTree raw20PatternAssignment1061 raw20ChunkFace5)))++((raw20PatternJobs80.map (patternJobTree raw20PatternAssignment1061 raw20ChunkFace5))++((raw20PatternJobs81.map (patternJobTree raw20PatternAssignment1061 raw20ChunkFace5))++(raw20PatternJobs82.map (patternJobTree raw20PatternAssignment1061 raw20ChunkFace5)))))++(((raw20PatternJobs83.map (patternJobTree raw20PatternAssignment1061 raw20ChunkFace5))++(raw20PatternJobs84.map (patternJobTree raw20PatternAssignment1061 raw20ChunkFace5)))++((raw20PatternJobs85.map (patternJobTree raw20PatternAssignment1061 raw20ChunkFace5))++((raw20PatternJobs86.map (patternJobTree raw20PatternAssignment1061 raw20ChunkFace5))++(raw20PatternJobs87.map (patternJobTree raw20PatternAssignment1061 raw20ChunkFace5))))))
def raw20ChunkNode1060 : AssignmentTree 48 := .node raw20PatternAssignment1060 [raw20ChunkNode1061]
def raw20ChunkNode950 : AssignmentTree 48 := .node raw20PatternAssignment950 ((((raw20PatternJobs68.map (patternJobTree raw20PatternAssignment950 raw20ChunkFace5))++(raw20PatternJobs69.map (patternJobTree raw20PatternAssignment950 raw20ChunkFace5)))++((raw20PatternJobs70.map (patternJobTree raw20PatternAssignment950 raw20ChunkFace5))++((raw20PatternJobs71.map (patternJobTree raw20PatternAssignment950 raw20ChunkFace5))++(raw20PatternJobs72.map (patternJobTree raw20PatternAssignment950 raw20ChunkFace5)))))++(((raw20PatternJobs73.map (patternJobTree raw20PatternAssignment950 raw20ChunkFace5))++(raw20PatternJobs74.map (patternJobTree raw20PatternAssignment950 raw20ChunkFace5)))++((raw20PatternJobs75.map (patternJobTree raw20PatternAssignment950 raw20ChunkFace5))++((raw20PatternJobs76.map (patternJobTree raw20PatternAssignment950 raw20ChunkFace5))++(raw20PatternJobs77.map (patternJobTree raw20PatternAssignment950 raw20ChunkFace5))))))
def raw20ChunkNode949 : AssignmentTree 48 := .node raw20PatternAssignment949 [raw20ChunkNode950]
def raw20ChunkNode833 : AssignmentTree 48 := .node raw20PatternAssignment833 ((((raw20PatternJobs57.map (patternJobTree raw20PatternAssignment833 raw20ChunkFace5))++(raw20PatternJobs58.map (patternJobTree raw20PatternAssignment833 raw20ChunkFace5)))++((raw20PatternJobs59.map (patternJobTree raw20PatternAssignment833 raw20ChunkFace5))++((raw20PatternJobs60.map (patternJobTree raw20PatternAssignment833 raw20ChunkFace5))++(raw20PatternJobs61.map (patternJobTree raw20PatternAssignment833 raw20ChunkFace5)))))++(((raw20PatternJobs62.map (patternJobTree raw20PatternAssignment833 raw20ChunkFace5))++((raw20PatternJobs63.map (patternJobTree raw20PatternAssignment833 raw20ChunkFace5))++(raw20PatternJobs64.map (patternJobTree raw20PatternAssignment833 raw20ChunkFace5))))++((raw20PatternJobs65.map (patternJobTree raw20PatternAssignment833 raw20ChunkFace5))++((raw20PatternJobs66.map (patternJobTree raw20PatternAssignment833 raw20ChunkFace5))++(raw20PatternJobs67.map (patternJobTree raw20PatternAssignment833 raw20ChunkFace5))))))
def raw20ChunkNode832 : AssignmentTree 48 := .node raw20PatternAssignment832 [raw20ChunkNode833]
def raw20ChunkNode343 : AssignmentTree 48 := .node raw20PatternAssignment343 (((raw20PatternJobs50.map (patternJobTree raw20PatternAssignment343 raw20ChunkFace5))++((raw20PatternJobs51.map (patternJobTree raw20PatternAssignment343 raw20ChunkFace5))++(raw20PatternJobs52.map (patternJobTree raw20PatternAssignment343 raw20ChunkFace5))))++(((raw20PatternJobs53.map (patternJobTree raw20PatternAssignment343 raw20ChunkFace5))++(raw20PatternJobs54.map (patternJobTree raw20PatternAssignment343 raw20ChunkFace5)))++((raw20PatternJobs55.map (patternJobTree raw20PatternAssignment343 raw20ChunkFace5))++(raw20PatternJobs56.map (patternJobTree raw20PatternAssignment343 raw20ChunkFace5)))))
def raw20ChunkNode342 : AssignmentTree 48 := .node raw20PatternAssignment342 [raw20ChunkNode343]
def raw20ChunkNode25 : AssignmentTree 48 := .node raw20PatternAssignment25 (((((raw20PatternJobs27.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))++(raw20PatternJobs28.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5)))++((raw20PatternJobs29.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))++((raw20PatternJobs30.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))++(raw20PatternJobs31.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5)))))++(((raw20PatternJobs32.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))++((raw20PatternJobs33.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))++(raw20PatternJobs34.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))))++((raw20PatternJobs35.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))++((raw20PatternJobs36.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))++(raw20PatternJobs37.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))))))++((((raw20PatternJobs38.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))++((raw20PatternJobs39.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))++(raw20PatternJobs40.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))))++((raw20PatternJobs41.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))++((raw20PatternJobs42.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))++(raw20PatternJobs43.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5)))))++(((raw20PatternJobs44.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))++((raw20PatternJobs45.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))++(raw20PatternJobs46.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))))++((raw20PatternJobs47.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))++((raw20PatternJobs48.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5))++(raw20PatternJobs49.map (patternJobTree raw20PatternAssignment25 raw20ChunkFace5)))))))
def raw20ChunkNode24 : AssignmentTree 48 := .node raw20PatternAssignment24 [raw20ChunkNode25]
def raw20ChunkNode23 : AssignmentTree 48 := .node raw20PatternAssignment23 ((([raw20ChunkNode24]++((raw20PatternJobs23.map (patternJobTree raw20PatternAssignment23 raw20ChunkFace3))++[raw20ChunkNode342]))++((raw20PatternJobs24.map (patternJobTree raw20PatternAssignment23 raw20ChunkFace3))++((raw20PatternJobs25.map (patternJobTree raw20PatternAssignment23 raw20ChunkFace3))++[raw20ChunkNode832])))++(([raw20ChunkNode949]++([raw20ChunkNode1060]++[raw20ChunkNode1162]))++(([raw20ChunkNode1244]++(raw20PatternJobs26.map (patternJobTree raw20PatternAssignment23 raw20ChunkFace3)))++([raw20ChunkNode1375]++[raw20ChunkNode1537]))))
def raw20ChunkNode2 : AssignmentTree 48 := .node raw20PatternAssignment2 ((raw20PatternJobs21.map (patternJobTree raw20PatternAssignment2 raw20ChunkFace2))++([raw20ChunkNode23]++(raw20PatternJobs22.map (patternJobTree raw20PatternAssignment2 raw20ChunkFace2))))
def raw20ChunkNode1 : AssignmentTree 48 := .node raw20PatternAssignment1 (((([raw20ChunkNode2]++(raw20PatternJobs1.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1)))++((raw20PatternJobs2.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1))++((raw20PatternJobs3.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1))++(raw20PatternJobs4.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1)))))++(((raw20PatternJobs5.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1))++(raw20PatternJobs6.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1)))++((raw20PatternJobs7.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1))++((raw20PatternJobs8.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1))++(raw20PatternJobs9.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1))))))++((((raw20PatternJobs10.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1))++(raw20PatternJobs11.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1)))++((raw20PatternJobs12.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1))++((raw20PatternJobs13.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1))++(raw20PatternJobs14.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1)))))++(((raw20PatternJobs15.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1))++((raw20PatternJobs16.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1))++(raw20PatternJobs17.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1))))++((raw20PatternJobs18.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1))++((raw20PatternJobs19.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1))++(raw20PatternJobs20.map (patternJobTree raw20PatternAssignment1 raw20ChunkFace1)))))))
def raw20ChunkNode0 : AssignmentTree 48 := .node raw20PatternAssignment0 ([raw20ChunkNode1]++([raw20ChunkNode2966]++(raw20PatternJobs0.map (patternJobTree raw20PatternAssignment0 raw20ChunkFace0))))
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
theorem raw20_chunk_children_0 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport0 raw20ChunkNode0.assignment
      raw20ChunkRefFace0 (candidatePatterns raw20ChunkRefFace0.face raw20ChunkNode0.assignment)
      raw20ChunkNode0.children=true := by decide +kernel
theorem raw20_chunk_children_1 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport1 raw20ChunkNode1.assignment
      raw20ChunkRefFace1 (candidatePatterns raw20ChunkRefFace1.face raw20ChunkNode1.assignment)
      raw20ChunkNode1.children=true := by decide +kernel
theorem raw20_chunk_children_2 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport2 raw20ChunkNode2.assignment
      raw20ChunkRefFace2 (candidatePatterns raw20ChunkRefFace2.face raw20ChunkNode2.assignment)
      raw20ChunkNode2.children=true := by decide +kernel
theorem raw20_chunk_children_23 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport3 raw20ChunkNode23.assignment
      raw20ChunkRefFace3 (candidatePatterns raw20ChunkRefFace3.face raw20ChunkNode23.assignment)
      raw20ChunkNode23.children=true := by decide +kernel
theorem raw20_chunk_children_24 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport4 raw20ChunkNode24.assignment
      raw20ChunkRefFace4 (candidatePatterns raw20ChunkRefFace4.face raw20ChunkNode24.assignment)
      raw20ChunkNode24.children=true := by decide +kernel
theorem raw20_chunk_children_25 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport5 raw20ChunkNode25.assignment
      raw20ChunkRefFace5 (candidatePatterns raw20ChunkRefFace5.face raw20ChunkNode25.assignment)
      raw20ChunkNode25.children=true := by decide +kernel
theorem raw20_chunk_children_342 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport4 raw20ChunkNode342.assignment
      raw20ChunkRefFace4 (candidatePatterns raw20ChunkRefFace4.face raw20ChunkNode342.assignment)
      raw20ChunkNode342.children=true := by decide +kernel
theorem raw20_chunk_children_343 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport5 raw20ChunkNode343.assignment
      raw20ChunkRefFace5 (candidatePatterns raw20ChunkRefFace5.face raw20ChunkNode343.assignment)
      raw20ChunkNode343.children=true := by decide +kernel
theorem raw20_chunk_children_832 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport4 raw20ChunkNode832.assignment
      raw20ChunkRefFace4 (candidatePatterns raw20ChunkRefFace4.face raw20ChunkNode832.assignment)
      raw20ChunkNode832.children=true := by decide +kernel
theorem raw20_chunk_children_833 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport5 raw20ChunkNode833.assignment
      raw20ChunkRefFace5 (candidatePatterns raw20ChunkRefFace5.face raw20ChunkNode833.assignment)
      raw20ChunkNode833.children=true := by decide +kernel
theorem raw20_chunk_children_949 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport4 raw20ChunkNode949.assignment
      raw20ChunkRefFace4 (candidatePatterns raw20ChunkRefFace4.face raw20ChunkNode949.assignment)
      raw20ChunkNode949.children=true := by decide +kernel
theorem raw20_chunk_children_950 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport5 raw20ChunkNode950.assignment
      raw20ChunkRefFace5 (candidatePatterns raw20ChunkRefFace5.face raw20ChunkNode950.assignment)
      raw20ChunkNode950.children=true := by decide +kernel
theorem raw20_chunk_children_1060 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport4 raw20ChunkNode1060.assignment
      raw20ChunkRefFace4 (candidatePatterns raw20ChunkRefFace4.face raw20ChunkNode1060.assignment)
      raw20ChunkNode1060.children=true := by decide +kernel
theorem raw20_chunk_children_1061 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport5 raw20ChunkNode1061.assignment
      raw20ChunkRefFace5 (candidatePatterns raw20ChunkRefFace5.face raw20ChunkNode1061.assignment)
      raw20ChunkNode1061.children=true := by decide +kernel
theorem raw20_chunk_children_1162 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport4 raw20ChunkNode1162.assignment
      raw20ChunkRefFace4 (candidatePatterns raw20ChunkRefFace4.face raw20ChunkNode1162.assignment)
      raw20ChunkNode1162.children=true := by decide +kernel
theorem raw20_chunk_children_1163 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport5 raw20ChunkNode1163.assignment
      raw20ChunkRefFace5 (candidatePatterns raw20ChunkRefFace5.face raw20ChunkNode1163.assignment)
      raw20ChunkNode1163.children=true := by decide +kernel
theorem raw20_chunk_children_1244 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport4 raw20ChunkNode1244.assignment
      raw20ChunkRefFace4 (candidatePatterns raw20ChunkRefFace4.face raw20ChunkNode1244.assignment)
      raw20ChunkNode1244.children=true := by decide +kernel
theorem raw20_chunk_children_1245 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport5 raw20ChunkNode1245.assignment
      raw20ChunkRefFace5 (candidatePatterns raw20ChunkRefFace5.face raw20ChunkNode1245.assignment)
      raw20ChunkNode1245.children=true := by decide +kernel
theorem raw20_chunk_children_1375 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport4 raw20ChunkNode1375.assignment
      raw20ChunkRefFace4 (candidatePatterns raw20ChunkRefFace4.face raw20ChunkNode1375.assignment)
      raw20ChunkNode1375.children=true := by decide +kernel
theorem raw20_chunk_children_1376 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport5 raw20ChunkNode1376.assignment
      raw20ChunkRefFace5 (candidatePatterns raw20ChunkRefFace5.face raw20ChunkNode1376.assignment)
      raw20ChunkNode1376.children=true := by decide +kernel
theorem raw20_chunk_children_1537 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport4 raw20ChunkNode1537.assignment
      raw20ChunkRefFace4 (candidatePatterns raw20ChunkRefFace4.face raw20ChunkNode1537.assignment)
      raw20ChunkNode1537.children=true := by decide +kernel
theorem raw20_chunk_children_1538 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport5 raw20ChunkNode1538.assignment
      raw20ChunkRefFace5 (candidatePatterns raw20ChunkRefFace5.face raw20ChunkNode1538.assignment)
      raw20ChunkNode1538.children=true := by decide +kernel
theorem raw20_chunk_children_2966 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport1 raw20ChunkNode2966.assignment
      raw20ChunkRefFace1 (candidatePatterns raw20ChunkRefFace1.face raw20ChunkNode2966.assignment)
      raw20ChunkNode2966.children=true := by decide +kernel
theorem raw20_chunk_children_2967 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport2 raw20ChunkNode2967.assignment
      raw20ChunkRefFace2 (candidatePatterns raw20ChunkRefFace2.face raw20ChunkNode2967.assignment)
      raw20ChunkNode2967.children=true := by decide +kernel
theorem raw20_chunk_children_2968 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport3 raw20ChunkNode2968.assignment
      raw20ChunkRefFace3 (candidatePatterns raw20ChunkRefFace3.face raw20ChunkNode2968.assignment)
      raw20ChunkNode2968.children=true := by decide +kernel
theorem raw20_chunk_children_2969 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport4 raw20ChunkNode2969.assignment
      raw20ChunkRefFace4 (candidatePatterns raw20ChunkRefFace4.face raw20ChunkNode2969.assignment)
      raw20ChunkNode2969.children=true := by decide +kernel
theorem raw20_chunk_children_2970 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport5 raw20ChunkNode2970.assignment
      raw20ChunkRefFace5 (candidatePatterns raw20ChunkRefFace5.face raw20ChunkNode2970.assignment)
      raw20ChunkNode2970.children=true := by decide +kernel
theorem raw20_chunk_children_3431 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport4 raw20ChunkNode3431.assignment
      raw20ChunkRefFace4 (candidatePatterns raw20ChunkRefFace4.face raw20ChunkNode3431.assignment)
      raw20ChunkNode3431.children=true := by decide +kernel
theorem raw20_chunk_children_3432 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport5 raw20ChunkNode3432.assignment
      raw20ChunkRefFace5 (candidatePatterns raw20ChunkRefFace5.face raw20ChunkNode3432.assignment)
      raw20ChunkNode3432.children=true := by decide +kernel
theorem raw20_chunk_children_3536 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport4 raw20ChunkNode3536.assignment
      raw20ChunkRefFace4 (candidatePatterns raw20ChunkRefFace4.face raw20ChunkNode3536.assignment)
      raw20ChunkNode3536.children=true := by decide +kernel
theorem raw20_chunk_children_3537 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport5 raw20ChunkNode3537.assignment
      raw20ChunkRefFace5 (candidatePatterns raw20ChunkRefFace5.face raw20ChunkNode3537.assignment)
      raw20ChunkNode3537.children=true := by decide +kernel
theorem raw20_chunk_children_3641 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport4 raw20ChunkNode3641.assignment
      raw20ChunkRefFace4 (candidatePatterns raw20ChunkRefFace4.face raw20ChunkNode3641.assignment)
      raw20ChunkNode3641.children=true := by decide +kernel
theorem raw20_chunk_children_3642 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport5 raw20ChunkNode3642.assignment
      raw20ChunkRefFace5 (candidatePatterns raw20ChunkRefFace5.face raw20ChunkNode3642.assignment)
      raw20ChunkNode3642.children=true := by decide +kernel
theorem raw20_chunk_children_3935 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport4 raw20ChunkNode3935.assignment
      raw20ChunkRefFace4 (candidatePatterns raw20ChunkRefFace4.face raw20ChunkNode3935.assignment)
      raw20ChunkNode3935.children=true := by decide +kernel
theorem raw20_chunk_children_3936 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport5 raw20ChunkNode3936.assignment
      raw20ChunkRefFace5 (candidatePatterns raw20ChunkRefFace5.face raw20ChunkNode3936.assignment)
      raw20ChunkNode3936.children=true := by decide +kernel
theorem raw20_chunk_children_4073 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport4 raw20ChunkNode4073.assignment
      raw20ChunkRefFace4 (candidatePatterns raw20ChunkRefFace4.face raw20ChunkNode4073.assignment)
      raw20ChunkNode4073.children=true := by decide +kernel
theorem raw20_chunk_children_4074 :
    checkRefinementChildren raw20ChunkPrune raw20ChunkSupport5 raw20ChunkNode4074.assignment
      raw20ChunkRefFace5 (candidatePatterns raw20ChunkRefFace5.face raw20ChunkNode4074.assignment)
      raw20ChunkNode4074.children=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw20_pattern_checked_0 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport1 raw20ChunkPlan1 raw20PatternAssignment0
      raw20ChunkFace0 raw20PatternJobs0=true := by decide +kernel
theorem raw20_pattern_checked_1 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs1=true := by decide +kernel
theorem raw20_pattern_checked_2 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs2=true := by decide +kernel
theorem raw20_pattern_checked_3 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs3=true := by decide +kernel
theorem raw20_pattern_checked_4 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs4=true := by decide +kernel
theorem raw20_pattern_checked_5 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs5=true := by decide +kernel
theorem raw20_pattern_checked_6 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs6=true := by decide +kernel
theorem raw20_pattern_checked_7 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs7=true := by decide +kernel
theorem raw20_pattern_checked_8 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs8=true := by decide +kernel
theorem raw20_pattern_checked_9 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs9=true := by decide +kernel
theorem raw20_pattern_checked_10 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs10=true := by decide +kernel
theorem raw20_pattern_checked_11 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs11=true := by decide +kernel
theorem raw20_pattern_checked_12 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs12=true := by decide +kernel
theorem raw20_pattern_checked_13 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs13=true := by decide +kernel
theorem raw20_pattern_checked_14 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs14=true := by decide +kernel
theorem raw20_pattern_checked_15 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs15=true := by decide +kernel
theorem raw20_pattern_checked_16 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs16=true := by decide +kernel
theorem raw20_pattern_checked_17 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs17=true := by decide +kernel
theorem raw20_pattern_checked_18 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs18=true := by decide +kernel
theorem raw20_pattern_checked_19 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs19=true := by decide +kernel
theorem raw20_pattern_checked_20 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment1
      raw20ChunkFace1 raw20PatternJobs20=true := by decide +kernel
theorem raw20_pattern_checked_21 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport3 raw20ChunkPlan3 raw20PatternAssignment2
      raw20ChunkFace2 raw20PatternJobs21=true := by decide +kernel
theorem raw20_pattern_checked_22 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport3 raw20ChunkPlan3 raw20PatternAssignment2
      raw20ChunkFace2 raw20PatternJobs22=true := by decide +kernel
theorem raw20_pattern_checked_23 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20PatternAssignment23
      raw20ChunkFace3 raw20PatternJobs23=true := by decide +kernel
theorem raw20_pattern_checked_24 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20PatternAssignment23
      raw20ChunkFace3 raw20PatternJobs24=true := by decide +kernel
theorem raw20_pattern_checked_25 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20PatternAssignment23
      raw20ChunkFace3 raw20PatternJobs25=true := by decide +kernel
theorem raw20_pattern_checked_26 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20PatternAssignment23
      raw20ChunkFace3 raw20PatternJobs26=true := by decide +kernel
theorem raw20_pattern_checked_27 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs27=true := by decide +kernel
theorem raw20_pattern_checked_28 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs28=true := by decide +kernel
theorem raw20_pattern_checked_29 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs29=true := by decide +kernel
theorem raw20_pattern_checked_30 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs30=true := by decide +kernel
theorem raw20_pattern_checked_31 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs31=true := by decide +kernel
theorem raw20_pattern_checked_32 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs32=true := by decide +kernel
theorem raw20_pattern_checked_33 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs33=true := by decide +kernel
theorem raw20_pattern_checked_34 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs34=true := by decide +kernel
theorem raw20_pattern_checked_35 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs35=true := by decide +kernel
theorem raw20_pattern_checked_36 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs36=true := by decide +kernel
theorem raw20_pattern_checked_37 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs37=true := by decide +kernel
theorem raw20_pattern_checked_38 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs38=true := by decide +kernel
theorem raw20_pattern_checked_39 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs39=true := by decide +kernel
theorem raw20_pattern_checked_40 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs40=true := by decide +kernel
theorem raw20_pattern_checked_41 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs41=true := by decide +kernel
theorem raw20_pattern_checked_42 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs42=true := by decide +kernel
theorem raw20_pattern_checked_43 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs43=true := by decide +kernel
theorem raw20_pattern_checked_44 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs44=true := by decide +kernel
theorem raw20_pattern_checked_45 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs45=true := by decide +kernel
theorem raw20_pattern_checked_46 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs46=true := by decide +kernel
theorem raw20_pattern_checked_47 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs47=true := by decide +kernel
theorem raw20_pattern_checked_48 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs48=true := by decide +kernel
theorem raw20_pattern_checked_49 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment25
      raw20ChunkFace5 raw20PatternJobs49=true := by decide +kernel
theorem raw20_pattern_checked_50 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment343
      raw20ChunkFace5 raw20PatternJobs50=true := by decide +kernel
theorem raw20_pattern_checked_51 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment343
      raw20ChunkFace5 raw20PatternJobs51=true := by decide +kernel
theorem raw20_pattern_checked_52 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment343
      raw20ChunkFace5 raw20PatternJobs52=true := by decide +kernel
theorem raw20_pattern_checked_53 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment343
      raw20ChunkFace5 raw20PatternJobs53=true := by decide +kernel
theorem raw20_pattern_checked_54 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment343
      raw20ChunkFace5 raw20PatternJobs54=true := by decide +kernel
theorem raw20_pattern_checked_55 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment343
      raw20ChunkFace5 raw20PatternJobs55=true := by decide +kernel
theorem raw20_pattern_checked_56 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment343
      raw20ChunkFace5 raw20PatternJobs56=true := by decide +kernel
theorem raw20_pattern_checked_57 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment833
      raw20ChunkFace5 raw20PatternJobs57=true := by decide +kernel
theorem raw20_pattern_checked_58 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment833
      raw20ChunkFace5 raw20PatternJobs58=true := by decide +kernel
theorem raw20_pattern_checked_59 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment833
      raw20ChunkFace5 raw20PatternJobs59=true := by decide +kernel
theorem raw20_pattern_checked_60 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment833
      raw20ChunkFace5 raw20PatternJobs60=true := by decide +kernel
theorem raw20_pattern_checked_61 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment833
      raw20ChunkFace5 raw20PatternJobs61=true := by decide +kernel
theorem raw20_pattern_checked_62 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment833
      raw20ChunkFace5 raw20PatternJobs62=true := by decide +kernel
theorem raw20_pattern_checked_63 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment833
      raw20ChunkFace5 raw20PatternJobs63=true := by decide +kernel
theorem raw20_pattern_checked_64 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment833
      raw20ChunkFace5 raw20PatternJobs64=true := by decide +kernel
theorem raw20_pattern_checked_65 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment833
      raw20ChunkFace5 raw20PatternJobs65=true := by decide +kernel
theorem raw20_pattern_checked_66 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment833
      raw20ChunkFace5 raw20PatternJobs66=true := by decide +kernel
theorem raw20_pattern_checked_67 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment833
      raw20ChunkFace5 raw20PatternJobs67=true := by decide +kernel
theorem raw20_pattern_checked_68 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment950
      raw20ChunkFace5 raw20PatternJobs68=true := by decide +kernel
theorem raw20_pattern_checked_69 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment950
      raw20ChunkFace5 raw20PatternJobs69=true := by decide +kernel
theorem raw20_pattern_checked_70 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment950
      raw20ChunkFace5 raw20PatternJobs70=true := by decide +kernel
theorem raw20_pattern_checked_71 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment950
      raw20ChunkFace5 raw20PatternJobs71=true := by decide +kernel
theorem raw20_pattern_checked_72 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment950
      raw20ChunkFace5 raw20PatternJobs72=true := by decide +kernel
theorem raw20_pattern_checked_73 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment950
      raw20ChunkFace5 raw20PatternJobs73=true := by decide +kernel
theorem raw20_pattern_checked_74 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment950
      raw20ChunkFace5 raw20PatternJobs74=true := by decide +kernel
theorem raw20_pattern_checked_75 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment950
      raw20ChunkFace5 raw20PatternJobs75=true := by decide +kernel
theorem raw20_pattern_checked_76 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment950
      raw20ChunkFace5 raw20PatternJobs76=true := by decide +kernel
theorem raw20_pattern_checked_77 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment950
      raw20ChunkFace5 raw20PatternJobs77=true := by decide +kernel
theorem raw20_pattern_checked_78 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1061
      raw20ChunkFace5 raw20PatternJobs78=true := by decide +kernel
theorem raw20_pattern_checked_79 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1061
      raw20ChunkFace5 raw20PatternJobs79=true := by decide +kernel
theorem raw20_pattern_checked_80 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1061
      raw20ChunkFace5 raw20PatternJobs80=true := by decide +kernel
theorem raw20_pattern_checked_81 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1061
      raw20ChunkFace5 raw20PatternJobs81=true := by decide +kernel
theorem raw20_pattern_checked_82 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1061
      raw20ChunkFace5 raw20PatternJobs82=true := by decide +kernel
theorem raw20_pattern_checked_83 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1061
      raw20ChunkFace5 raw20PatternJobs83=true := by decide +kernel
theorem raw20_pattern_checked_84 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1061
      raw20ChunkFace5 raw20PatternJobs84=true := by decide +kernel
theorem raw20_pattern_checked_85 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1061
      raw20ChunkFace5 raw20PatternJobs85=true := by decide +kernel
theorem raw20_pattern_checked_86 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1061
      raw20ChunkFace5 raw20PatternJobs86=true := by decide +kernel
theorem raw20_pattern_checked_87 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1061
      raw20ChunkFace5 raw20PatternJobs87=true := by decide +kernel
theorem raw20_pattern_checked_88 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1163
      raw20ChunkFace5 raw20PatternJobs88=true := by decide +kernel
theorem raw20_pattern_checked_89 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1163
      raw20ChunkFace5 raw20PatternJobs89=true := by decide +kernel
theorem raw20_pattern_checked_90 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1163
      raw20ChunkFace5 raw20PatternJobs90=true := by decide +kernel
theorem raw20_pattern_checked_91 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1163
      raw20ChunkFace5 raw20PatternJobs91=true := by decide +kernel
theorem raw20_pattern_checked_92 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1163
      raw20ChunkFace5 raw20PatternJobs92=true := by decide +kernel
theorem raw20_pattern_checked_93 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1163
      raw20ChunkFace5 raw20PatternJobs93=true := by decide +kernel
theorem raw20_pattern_checked_94 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1163
      raw20ChunkFace5 raw20PatternJobs94=true := by decide +kernel
theorem raw20_pattern_checked_95 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1163
      raw20ChunkFace5 raw20PatternJobs95=true := by decide +kernel
theorem raw20_pattern_checked_96 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1245
      raw20ChunkFace5 raw20PatternJobs96=true := by decide +kernel
theorem raw20_pattern_checked_97 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1245
      raw20ChunkFace5 raw20PatternJobs97=true := by decide +kernel
theorem raw20_pattern_checked_98 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1245
      raw20ChunkFace5 raw20PatternJobs98=true := by decide +kernel
theorem raw20_pattern_checked_99 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1245
      raw20ChunkFace5 raw20PatternJobs99=true := by decide +kernel
theorem raw20_pattern_checked_100 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1245
      raw20ChunkFace5 raw20PatternJobs100=true := by decide +kernel
theorem raw20_pattern_checked_101 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1245
      raw20ChunkFace5 raw20PatternJobs101=true := by decide +kernel
theorem raw20_pattern_checked_102 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1245
      raw20ChunkFace5 raw20PatternJobs102=true := by decide +kernel
theorem raw20_pattern_checked_103 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1245
      raw20ChunkFace5 raw20PatternJobs103=true := by decide +kernel
theorem raw20_pattern_checked_104 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1376
      raw20ChunkFace5 raw20PatternJobs104=true := by decide +kernel
theorem raw20_pattern_checked_105 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1376
      raw20ChunkFace5 raw20PatternJobs105=true := by decide +kernel
theorem raw20_pattern_checked_106 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1376
      raw20ChunkFace5 raw20PatternJobs106=true := by decide +kernel
theorem raw20_pattern_checked_107 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1376
      raw20ChunkFace5 raw20PatternJobs107=true := by decide +kernel
theorem raw20_pattern_checked_108 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1376
      raw20ChunkFace5 raw20PatternJobs108=true := by decide +kernel
theorem raw20_pattern_checked_109 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1376
      raw20ChunkFace5 raw20PatternJobs109=true := by decide +kernel
theorem raw20_pattern_checked_110 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1376
      raw20ChunkFace5 raw20PatternJobs110=true := by decide +kernel
theorem raw20_pattern_checked_111 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1376
      raw20ChunkFace5 raw20PatternJobs111=true := by decide +kernel
theorem raw20_pattern_checked_112 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1376
      raw20ChunkFace5 raw20PatternJobs112=true := by decide +kernel
theorem raw20_pattern_checked_113 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1376
      raw20ChunkFace5 raw20PatternJobs113=true := by decide +kernel
theorem raw20_pattern_checked_114 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1376
      raw20ChunkFace5 raw20PatternJobs114=true := by decide +kernel
theorem raw20_pattern_checked_115 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1376
      raw20ChunkFace5 raw20PatternJobs115=true := by decide +kernel
theorem raw20_pattern_checked_116 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1376
      raw20ChunkFace5 raw20PatternJobs116=true := by decide +kernel
theorem raw20_pattern_checked_117 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1376
      raw20ChunkFace5 raw20PatternJobs117=true := by decide +kernel
theorem raw20_pattern_checked_118 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1376
      raw20ChunkFace5 raw20PatternJobs118=true := by decide +kernel
theorem raw20_pattern_checked_119 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1538
      raw20ChunkFace5 raw20PatternJobs119=true := by decide +kernel
theorem raw20_pattern_checked_120 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1538
      raw20ChunkFace5 raw20PatternJobs120=true := by decide +kernel
theorem raw20_pattern_checked_121 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1538
      raw20ChunkFace5 raw20PatternJobs121=true := by decide +kernel
theorem raw20_pattern_checked_122 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1538
      raw20ChunkFace5 raw20PatternJobs122=true := by decide +kernel
theorem raw20_pattern_checked_123 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1538
      raw20ChunkFace5 raw20PatternJobs123=true := by decide +kernel
theorem raw20_pattern_checked_124 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1538
      raw20ChunkFace5 raw20PatternJobs124=true := by decide +kernel
theorem raw20_pattern_checked_125 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1538
      raw20ChunkFace5 raw20PatternJobs125=true := by decide +kernel
theorem raw20_pattern_checked_126 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1538
      raw20ChunkFace5 raw20PatternJobs126=true := by decide +kernel
theorem raw20_pattern_checked_127 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment1538
      raw20ChunkFace5 raw20PatternJobs127=true := by decide +kernel
theorem raw20_pattern_checked_128 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment2966
      raw20ChunkFace1 raw20PatternJobs128=true := by decide +kernel
theorem raw20_pattern_checked_129 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment2966
      raw20ChunkFace1 raw20PatternJobs129=true := by decide +kernel
theorem raw20_pattern_checked_130 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment2966
      raw20ChunkFace1 raw20PatternJobs130=true := by decide +kernel
theorem raw20_pattern_checked_131 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment2966
      raw20ChunkFace1 raw20PatternJobs131=true := by decide +kernel
theorem raw20_pattern_checked_132 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment2966
      raw20ChunkFace1 raw20PatternJobs132=true := by decide +kernel
theorem raw20_pattern_checked_133 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment2966
      raw20ChunkFace1 raw20PatternJobs133=true := by decide +kernel
theorem raw20_pattern_checked_134 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment2966
      raw20ChunkFace1 raw20PatternJobs134=true := by decide +kernel
theorem raw20_pattern_checked_135 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment2966
      raw20ChunkFace1 raw20PatternJobs135=true := by decide +kernel
theorem raw20_pattern_checked_136 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment2966
      raw20ChunkFace1 raw20PatternJobs136=true := by decide +kernel
theorem raw20_pattern_checked_137 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment2966
      raw20ChunkFace1 raw20PatternJobs137=true := by decide +kernel
theorem raw20_pattern_checked_138 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment2966
      raw20ChunkFace1 raw20PatternJobs138=true := by decide +kernel
theorem raw20_pattern_checked_139 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment2966
      raw20ChunkFace1 raw20PatternJobs139=true := by decide +kernel
theorem raw20_pattern_checked_140 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20PatternAssignment2966
      raw20ChunkFace1 raw20PatternJobs140=true := by decide +kernel
theorem raw20_pattern_checked_141 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20PatternAssignment2968
      raw20ChunkFace3 raw20PatternJobs141=true := by decide +kernel
theorem raw20_pattern_checked_142 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20PatternAssignment2968
      raw20ChunkFace3 raw20PatternJobs142=true := by decide +kernel
theorem raw20_pattern_checked_143 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20PatternAssignment2968
      raw20ChunkFace3 raw20PatternJobs143=true := by decide +kernel
theorem raw20_pattern_checked_144 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20PatternAssignment2968
      raw20ChunkFace3 raw20PatternJobs144=true := by decide +kernel
theorem raw20_pattern_checked_145 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment2970
      raw20ChunkFace5 raw20PatternJobs145=true := by decide +kernel
theorem raw20_pattern_checked_146 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment2970
      raw20ChunkFace5 raw20PatternJobs146=true := by decide +kernel
theorem raw20_pattern_checked_147 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment2970
      raw20ChunkFace5 raw20PatternJobs147=true := by decide +kernel
theorem raw20_pattern_checked_148 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment2970
      raw20ChunkFace5 raw20PatternJobs148=true := by decide +kernel
theorem raw20_pattern_checked_149 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment2970
      raw20ChunkFace5 raw20PatternJobs149=true := by decide +kernel
theorem raw20_pattern_checked_150 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment2970
      raw20ChunkFace5 raw20PatternJobs150=true := by decide +kernel
theorem raw20_pattern_checked_151 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment2970
      raw20ChunkFace5 raw20PatternJobs151=true := by decide +kernel
theorem raw20_pattern_checked_152 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment2970
      raw20ChunkFace5 raw20PatternJobs152=true := by decide +kernel
theorem raw20_pattern_checked_153 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment2970
      raw20ChunkFace5 raw20PatternJobs153=true := by decide +kernel
theorem raw20_pattern_checked_154 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment2970
      raw20ChunkFace5 raw20PatternJobs154=true := by decide +kernel
theorem raw20_pattern_checked_155 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment2970
      raw20ChunkFace5 raw20PatternJobs155=true := by decide +kernel
theorem raw20_pattern_checked_156 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment2970
      raw20ChunkFace5 raw20PatternJobs156=true := by decide +kernel
theorem raw20_pattern_checked_157 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment2970
      raw20ChunkFace5 raw20PatternJobs157=true := by decide +kernel
theorem raw20_pattern_checked_158 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment2970
      raw20ChunkFace5 raw20PatternJobs158=true := by decide +kernel
theorem raw20_pattern_checked_159 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3432
      raw20ChunkFace5 raw20PatternJobs159=true := by decide +kernel
theorem raw20_pattern_checked_160 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3432
      raw20ChunkFace5 raw20PatternJobs160=true := by decide +kernel
theorem raw20_pattern_checked_161 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3432
      raw20ChunkFace5 raw20PatternJobs161=true := by decide +kernel
theorem raw20_pattern_checked_162 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3432
      raw20ChunkFace5 raw20PatternJobs162=true := by decide +kernel
theorem raw20_pattern_checked_163 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3432
      raw20ChunkFace5 raw20PatternJobs163=true := by decide +kernel
theorem raw20_pattern_checked_164 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3432
      raw20ChunkFace5 raw20PatternJobs164=true := by decide +kernel
theorem raw20_pattern_checked_165 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3432
      raw20ChunkFace5 raw20PatternJobs165=true := by decide +kernel
theorem raw20_pattern_checked_166 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3432
      raw20ChunkFace5 raw20PatternJobs166=true := by decide +kernel
theorem raw20_pattern_checked_167 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3432
      raw20ChunkFace5 raw20PatternJobs167=true := by decide +kernel
theorem raw20_pattern_checked_168 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3432
      raw20ChunkFace5 raw20PatternJobs168=true := by decide +kernel
theorem raw20_pattern_checked_169 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3537
      raw20ChunkFace5 raw20PatternJobs169=true := by decide +kernel
theorem raw20_pattern_checked_170 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3537
      raw20ChunkFace5 raw20PatternJobs170=true := by decide +kernel
theorem raw20_pattern_checked_171 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3537
      raw20ChunkFace5 raw20PatternJobs171=true := by decide +kernel
theorem raw20_pattern_checked_172 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3537
      raw20ChunkFace5 raw20PatternJobs172=true := by decide +kernel
theorem raw20_pattern_checked_173 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3537
      raw20ChunkFace5 raw20PatternJobs173=true := by decide +kernel
theorem raw20_pattern_checked_174 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3537
      raw20ChunkFace5 raw20PatternJobs174=true := by decide +kernel
theorem raw20_pattern_checked_175 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3537
      raw20ChunkFace5 raw20PatternJobs175=true := by decide +kernel
theorem raw20_pattern_checked_176 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3537
      raw20ChunkFace5 raw20PatternJobs176=true := by decide +kernel
theorem raw20_pattern_checked_177 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3537
      raw20ChunkFace5 raw20PatternJobs177=true := by decide +kernel
theorem raw20_pattern_checked_178 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3537
      raw20ChunkFace5 raw20PatternJobs178=true := by decide +kernel
theorem raw20_pattern_checked_179 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3642
      raw20ChunkFace5 raw20PatternJobs179=true := by decide +kernel
theorem raw20_pattern_checked_180 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3642
      raw20ChunkFace5 raw20PatternJobs180=true := by decide +kernel
theorem raw20_pattern_checked_181 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3642
      raw20ChunkFace5 raw20PatternJobs181=true := by decide +kernel
theorem raw20_pattern_checked_182 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3642
      raw20ChunkFace5 raw20PatternJobs182=true := by decide +kernel
theorem raw20_pattern_checked_183 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3642
      raw20ChunkFace5 raw20PatternJobs183=true := by decide +kernel
theorem raw20_pattern_checked_184 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3642
      raw20ChunkFace5 raw20PatternJobs184=true := by decide +kernel
theorem raw20_pattern_checked_185 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3642
      raw20ChunkFace5 raw20PatternJobs185=true := by decide +kernel
theorem raw20_pattern_checked_186 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3642
      raw20ChunkFace5 raw20PatternJobs186=true := by decide +kernel
theorem raw20_pattern_checked_187 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3642
      raw20ChunkFace5 raw20PatternJobs187=true := by decide +kernel
theorem raw20_pattern_checked_188 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3936
      raw20ChunkFace5 raw20PatternJobs188=true := by decide +kernel
theorem raw20_pattern_checked_189 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3936
      raw20ChunkFace5 raw20PatternJobs189=true := by decide +kernel
theorem raw20_pattern_checked_190 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3936
      raw20ChunkFace5 raw20PatternJobs190=true := by decide +kernel
theorem raw20_pattern_checked_191 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3936
      raw20ChunkFace5 raw20PatternJobs191=true := by decide +kernel
theorem raw20_pattern_checked_192 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3936
      raw20ChunkFace5 raw20PatternJobs192=true := by decide +kernel
theorem raw20_pattern_checked_193 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3936
      raw20ChunkFace5 raw20PatternJobs193=true := by decide +kernel
theorem raw20_pattern_checked_194 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3936
      raw20ChunkFace5 raw20PatternJobs194=true := by decide +kernel
theorem raw20_pattern_checked_195 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3936
      raw20ChunkFace5 raw20PatternJobs195=true := by decide +kernel
theorem raw20_pattern_checked_196 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3936
      raw20ChunkFace5 raw20PatternJobs196=true := by decide +kernel
theorem raw20_pattern_checked_197 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3936
      raw20ChunkFace5 raw20PatternJobs197=true := by decide +kernel
theorem raw20_pattern_checked_198 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3936
      raw20ChunkFace5 raw20PatternJobs198=true := by decide +kernel
theorem raw20_pattern_checked_199 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3936
      raw20ChunkFace5 raw20PatternJobs199=true := by decide +kernel
theorem raw20_pattern_checked_200 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment3936
      raw20ChunkFace5 raw20PatternJobs200=true := by decide +kernel
theorem raw20_pattern_checked_201 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment4074
      raw20ChunkFace5 raw20PatternJobs201=true := by decide +kernel
theorem raw20_pattern_checked_202 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment4074
      raw20ChunkFace5 raw20PatternJobs202=true := by decide +kernel
theorem raw20_pattern_checked_203 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment4074
      raw20ChunkFace5 raw20PatternJobs203=true := by decide +kernel
theorem raw20_pattern_checked_204 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment4074
      raw20ChunkFace5 raw20PatternJobs204=true := by decide +kernel
theorem raw20_pattern_checked_205 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment4074
      raw20ChunkFace5 raw20PatternJobs205=true := by decide +kernel
theorem raw20_pattern_checked_206 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment4074
      raw20ChunkFace5 raw20PatternJobs206=true := by decide +kernel
theorem raw20_pattern_checked_207 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment4074
      raw20ChunkFace5 raw20PatternJobs207=true := by decide +kernel
theorem raw20_pattern_checked_208 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment4074
      raw20ChunkFace5 raw20PatternJobs208=true := by decide +kernel
theorem raw20_pattern_checked_209 :
    checkPatternJobs raw20EdgeValues raw20ChunkTargets raw20PooledWords raw20ChunkPrune
      raw20ChunkSupport6 raw20ChunkPlan6 raw20PatternAssignment4074
      raw20ChunkFace5 raw20PatternJobs209=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw20_chunk_evidence_4074 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode4074 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode4074 raw20_chunk_children_4074
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_201) (patternJobs_evidence raw20_pattern_checked_202)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_203) (patternJobs_evidence raw20_pattern_checked_204))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_205) (patternJobs_evidence raw20_pattern_checked_206)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_207) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_208) (patternJobs_evidence raw20_pattern_checked_209)))))
theorem raw20_chunk_evidence_4073 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode4073 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode4073 raw20_chunk_children_4073
  exact (refinementEvidence_singleton raw20_chunk_evidence_4074)
theorem raw20_chunk_evidence_3936 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode3936 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode3936 raw20_chunk_children_3936
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_188) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_189) (patternJobs_evidence raw20_pattern_checked_190))) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_191) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_192) (patternJobs_evidence raw20_pattern_checked_193)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_194) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_195) (patternJobs_evidence raw20_pattern_checked_196))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_197) (patternJobs_evidence raw20_pattern_checked_198)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_199) (patternJobs_evidence raw20_pattern_checked_200)))))
theorem raw20_chunk_evidence_3935 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3935 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode3935 raw20_chunk_children_3935
  exact (refinementEvidence_singleton raw20_chunk_evidence_3936)
theorem raw20_chunk_evidence_3642 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode3642 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode3642 raw20_chunk_children_3642
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_179) (patternJobs_evidence raw20_pattern_checked_180)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_181) (patternJobs_evidence raw20_pattern_checked_182))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_183) (patternJobs_evidence raw20_pattern_checked_184)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_185) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_186) (patternJobs_evidence raw20_pattern_checked_187)))))
theorem raw20_chunk_evidence_3641 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3641 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode3641 raw20_chunk_children_3641
  exact (refinementEvidence_singleton raw20_chunk_evidence_3642)
theorem raw20_chunk_evidence_3537 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode3537 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode3537 raw20_chunk_children_3537
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_169) (patternJobs_evidence raw20_pattern_checked_170)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_171) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_172) (patternJobs_evidence raw20_pattern_checked_173)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_174) (patternJobs_evidence raw20_pattern_checked_175)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_176) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_177) (patternJobs_evidence raw20_pattern_checked_178)))))
theorem raw20_chunk_evidence_3536 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3536 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode3536 raw20_chunk_children_3536
  exact (refinementEvidence_singleton raw20_chunk_evidence_3537)
theorem raw20_chunk_evidence_3432 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode3432 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode3432 raw20_chunk_children_3432
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_159) (patternJobs_evidence raw20_pattern_checked_160)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_161) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_162) (patternJobs_evidence raw20_pattern_checked_163)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_164) (patternJobs_evidence raw20_pattern_checked_165)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_166) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_167) (patternJobs_evidence raw20_pattern_checked_168)))))
theorem raw20_chunk_evidence_3431 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode3431 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode3431 raw20_chunk_children_3431
  exact (refinementEvidence_singleton raw20_chunk_evidence_3432)
theorem raw20_chunk_evidence_2970 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode2970 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode2970 raw20_chunk_children_2970
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_145) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_146) (patternJobs_evidence raw20_pattern_checked_147))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_148) (patternJobs_evidence raw20_pattern_checked_149)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_150) (patternJobs_evidence raw20_pattern_checked_151)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_152) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_153) (patternJobs_evidence raw20_pattern_checked_154))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_155) (patternJobs_evidence raw20_pattern_checked_156)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_157) (patternJobs_evidence raw20_pattern_checked_158)))))
theorem raw20_chunk_evidence_2969 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode2969 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode2969 raw20_chunk_children_2969
  exact (refinementEvidence_singleton raw20_chunk_evidence_2970)
theorem raw20_chunk_evidence_2968 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport3 raw20ChunkPlan3 raw20ChunkNode2968 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace3 raw20ChunkPlan4
    raw20ChunkNode2968 raw20_chunk_children_2968
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2969) (patternJobs_evidence raw20_pattern_checked_141)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_142) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_143) (refinementEvidence_singleton raw20_chunk_evidence_3431)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3536) (refinementEvidence_singleton raw20_chunk_evidence_3641)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_144) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3935) (refinementEvidence_singleton raw20_chunk_evidence_4073)))))
theorem raw20_chunk_evidence_2967 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2967 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace2 raw20ChunkPlan3
    raw20ChunkNode2967 raw20_chunk_children_2967
  exact (refinementEvidence_singleton raw20_chunk_evidence_2968)
theorem raw20_chunk_evidence_2966 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport1 raw20ChunkPlan1 raw20ChunkNode2966 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace1 raw20ChunkPlan2
    raw20ChunkNode2966 raw20_chunk_children_2966
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2967) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_128) (patternJobs_evidence raw20_pattern_checked_129))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_130) (patternJobs_evidence raw20_pattern_checked_131)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_132) (patternJobs_evidence raw20_pattern_checked_133)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_134) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_135) (patternJobs_evidence raw20_pattern_checked_136))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_137) (patternJobs_evidence raw20_pattern_checked_138)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_139) (patternJobs_evidence raw20_pattern_checked_140)))))
theorem raw20_chunk_evidence_1538 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode1538 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode1538 raw20_chunk_children_1538
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_119) (patternJobs_evidence raw20_pattern_checked_120)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_121) (patternJobs_evidence raw20_pattern_checked_122))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_123) (patternJobs_evidence raw20_pattern_checked_124)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_125) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_126) (patternJobs_evidence raw20_pattern_checked_127)))))
theorem raw20_chunk_evidence_1537 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode1537 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode1537 raw20_chunk_children_1537
  exact (refinementEvidence_singleton raw20_chunk_evidence_1538)
theorem raw20_chunk_evidence_1376 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode1376 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode1376 raw20_chunk_children_1376
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_104) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_105) (patternJobs_evidence raw20_pattern_checked_106))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_107) (patternJobs_evidence raw20_pattern_checked_108)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_109) (patternJobs_evidence raw20_pattern_checked_110)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_111) (patternJobs_evidence raw20_pattern_checked_112)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_113) (patternJobs_evidence raw20_pattern_checked_114))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_115) (patternJobs_evidence raw20_pattern_checked_116)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_117) (patternJobs_evidence raw20_pattern_checked_118)))))
theorem raw20_chunk_evidence_1375 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode1375 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode1375 raw20_chunk_children_1375
  exact (refinementEvidence_singleton raw20_chunk_evidence_1376)
theorem raw20_chunk_evidence_1245 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode1245 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode1245 raw20_chunk_children_1245
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_96) (patternJobs_evidence raw20_pattern_checked_97)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_98) (patternJobs_evidence raw20_pattern_checked_99))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_100) (patternJobs_evidence raw20_pattern_checked_101)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_102) (patternJobs_evidence raw20_pattern_checked_103))))
theorem raw20_chunk_evidence_1244 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode1244 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode1244 raw20_chunk_children_1244
  exact (refinementEvidence_singleton raw20_chunk_evidence_1245)
theorem raw20_chunk_evidence_1163 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode1163 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode1163 raw20_chunk_children_1163
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_88) (patternJobs_evidence raw20_pattern_checked_89)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_90) (patternJobs_evidence raw20_pattern_checked_91))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_92) (patternJobs_evidence raw20_pattern_checked_93)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_94) (patternJobs_evidence raw20_pattern_checked_95))))
theorem raw20_chunk_evidence_1162 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode1162 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode1162 raw20_chunk_children_1162
  exact (refinementEvidence_singleton raw20_chunk_evidence_1163)
theorem raw20_chunk_evidence_1061 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode1061 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode1061 raw20_chunk_children_1061
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_78) (patternJobs_evidence raw20_pattern_checked_79)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_80) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_81) (patternJobs_evidence raw20_pattern_checked_82)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_83) (patternJobs_evidence raw20_pattern_checked_84)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_85) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_86) (patternJobs_evidence raw20_pattern_checked_87)))))
theorem raw20_chunk_evidence_1060 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode1060 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode1060 raw20_chunk_children_1060
  exact (refinementEvidence_singleton raw20_chunk_evidence_1061)
theorem raw20_chunk_evidence_950 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode950 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode950 raw20_chunk_children_950
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_68) (patternJobs_evidence raw20_pattern_checked_69)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_70) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_71) (patternJobs_evidence raw20_pattern_checked_72)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_73) (patternJobs_evidence raw20_pattern_checked_74)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_75) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_76) (patternJobs_evidence raw20_pattern_checked_77)))))
theorem raw20_chunk_evidence_949 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode949 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode949 raw20_chunk_children_949
  exact (refinementEvidence_singleton raw20_chunk_evidence_950)
theorem raw20_chunk_evidence_833 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode833 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode833 raw20_chunk_children_833
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_57) (patternJobs_evidence raw20_pattern_checked_58)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_59) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_60) (patternJobs_evidence raw20_pattern_checked_61)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_62) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_63) (patternJobs_evidence raw20_pattern_checked_64))) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_65) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_66) (patternJobs_evidence raw20_pattern_checked_67)))))
theorem raw20_chunk_evidence_832 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode832 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode832 raw20_chunk_children_832
  exact (refinementEvidence_singleton raw20_chunk_evidence_833)
theorem raw20_chunk_evidence_343 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode343 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode343 raw20_chunk_children_343
  exact (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_50) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_51) (patternJobs_evidence raw20_pattern_checked_52))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_53) (patternJobs_evidence raw20_pattern_checked_54)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_55) (patternJobs_evidence raw20_pattern_checked_56))))
theorem raw20_chunk_evidence_342 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode342 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode342 raw20_chunk_children_342
  exact (refinementEvidence_singleton raw20_chunk_evidence_343)
theorem raw20_chunk_evidence_25 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport5 raw20ChunkPlan5 raw20ChunkNode25 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace5 raw20ChunkPlan6
    raw20ChunkNode25 raw20_chunk_children_25
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_27) (patternJobs_evidence raw20_pattern_checked_28)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_29) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_30) (patternJobs_evidence raw20_pattern_checked_31)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_32) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_33) (patternJobs_evidence raw20_pattern_checked_34))) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_35) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_36) (patternJobs_evidence raw20_pattern_checked_37))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_38) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_39) (patternJobs_evidence raw20_pattern_checked_40))) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_41) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_42) (patternJobs_evidence raw20_pattern_checked_43)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_44) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_45) (patternJobs_evidence raw20_pattern_checked_46))) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_47) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_48) (patternJobs_evidence raw20_pattern_checked_49))))))
theorem raw20_chunk_evidence_24 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport4 raw20ChunkPlan4 raw20ChunkNode24 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace4 raw20ChunkPlan5
    raw20ChunkNode24 raw20_chunk_children_24
  exact (refinementEvidence_singleton raw20_chunk_evidence_25)
theorem raw20_chunk_evidence_23 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport3 raw20ChunkPlan3 raw20ChunkNode23 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace3 raw20ChunkPlan4
    raw20ChunkNode23 raw20_chunk_children_23
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_24) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_23) (refinementEvidence_singleton raw20_chunk_evidence_342))) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_24) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_25) (refinementEvidence_singleton raw20_chunk_evidence_832)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_949) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1060) (refinementEvidence_singleton raw20_chunk_evidence_1162))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1244) (patternJobs_evidence raw20_pattern_checked_26)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1375) (refinementEvidence_singleton raw20_chunk_evidence_1537)))))
theorem raw20_chunk_evidence_2 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport2 raw20ChunkPlan2 raw20ChunkNode2 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace2 raw20ChunkPlan3
    raw20ChunkNode2 raw20_chunk_children_2
  exact (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_21) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_23) (patternJobs_evidence raw20_pattern_checked_22)))
theorem raw20_chunk_evidence_1 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport1 raw20ChunkPlan1 raw20ChunkNode1 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace1 raw20ChunkPlan2
    raw20ChunkNode1 raw20_chunk_children_1
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2) (patternJobs_evidence raw20_pattern_checked_1)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_2) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_3) (patternJobs_evidence raw20_pattern_checked_4)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_5) (patternJobs_evidence raw20_pattern_checked_6)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_7) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_8) (patternJobs_evidence raw20_pattern_checked_9))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_10) (patternJobs_evidence raw20_pattern_checked_11)) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_12) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_13) (patternJobs_evidence raw20_pattern_checked_14)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_15) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_16) (patternJobs_evidence raw20_pattern_checked_17))) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_18) (refinementEvidence_append (patternJobs_evidence raw20_pattern_checked_19) (patternJobs_evidence raw20_pattern_checked_20))))))
theorem raw20_chunk_evidence_0 :
    RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune
      raw20ChunkSupport0 raw20ChunkPlan0 raw20ChunkNode0 := by
  apply refinementEvidence_node _ _ _ _ raw20ChunkRefFace0 raw20ChunkPlan1
    raw20ChunkNode0 raw20_chunk_children_0
  exact (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2966) (patternJobs_evidence raw20_pattern_checked_0)))
theorem raw20_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch20.target.vertexCount rawPatch20.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw20ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert := raw20_chunk_evidence_0
  rw [←raw20_edge_values] at hcert
  exact rawPatch_transition_of_lengthEvidence avoid cover rawPatch20 rawPatch20_positive
    raw20FastNeighbors raw20FastOracle raw20CompactLengthOracle
    raw20_fast_neighbors_valid raw20_fast_oracle_valid raw20_compact_length_summary
    raw20ChunkTargets raw20ChunkSupport0 raw20ChunkPlan0 raw20ChunkNode0
    raw20_chunk_root_support raw20_chunk_root_eq raw20_chunk_plan_valid raw20_chunk_plan_faces hcert f

#print axioms raw20_chunked_transition
end FullTurnCertificate
