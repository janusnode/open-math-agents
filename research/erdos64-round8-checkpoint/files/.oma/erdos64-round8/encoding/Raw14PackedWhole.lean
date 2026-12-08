import Raw14FastInputs
import Raw14CompactLengthInputs
import PackedHybrid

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

def raw14PooledWords : List (List ℕ) := [[0x1fe23466d77ad,0xff3e268830983164cda6ff597367,0xff3e268830983164cf0dae997367,0xff3e268830983164cf0f3e997367,0x1fe1c760c593368d7d51a1932e6cfa20c2,0x1fe1c760c593368d7d79c7932e6cfa20c2,0x1fe1c760c593368d7d79f13e851a54ea42,0x1fe1c760c593368d7d79f1932e6cfa20c2,0x1fe1c760c593368d7d79f19b2e4c78a54b,0x1fe1c760c593369bfd51a1932e6cfa20c2,0x1fe1c760c593369bfd79c7932e6cfa20c2,0x1fe1c760c593369bfd79cf9b2e4c78a54b,0x1fe1c760c593369bfd79f13e851a54ea42,0x1fe1c760c593369bfd79f1932e6cfa20c2,0x1fe1c760c593369bfd79f19b2e4c78a54b,0xff3e268830983164cda6ff5e7367],[0x1fe1c760c5933c36ba75ed3e851a54ea42,0x1fe1c760c5933c3cfa75ed3e851a54ea42,0x1fe1c760c664dab5abd8b36ba51a54ea42,0x1fe1c760c664dab5abd8b36ba75a54ea42,0xff3e253a90983164cda6ff5e68d2,0x1fe1c760c593368d7d51a13f2e4c78a54b,0x1fe1c760c593368d7d51a1df2e4c78a54b,0x1fe1c760c593368d7d64cb3e851a54ea42,0x1fe1c760c593368d7d79a13f2e4c78a54b,0x1fe1c760c593368d7d79f1df2e4c78a54b,0x1fe1c760c593369bf2e4f13e851a54ea42,0x1fe1c760c593369bf2e6f13e851a54ea42,0x1fe1c760c593369bf76dd9af2e4c78a54b,0x1fe1c760c593369bfd51a13f2e4c78a54b,0x1fe1c760c593369bfd51a1df2e4c78a54b,0x1fe1c760c593369bfd64cb3e851a54ea42],[0x1fe1c760c593369bfd66cb3e851a54ea42,0x1fe1c760c593369bfd79a13f2e4c78a54b,0x1fe1c760c593369bfd79f1df2e4c78a54b,0x1fe1c760c5933c36ba75c7932e6cfa20c2,0x1fe1c760c5933c36ba75ed9b2e4c78a54b,0x1fe1c760c5933c3cfa75c7932e6cfa20c2,0x1fe1c760c5933c3cfa75ed9b2e4c78a54b,0x1fe1c760c594389a756bc7932e6cfa20c2,0x1fe1c760c594389a756bcf9b2e4c78a54b,0x1fe1c760c664d9d3e851f4d5b3770e60c2,0x1fe1c760c664d9d3e879f4d5b3770e60c2,0x1fe1c760c664dab5abd8b36b2e4c78a54b,0x1fe1c760c664dab5abd8b36ba64c78a54b,0x1fe1c760c664dab5abd8b36ba75912654b,0x1fe1c7610a0b970ddb3569bf2e4c78a54b,0xff3e262952d83164cda6ff5e7263],[0xff3e268830983164cda6ff5e7c67,0xff3e268830983164cf0dae9d7367,0x1fe1c760c5933c36acd8af5b2e4c78a54b,0x1fe1c760c5933c36ba75cf9b2e4c78a54b,0x1fe1c760c5933c36ba75ed932e6cfa20c2,0x1fe1c760c5933c36ba75eddf2e4c78a54b,0x1fe1c760c5933c3cfa75cf9b2e4c78a54b,0x1fe1c760c5933c3cfa75ed932e6cfa20c2,0x1fe1c760c5933c3cfa75eddf2e4c78a54b,0x1fe1c760c664dab5abd8b36ba66cfa20c2,0x1fe1c760c664dab5abd8b36ba75ed4ea42,0x1fe1c7610a0b970ddb3569bfd64c78a54b,0x1fe1c7610a0b970ddb3569bfd79912654b,0x1fe1c762c99e1e7d3af6a74a8d09f3a6cc,0x1fe1c764cda35f5931e295264478d16243,0x1fe1c764cf0f3cb931e295264478d16243],[0x1fe1c766d1ab66ee1cc185529d2ebd39e1,0x1fe1c768d7d79911e34589a756bd9b776f,0x1fe1d760c593368d5b3770e60c2a94e979f5bf76dd9af5698916347912654b,0x1fe1d760c593368d5b3770e60e8cf9ba73c36acd8af5aacd9d3e851a54ea42,0x1fe1d760c664d9d3e851a5e7d3568cd94389163479126562c7932e6cfa20c2,0xff3e253a90983164cda35f5e68d2,0xff3e253a90983164cf0dae9d68d2,0xff3e268830983164cf0f3e9d7367,0x1fe1c760c593368d7d51a13fb64c78a54b,0x1fe1c760c593368d7d51a13fb66cfa20c2,0x1fe1c760c593368d7d51a1dfb64c78a54b,0x1fe1c760c593368d7d51a1dfb66cfa20c2,0x1fe1c760c593368d7d51a5dfb64c78a54b,0x1fe1c760c593368d7d64c7de851a54ea42,0x1fe1c760c593368d7d64cbde851a54ea42,0x1fe1c760c593368d7d79911e851a54ea42],[0x1fe1c760c593368d7d79a13fb64c78a54b,0x1fe1c760c593368d7d79a13fb66cfa20c2,0x1fe1c760c593368d7d79a147b64c78a54b,0x1fe1c760c593368d7d79a546864c78a54b,0x1fe1c760c593368d7d79a547b64c78a54b,0x1fe1c760c593368d7d79c792851a54ea42,0x1fe1c760c593368d7d79cb92851a54ea42,0x1fe1c760c593368d7d79f146864c78a54b,0x1fe1c760c593368d7d79f1de851a54ea42,0x1fe1c760c593368d7d79f1dfb64c78a54b,0x1fe1c760c593368d7d79f1dfb66cfa20c2,0x1fe1c760c593369bf2e4c7de851a54ea42,0x1fe1c760c593369bf2e4f1de851a54ea42,0x1fe1c760c593369bf2e6f1de851a54ea42,0x1fe1c760c593369bf76dd9ae851a54ea42,0x1fe1c760c593369bf76dd9afb64c78a54b],[0x1fe1c760c593369bf76dd9afb66cfa20c2,0x1fe1c760c593369bfd51a13fb64c78a54b,0x1fe1c760c593369bfd51a13fb66cfa20c2,0x1fe1c760c593369bfd51a1dfb64c78a54b,0x1fe1c760c593369bfd51a1dfb66cfa20c2,0x1fe1c760c593369bfd51a5dfb64c78a54b,0x1fe1c760c593369bfd64c7de851a54ea42,0x1fe1c760c593369bfd64cbde851a54ea42,0x1fe1c760c593369bfd66cb92851a54ea42,0x1fe1c760c593369bfd66cbde851a54ea42,0x1fe1c760c593369bfd79911e851a54ea42,0x1fe1c760c593369bfd79a13fb64c78a54b,0x1fe1c760c593369bfd79a13fb66cfa20c2,0x1fe1c760c593369bfd79a147b64c78a54b,0x1fe1c760c593369bfd79a546864c78a54b,0x1fe1c760c593369bfd79a547b64c78a54b],[0x1fe1c760c593369bfd79c792851a54ea42,0x1fe1c760c593369bfd79cb92851a54ea42,0x1fe1c760c593369bfd79f146864c78a54b,0x1fe1c760c593369bfd79f1de851a54ea42,0x1fe1c760c593369bfd79f1dfb64c78a54b,0x1fe1c760c593369bfd79f1dfb66cfa20c2,0x1fe1c760c5933c36b2e4c7de851a54ea42,0x1fe1c760c5933c36ba64c7de851a54ea42,0x1fe1c760c5933c36ba75911e851a54ea42,0x1fe1c760c5933c36ba75edde851a54ea42,0x1fe1c760c5933c3cf2e4c7de851a54ea42,0x1fe1c760c5933c3cfa64c7de851a54ea42,0x1fe1c760c5933c3cfa75911e851a54ea42,0x1fe1c760c5933c3cfa75edde851a54ea42,0x1fe1c760c664dab5abd8b36ba75ed2654b,0x1fe1c760c664dab5abd8b36ba75ed8a54b],[0x1fe1c7610a0b970ddb35f5e7c77c78a54b,0x1fe1c762c99b46bebcf8a74a8d09f3a6cc,0x1fe1c762c99b4dfebcf8a74a8d09f3a6cc,0x1fe1c766d37faf3427ce9b56b57b166d61,0x1fe1c768d5b3770e60c2a94e951f1e7d6f,0x1fe1c79b3a7d0a3dbaf4e786d59b15eb55,0x1fe1d760c594389163479126562c7932e6cfa20b970ddb35f5e7c51a54ea42,0xff3e233c36ba75a34a9d484c18b2,0xff3e24e9f428f9f4d5a3364c664d,0xff3e253a90983164cf0f3e9d68d2,0xff3e262952d83164cda35f5e7263,0xff3e262952d83164cda6ff5e7c63,0xff3e262952d83164cf0dae9d7263,0xff3e267cd97279f4d5b3770e60e8,0xff3e267cd97c79f4d5b3770e60e8,0x1fe1c760c5933c36acd8af5bc64c78a54b],[0x1fe1c760c5933c36acd8af5bc66cfa20c2,0x1fe1c760c5933c36ba51a5dfc64c78a54b,0x1fe1c760c5933c36ba75a147c64c78a54b,0x1fe1c760c5933c36ba75a546864c78a54b,0x1fe1c760c5933c36ba75a547c64c78a54b,0x1fe1c760c5933c36ba75ed46864c78a54b,0x1fe1c760c5933c36ba75eddfc64c78a54b,0x1fe1c760c5933c36ba75eddfc66cfa20c2,0x1fe1c760c5933c3cfa51a5dfc64c78a54b,0x1fe1c760c5933c3cfa75a147c64c78a54b,0x1fe1c760c5933c3cfa75a546864c78a54b,0x1fe1c760c5933c3cfa75a547c64c78a54b,0x1fe1c760c5933c3cfa75ed46864c78a54b,0x1fe1c760c5933c3cfa75eddfc64c78a54b,0x1fe1c760c5933c3cfa75eddfc66cfa20c2,0x1fe1c760c664dab5abd8b36ba75ece60c2],[0x1fe1c760c664dab5abd8b36ba75eda20c2,0x1fe1c760c664dab5bc79f4d5b3770e60c2,0x1fe1c7610a0b970ddb3569bfd79f12654b,0x1fe1c7610a0b970ddb3569bfd79f18a54b,0x1fe1c7610a0b970ddb35f5e7c47912654b,0x1fe1c7610aa53a5af5698916347912654b,0x1fe1c762c99b46bebcf8ef4a8d09f3a6cc,0x1fe1c762c99b4dfebcf8ef4a8d09f3a6cc,0x1fe1c762c99e1b5d3af6ef4a8d09f3a6cc,0x1fe1c762c99e1e7d3af6ef4a8d09f3a6cc,0x1fe1c764cda35f5e7c6295264478d16243,0x1fe1c764cf0f3e9931e295264478d16243,0x1fe1c766d1ab66ee1cc1d19fbf6ebd2d61,0x1fe1c766d1ab66ee1cc1d19fbf6ebd39e1,0x1fe1d760c593368d5b3770e60e8edd7a73c36acd8af5aacd9d3e851a54ea42,0x1fe1d760c5933c36acd8af5aacd9d3e851a54ea4282e5c376cd7d79f12654b],[0x1fe1d760c664dab5abd8b36b0f3e9d7b3970ddb3568cd9438916347912654b,0x1fe1d760c664dab5abd8b36b0f3e9d7b6bd9b776f68cd9438916347912654b,0x1fe1d760c664dab5abd8b36b0f3e9d7b77f1e7d3568cd9438916347912654b,0x1fe1d760c664dab5abd8b36b0f3e9d7b77f1e7d6f68cd9438916347912654b,0x1fe1d760c664dab5abd8b36ba75edaf56989163479126562c7932e6cfa20c2,0x1fe1d760c664dab5abd8b36ba75eddfc79f4d5b3770e60e8cf9b2e4c78a54b,0x1fe1d760c664dab5abd8b36ba75eddfc79f5bf76dd9af5698916347912654b,0x1fe1d760c664dab5bc79f5bf76dd9af56989163479126562c7932e6cfa20c2,0x1fe1d7610aa53a54684f9d36631650e2458d1fc79f5bda33c3cfa75912654b,0xff3e23368d7d79a34a9d484c18b2,0xff3e23369bfd79a34a9d484c18b2,0xff3e24ac58fc79f4d5a3364c584b,0xff3e24e9f43c79f4d5a3364c664d,0xff3e253a90983164cda6ff5e7c52,0xff3e254a74bc79f4d5a3364c5842,0xff3e262952d83164cda35f5e7c63],[0xff3e262952d83164cf0f3e9d7263,0xff3e267cddfc79f4d5b3770e60e8,0x3fcf8d9b2e4efe3cfa6ad9bb87307467]]
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14PatternAssignment0 : Fin 12 → Option (Fin 51) := packedAssignment 0xfffffffffffffe40c4
def raw14PatternAssignment1 : Fin 12 → Option (Fin 51) := packedAssignment 0xfffffffffffffe40c4
def raw14PatternAssignment2 : Fin 12 → Option (Fin 51) := packedAssignment 0xfffffffffffffe40c4
def raw14PatternAssignment3 : Fin 12 → Option (Fin 51) := packedAssignment 0xfffffffffffffe40c4
def raw14PatternAssignment1050 : Fin 12 → Option (Fin 51) := packedAssignment 0x17fffffffffffe40c4
def raw14PatternAssignment1051 : Fin 12 → Option (Fin 51) := packedAssignment 0x17fffffffffffe40c4
def raw14PatternAssignment1052 : Fin 12 → Option (Fin 51) := packedAssignment 0x17fffffffffffe40c4
def raw14PatternJobs0 : List (ℕ×List ℕ) := [(564,[176,159])]
def raw14PatternJobs1 : List (ℕ×List ℕ) := [(481,[0,162,0,45]),(484,[0,184,0,45,0,124,0,120]),(547,[0,60,0,60,0,106,0,106]),(562,[0,60,0,126])]
def raw14PatternJobs2 : List (ℕ×List ℕ) := [(403,[0,167,165,0,18,18,0,152,0,145]),(404,[0,130,0,18]),(406,[0,115,94,0,115,94,0,112,0,112,0,113,0,113,0,104,0,104,0,103,0,103,0,105,0,105,0,1,0,1,0,102,0,102,0,91,0,91,0,93,0,93,0,92,0,92]),(407,[0,12,0,12,0,31,0,31,0,32,0,32,0,27,0,27,0,26,0,26])]
def raw14PatternJobs3 : List (ℕ×List ℕ) := [(469,[0,132,0,132,0,114,0,114,0,153,0,146]),(470,[0,66,0,66,0,110,0,110]),(472,[0,12,0,12,0,12,0,12,0,31,0,31,0,32,0,32,0,27,0,27,0,26,0,26]),(475,[0,189,0,135])]
def raw14PatternJobs4 : List (ℕ×List ℕ) := [(478,[0,137,0,70,0,1,0,1,0,137,0,70]),(481,[0,130,0,19]),(484,[0,64,0,19,0,155,0,148]),(485,[0,64,0,19,0,154,0,147])]
def raw14PatternJobs5 : List (ℕ×List ℕ) := [(535,[0,17,0,16,0,107,0,107,0,108,0,108,0,33,0,33,0,33,0,33,0,17,0,16]),(536,[0,17,0,16,0,97,0,97,0,98,0,98,0,29,0,29,0,29,0,29]),(541,[0,20,0,20,0,20,0,20,0,3,0,2]),(547,[0,133,0,66,0,111,0,111])]
def raw14PatternJobs6 : List (ℕ×List ℕ) := [(550,[0,131,0,131,0,109,0,109,0,156,0,149]),(556,[0,20,0,186]),(562,[0,61,0,58]),(563,[0,61,0,58])]
def raw14PatternJobs7 : List (ℕ×List ℕ) := [(613,[0,125,0,121,0,99,0,99,0,122,0,118,0,100,0,100,0,30,0,30,0,9,0,9,0,3,0,2,0,123,0,119,0,30,0,30,0,9,0,9,0,9,0,9]),(628,[0,169,0,168,0,101,0,101])]
def raw14PatternJobs8 : List (ℕ×List ℕ) := [(0,[0,179,177,0,182,180,0,183]),(325,[0,116,95,0,116,95]),(326,[0,63,39,0,43,39]),(328,[0,117,96,0,117,96])]
def raw14PatternJobs9 : List (ℕ×List ℕ) := [(329,[0,63,40,0,43,40]),(391,[0,34,28,0,34,28]),(392,[0,13,0,13]),(394,[0,67,40,0,57,40])]
def raw14PatternJobs10 : List (ℕ×List ℕ) := [(395,[0,67,0,57]),(397,[0,3,3,0,2,2]),(398,[0,3,0,2]),(400,[0,3,3,0,2,2])]
def raw14PatternJobs11 : List (ℕ×List ℕ) := [(401,[0,48,0,48]),(403,[0,171,39,0,44,39]),(404,[0,163,0,44]),(406,[0,34,28,0,34,28])]
def raw14PatternJobs12 : List (ℕ×List ℕ) := [(407,[0,14,0,14]),(457,[0,14,0,14]),(458,[0,54,0,51]),(460,[0,54,0,51])]
def raw14PatternJobs13 : List (ℕ×List ℕ) := [(463,[0,71,0,49]),(464,[0,71,0,49]),(466,[0,48,0,48]),(469,[0,13,0,13])]
def raw14PatternJobs14 : List (ℕ×List ℕ) := [(470,[0,10,0,10]),(472,[0,14,0,14]),(473,[0,11,0,11]),(475,[0,139,0,139])]
def raw14PatternJobs15 : List (ℕ×List ℕ) := [(478,[0,192,0,140]),(479,[0,15,0,15]),(481,[0,37,0,35]),(484,[0,13,0,13])]
def raw14PatternJobs16 : List (ℕ×List ℕ) := [(485,[0,37,0,35]),(523,[0,11,0,11]),(524,[0,174,0,160]),(529,[0,15,0,15])]
def raw14PatternJobs17 : List (ℕ×List ℕ) := [(530,[0,1,0,1]),(535,[0,38,0,36]),(536,[0,38,0,36]),(538,[0,11,0,11])]
def raw14PatternJobs18 : List (ℕ×List ℕ) := [(541,[0,47,0,47]),(544,[0,15,0,15]),(547,[0,10,0,10]),(550,[0,55,0,52])]
def raw14PatternJobs19 : List (ℕ×List ℕ) := [(551,[0,55,0,52]),(556,[0,47,0,47]),(557,[0,1,0,1]),(562,[0,10,0,10])]
def raw14PatternJobs20 : List (ℕ×List ℕ) := [(563,[0,59,0,127]),(601,[0,173,0,172]),(602,[0,46,0,46]),(607,[0,1,0,1])]
def raw14PatternJobs21 : List (ℕ×List ℕ) := [(613,[0,56,0,53,0,50]),(616,[0,56,0,53,0,50]),(622,[0,1,0,1]),(628,[0,59,0,59])]
def raw14PatternJobs22 : List (ℕ×List ℕ) := [(629,[0,46,0,46]),(679,[0,158,0,151,0,144]),(694,[0,157,0,150,0,143])]
def raw14PatternJobs23 : List (ℕ×List ℕ) := [(481,[175,45]),(484,[164,45,124,120]),(547,[65,65,79,79]),(562,[65,126])]
def raw14PatternJobs24 : List (ℕ×List ℕ) := [(403,[166,18]),(404,[129,18]),(406,[88,88,85,85,86,86,78,78,77,77]),(407,[6,6,23,23])]
def raw14PatternJobs25 : List (ℕ×List ℕ) := [(469,[134,134,87,87]),(470,[68,68,83,83]),(472,[6,6,6,6,23,23]),(475,[190,135])]
def raw14PatternJobs26 : List (ℕ×List ℕ) := [(478,[188,70]),(481,[129,19]),(484,[64,19]),(485,[42,42])]
def raw14PatternJobs27 : List (ℕ×List ℕ) := [(535,[17,16,80,80,81,81,24,24,24,24]),(536,[17,16,72,72,73,73,21,21,21,21]),(541,[136,69,69,69,3,2]),(547,[133,68,84,84])]
def raw14PatternJobs28 : List (ℕ×List ℕ) := [(550,[42,42,82,82]),(556,[136,185]),(562,[61,58]),(563,[41,41])]
def raw14PatternJobs29 : List (ℕ×List ℕ) := [(613,[125,121,74,74,122,118,75,75,22,22,4,4,3,2,123,119,22,22,4,4,4,4]),(628,[41,41,76,76])]
def raw14PatternJobs30 : List (ℕ×List ℕ) := [(0,[178,181,161]),(325,[89,89]),(326,[128,43]),(328,[90,90])]
def raw14PatternJobs31 : List (ℕ×List ℕ) := [(329,[63,43]),(391,[25,25]),(392,[7,7]),(394,[67,57])]
def raw14PatternJobs32 : List (ℕ×List ℕ) := [(397,[194,2]),(398,[3,2]),(400,[193,2]),(403,[128,44])]
def raw14PatternJobs33 : List (ℕ×List ℕ) := [(404,[170,44]),(406,[25,25]),(407,[8,8]),(457,[8,8])]
def raw14PatternJobs34 : List (ℕ×List ℕ) := [(458,[54,51]),(463,[142,49]),(464,[71,49]),(469,[7,7])]
def raw14PatternJobs35 : List (ℕ×List ℕ) := [(470,[5,5]),(472,[8,8]),(475,[187,191]),(478,[142,140])]
def raw14PatternJobs36 : List (ℕ×List ℕ) := [(481,[37,35]),(484,[7,7]),(485,[37,35]),(535,[38,36])]
def raw14PatternJobs37 : List (ℕ×List ℕ) := [(536,[38,36]),(541,[141,138]),(547,[5,5]),(550,[55,52])]
def raw14PatternJobs38 : List (ℕ×List ℕ) := [(556,[141,138]),(562,[5,5]),(563,[62,127]),(613,[56,53,50])]
def raw14PatternJobs39 : List (ℕ×List ℕ) := [(628,[62,62])]
def raw14ChunkNode1052 : AssignmentTree 51 := .node raw14PatternAssignment1052 ((((raw14PatternJobs30.map (patternJobTree raw14PatternAssignment1052 raw14ChunkFace3))++(raw14PatternJobs31.map (patternJobTree raw14PatternAssignment1052 raw14ChunkFace3)))++((raw14PatternJobs32.map (patternJobTree raw14PatternAssignment1052 raw14ChunkFace3))++((raw14PatternJobs33.map (patternJobTree raw14PatternAssignment1052 raw14ChunkFace3))++(raw14PatternJobs34.map (patternJobTree raw14PatternAssignment1052 raw14ChunkFace3)))))++(((raw14PatternJobs35.map (patternJobTree raw14PatternAssignment1052 raw14ChunkFace3))++(raw14PatternJobs36.map (patternJobTree raw14PatternAssignment1052 raw14ChunkFace3)))++((raw14PatternJobs37.map (patternJobTree raw14PatternAssignment1052 raw14ChunkFace3))++((raw14PatternJobs38.map (patternJobTree raw14PatternAssignment1052 raw14ChunkFace3))++(raw14PatternJobs39.map (patternJobTree raw14PatternAssignment1052 raw14ChunkFace3))))))
def raw14ChunkNode1051 : AssignmentTree 51 := .node raw14PatternAssignment1051 (([raw14ChunkNode1052]++((raw14PatternJobs24.map (patternJobTree raw14PatternAssignment1051 raw14ChunkFace2))++(raw14PatternJobs25.map (patternJobTree raw14PatternAssignment1051 raw14ChunkFace2))))++(((raw14PatternJobs26.map (patternJobTree raw14PatternAssignment1051 raw14ChunkFace2))++(raw14PatternJobs27.map (patternJobTree raw14PatternAssignment1051 raw14ChunkFace2)))++((raw14PatternJobs28.map (patternJobTree raw14PatternAssignment1051 raw14ChunkFace2))++(raw14PatternJobs29.map (patternJobTree raw14PatternAssignment1051 raw14ChunkFace2)))))
def raw14ChunkNode1050 : AssignmentTree 51 := .node raw14PatternAssignment1050 ([raw14ChunkNode1051]++(raw14PatternJobs23.map (patternJobTree raw14PatternAssignment1050 raw14ChunkFace1)))
def raw14ChunkNode3 : AssignmentTree 51 := .node raw14PatternAssignment3 ((((raw14PatternJobs8.map (patternJobTree raw14PatternAssignment3 raw14ChunkFace3))++((raw14PatternJobs9.map (patternJobTree raw14PatternAssignment3 raw14ChunkFace3))++(raw14PatternJobs10.map (patternJobTree raw14PatternAssignment3 raw14ChunkFace3))))++(((raw14PatternJobs11.map (patternJobTree raw14PatternAssignment3 raw14ChunkFace3))++(raw14PatternJobs12.map (patternJobTree raw14PatternAssignment3 raw14ChunkFace3)))++((raw14PatternJobs13.map (patternJobTree raw14PatternAssignment3 raw14ChunkFace3))++(raw14PatternJobs14.map (patternJobTree raw14PatternAssignment3 raw14ChunkFace3)))))++((((raw14PatternJobs15.map (patternJobTree raw14PatternAssignment3 raw14ChunkFace3))++(raw14PatternJobs16.map (patternJobTree raw14PatternAssignment3 raw14ChunkFace3)))++((raw14PatternJobs17.map (patternJobTree raw14PatternAssignment3 raw14ChunkFace3))++(raw14PatternJobs18.map (patternJobTree raw14PatternAssignment3 raw14ChunkFace3))))++(((raw14PatternJobs19.map (patternJobTree raw14PatternAssignment3 raw14ChunkFace3))++(raw14PatternJobs20.map (patternJobTree raw14PatternAssignment3 raw14ChunkFace3)))++((raw14PatternJobs21.map (patternJobTree raw14PatternAssignment3 raw14ChunkFace3))++(raw14PatternJobs22.map (patternJobTree raw14PatternAssignment3 raw14ChunkFace3))))))
def raw14ChunkNode2 : AssignmentTree 51 := .node raw14PatternAssignment2 (([raw14ChunkNode3]++((raw14PatternJobs2.map (patternJobTree raw14PatternAssignment2 raw14ChunkFace2))++(raw14PatternJobs3.map (patternJobTree raw14PatternAssignment2 raw14ChunkFace2))))++(((raw14PatternJobs4.map (patternJobTree raw14PatternAssignment2 raw14ChunkFace2))++(raw14PatternJobs5.map (patternJobTree raw14PatternAssignment2 raw14ChunkFace2)))++((raw14PatternJobs6.map (patternJobTree raw14PatternAssignment2 raw14ChunkFace2))++(raw14PatternJobs7.map (patternJobTree raw14PatternAssignment2 raw14ChunkFace2)))))
def raw14ChunkNode1 : AssignmentTree 51 := .node raw14PatternAssignment1 ([raw14ChunkNode2]++(raw14PatternJobs1.map (patternJobTree raw14PatternAssignment1 raw14ChunkFace1)))
def raw14ChunkNode0 : AssignmentTree 51 := .node raw14PatternAssignment0 ([raw14ChunkNode1]++([raw14ChunkNode1050]++(raw14PatternJobs0.map (patternJobTree raw14PatternAssignment0 raw14ChunkFace0))))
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
theorem raw14_chunk_children_0 :
    checkRefinementChildren raw14ChunkPrune raw14ChunkSupport0 raw14ChunkNode0.assignment
      raw14ChunkRefFace0 (candidatePatterns raw14ChunkRefFace0.face raw14ChunkNode0.assignment)
      raw14ChunkNode0.children=true := by decide +kernel
theorem raw14_chunk_children_1 :
    checkRefinementChildren raw14ChunkPrune raw14ChunkSupport1 raw14ChunkNode1.assignment
      raw14ChunkRefFace1 (candidatePatterns raw14ChunkRefFace1.face raw14ChunkNode1.assignment)
      raw14ChunkNode1.children=true := by decide +kernel
theorem raw14_chunk_children_2 :
    checkRefinementChildren raw14ChunkPrune raw14ChunkSupport2 raw14ChunkNode2.assignment
      raw14ChunkRefFace2 (candidatePatterns raw14ChunkRefFace2.face raw14ChunkNode2.assignment)
      raw14ChunkNode2.children=true := by decide +kernel
theorem raw14_chunk_children_3 :
    checkRefinementChildren raw14ChunkPrune raw14ChunkSupport3 raw14ChunkNode3.assignment
      raw14ChunkRefFace3 (candidatePatterns raw14ChunkRefFace3.face raw14ChunkNode3.assignment)
      raw14ChunkNode3.children=true := by decide +kernel
theorem raw14_chunk_children_1050 :
    checkRefinementChildren raw14ChunkPrune raw14ChunkSupport1 raw14ChunkNode1050.assignment
      raw14ChunkRefFace1 (candidatePatterns raw14ChunkRefFace1.face raw14ChunkNode1050.assignment)
      raw14ChunkNode1050.children=true := by decide +kernel
theorem raw14_chunk_children_1051 :
    checkRefinementChildren raw14ChunkPrune raw14ChunkSupport2 raw14ChunkNode1051.assignment
      raw14ChunkRefFace2 (candidatePatterns raw14ChunkRefFace2.face raw14ChunkNode1051.assignment)
      raw14ChunkNode1051.children=true := by decide +kernel
theorem raw14_chunk_children_1052 :
    checkRefinementChildren raw14ChunkPrune raw14ChunkSupport3 raw14ChunkNode1052.assignment
      raw14ChunkRefFace3 (candidatePatterns raw14ChunkRefFace3.face raw14ChunkNode1052.assignment)
      raw14ChunkNode1052.children=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw14_pattern_checked_0 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport1 raw14ChunkPlan1 raw14PatternAssignment0
      raw14ChunkFace0 raw14PatternJobs0=true := by decide +kernel
theorem raw14_pattern_checked_1 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14PatternAssignment1
      raw14ChunkFace1 raw14PatternJobs1=true := by decide +kernel
theorem raw14_pattern_checked_2 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14PatternAssignment2
      raw14ChunkFace2 raw14PatternJobs2=true := by decide +kernel
theorem raw14_pattern_checked_3 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14PatternAssignment2
      raw14ChunkFace2 raw14PatternJobs3=true := by decide +kernel
theorem raw14_pattern_checked_4 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14PatternAssignment2
      raw14ChunkFace2 raw14PatternJobs4=true := by decide +kernel
theorem raw14_pattern_checked_5 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14PatternAssignment2
      raw14ChunkFace2 raw14PatternJobs5=true := by decide +kernel
theorem raw14_pattern_checked_6 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14PatternAssignment2
      raw14ChunkFace2 raw14PatternJobs6=true := by decide +kernel
theorem raw14_pattern_checked_7 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14PatternAssignment2
      raw14ChunkFace2 raw14PatternJobs7=true := by decide +kernel
theorem raw14_pattern_checked_8 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment3
      raw14ChunkFace3 raw14PatternJobs8=true := by decide +kernel
theorem raw14_pattern_checked_9 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment3
      raw14ChunkFace3 raw14PatternJobs9=true := by decide +kernel
theorem raw14_pattern_checked_10 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment3
      raw14ChunkFace3 raw14PatternJobs10=true := by decide +kernel
theorem raw14_pattern_checked_11 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment3
      raw14ChunkFace3 raw14PatternJobs11=true := by decide +kernel
theorem raw14_pattern_checked_12 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment3
      raw14ChunkFace3 raw14PatternJobs12=true := by decide +kernel
theorem raw14_pattern_checked_13 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment3
      raw14ChunkFace3 raw14PatternJobs13=true := by decide +kernel
theorem raw14_pattern_checked_14 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment3
      raw14ChunkFace3 raw14PatternJobs14=true := by decide +kernel
theorem raw14_pattern_checked_15 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment3
      raw14ChunkFace3 raw14PatternJobs15=true := by decide +kernel
theorem raw14_pattern_checked_16 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment3
      raw14ChunkFace3 raw14PatternJobs16=true := by decide +kernel
theorem raw14_pattern_checked_17 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment3
      raw14ChunkFace3 raw14PatternJobs17=true := by decide +kernel
theorem raw14_pattern_checked_18 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment3
      raw14ChunkFace3 raw14PatternJobs18=true := by decide +kernel
theorem raw14_pattern_checked_19 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment3
      raw14ChunkFace3 raw14PatternJobs19=true := by decide +kernel
theorem raw14_pattern_checked_20 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment3
      raw14ChunkFace3 raw14PatternJobs20=true := by decide +kernel
theorem raw14_pattern_checked_21 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment3
      raw14ChunkFace3 raw14PatternJobs21=true := by decide +kernel
theorem raw14_pattern_checked_22 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment3
      raw14ChunkFace3 raw14PatternJobs22=true := by decide +kernel
theorem raw14_pattern_checked_23 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14PatternAssignment1050
      raw14ChunkFace1 raw14PatternJobs23=true := by decide +kernel
theorem raw14_pattern_checked_24 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14PatternAssignment1051
      raw14ChunkFace2 raw14PatternJobs24=true := by decide +kernel
theorem raw14_pattern_checked_25 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14PatternAssignment1051
      raw14ChunkFace2 raw14PatternJobs25=true := by decide +kernel
theorem raw14_pattern_checked_26 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14PatternAssignment1051
      raw14ChunkFace2 raw14PatternJobs26=true := by decide +kernel
theorem raw14_pattern_checked_27 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14PatternAssignment1051
      raw14ChunkFace2 raw14PatternJobs27=true := by decide +kernel
theorem raw14_pattern_checked_28 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14PatternAssignment1051
      raw14ChunkFace2 raw14PatternJobs28=true := by decide +kernel
theorem raw14_pattern_checked_29 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14PatternAssignment1051
      raw14ChunkFace2 raw14PatternJobs29=true := by decide +kernel
theorem raw14_pattern_checked_30 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment1052
      raw14ChunkFace3 raw14PatternJobs30=true := by decide +kernel
theorem raw14_pattern_checked_31 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment1052
      raw14ChunkFace3 raw14PatternJobs31=true := by decide +kernel
theorem raw14_pattern_checked_32 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment1052
      raw14ChunkFace3 raw14PatternJobs32=true := by decide +kernel
theorem raw14_pattern_checked_33 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment1052
      raw14ChunkFace3 raw14PatternJobs33=true := by decide +kernel
theorem raw14_pattern_checked_34 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment1052
      raw14ChunkFace3 raw14PatternJobs34=true := by decide +kernel
theorem raw14_pattern_checked_35 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment1052
      raw14ChunkFace3 raw14PatternJobs35=true := by decide +kernel
theorem raw14_pattern_checked_36 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment1052
      raw14ChunkFace3 raw14PatternJobs36=true := by decide +kernel
theorem raw14_pattern_checked_37 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment1052
      raw14ChunkFace3 raw14PatternJobs37=true := by decide +kernel
theorem raw14_pattern_checked_38 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment1052
      raw14ChunkFace3 raw14PatternJobs38=true := by decide +kernel
theorem raw14_pattern_checked_39 :
    checkPatternJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords raw14ChunkPrune
      raw14ChunkSupport4 raw14ChunkPlan4 raw14PatternAssignment1052
      raw14ChunkFace3 raw14PatternJobs39=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw14_chunk_evidence_1052 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode1052 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace3 raw14ChunkPlan4
    raw14ChunkNode1052 raw14_chunk_children_1052
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_30) (patternJobs_evidence raw14_pattern_checked_31)) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_32) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_33) (patternJobs_evidence raw14_pattern_checked_34)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_35) (patternJobs_evidence raw14_pattern_checked_36)) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_37) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_38) (patternJobs_evidence raw14_pattern_checked_39)))))
theorem raw14_chunk_evidence_1051 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14ChunkNode1051 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace2 raw14ChunkPlan3
    raw14ChunkNode1051 raw14_chunk_children_1051
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1052) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_24) (patternJobs_evidence raw14_pattern_checked_25))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_26) (patternJobs_evidence raw14_pattern_checked_27)) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_28) (patternJobs_evidence raw14_pattern_checked_29))))
theorem raw14_chunk_evidence_1050 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport1 raw14ChunkPlan1 raw14ChunkNode1050 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace1 raw14ChunkPlan2
    raw14ChunkNode1050 raw14_chunk_children_1050
  exact (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1051) (patternJobs_evidence raw14_pattern_checked_23))
theorem raw14_chunk_evidence_3 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport3 raw14ChunkPlan3 raw14ChunkNode3 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace3 raw14ChunkPlan4
    raw14ChunkNode3 raw14_chunk_children_3
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_8) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_9) (patternJobs_evidence raw14_pattern_checked_10))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_11) (patternJobs_evidence raw14_pattern_checked_12)) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_13) (patternJobs_evidence raw14_pattern_checked_14)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_15) (patternJobs_evidence raw14_pattern_checked_16)) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_17) (patternJobs_evidence raw14_pattern_checked_18))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_19) (patternJobs_evidence raw14_pattern_checked_20)) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_21) (patternJobs_evidence raw14_pattern_checked_22)))))
theorem raw14_chunk_evidence_2 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport2 raw14ChunkPlan2 raw14ChunkNode2 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace2 raw14ChunkPlan3
    raw14ChunkNode2 raw14_chunk_children_2
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_3) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_2) (patternJobs_evidence raw14_pattern_checked_3))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_4) (patternJobs_evidence raw14_pattern_checked_5)) (refinementEvidence_append (patternJobs_evidence raw14_pattern_checked_6) (patternJobs_evidence raw14_pattern_checked_7))))
theorem raw14_chunk_evidence_1 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport1 raw14ChunkPlan1 raw14ChunkNode1 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace1 raw14ChunkPlan2
    raw14ChunkNode1 raw14_chunk_children_1
  exact (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_2) (patternJobs_evidence raw14_pattern_checked_1))
theorem raw14_chunk_evidence_0 :
    RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune
      raw14ChunkSupport0 raw14ChunkPlan0 raw14ChunkNode0 := by
  apply refinementEvidence_node _ _ _ _ raw14ChunkRefFace0 raw14ChunkPlan1
    raw14ChunkNode0 raw14_chunk_children_0
  exact (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1050) (patternJobs_evidence raw14_pattern_checked_0)))
theorem raw14_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch14.target.vertexCount rawPatch14.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw14ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert := raw14_chunk_evidence_0
  rw [←raw14_edge_values] at hcert
  exact rawPatch_transition_of_lengthEvidence avoid cover rawPatch14 rawPatch14_positive
    raw14FastNeighbors raw14FastOracle raw14CompactLengthOracle
    raw14_fast_neighbors_valid raw14_fast_oracle_valid raw14_compact_length_summary
    raw14ChunkTargets raw14ChunkSupport0 raw14ChunkPlan0 raw14ChunkNode0
    raw14_chunk_root_support raw14_chunk_root_eq raw14_chunk_plan_valid raw14_chunk_plan_faces hcert f

#print axioms raw14_chunked_transition
end FullTurnCertificate
