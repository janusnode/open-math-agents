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
