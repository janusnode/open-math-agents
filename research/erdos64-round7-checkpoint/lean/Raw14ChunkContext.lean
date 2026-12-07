import Raw14FastInputs
import Raw14CompactLengthInputs
import FullTurnHybridRefinement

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

def raw14ChunkLeaf (state : PartialState (Fin 51)) (input : List Char) : Option (List Char) :=
  checkLeaf raw14ChunkTargets (extensionEdges raw14EdgeValues (cycleLabel state.2)) input
theorem raw14_chunk_leaf_sound (state : PartialState (Fin 51)) (input rest : List Char)
    (h : raw14ChunkLeaf state input=some rest) :
    LeafEvidence (extensionEdges raw14EdgeValues (cycleLabel state.2)) raw14ChunkTargets :=
  leafEvidence_of_checked h

#print axioms raw14_chunk_plan_valid
#print axioms raw14_chunk_plan_faces
end FullTurnCertificate
