import Raw21FastInputs
import Raw21CompactLengthInputs
import FullTurnHybridRefinement

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw21ChunkTargets : List NextTarget := []
def raw21ChunkPrune : PartialState (Fin 51) → Bool :=
  lengthDegreePrune raw21FastNeighbors raw21CompactLengthOracle
def raw21ChunkRoot : Fin 12 → Option (Fin 51) := patchRootAssignment rawPatch21 rawPatch21_positive

def raw21ChunkSupport0 : Finset (Fin 51) := {4,5,43}
def raw21ChunkSupport1 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,43}
def raw21ChunkSupport2 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,43}
def raw21ChunkSupport3 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,43}
def raw21ChunkSupport4 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,43}
def raw21ChunkSupport5 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,43}
def raw21ChunkSupport6 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,43}
def raw21ChunkSupport7 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,43}
def raw21ChunkSupport8 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43}
def raw21ChunkSupport9 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50}

def raw21ChunkFace0 : Fin 12 → Fin 51 := ![0,1,2,3,4,5,6,7,8,9,10,11]
theorem raw21_chunk_face0_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [0,1,2,3,4,5,6,7,8,9,10,11]=raw21ChunkFace0 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [0,1,2,3,4,5,6,7,8,9,10,11] i).val=(raw21ChunkFace0 i).val) i
def raw21ChunkRefFace0 : RefinementFace 51 :=
  ⟨{0,1,2,3,4,5,6,7,8,9,10,11},raw21ChunkSupport1,raw21ChunkFace0⟩

def raw21ChunkFace1 : Fin 12 → Fin 51 := ![0,1,2,12,13,14,15,16,17,18,19,20]
theorem raw21_chunk_face1_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [0,1,2,12,13,14,15,16,17,18,19,20]=raw21ChunkFace1 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [0,1,2,12,13,14,15,16,17,18,19,20] i).val=(raw21ChunkFace1 i).val) i
def raw21ChunkRefFace1 : RefinementFace 51 :=
  ⟨{0,1,2,12,13,14,15,16,17,18,19,20},raw21ChunkSupport2,raw21ChunkFace1⟩

def raw21ChunkFace2 : Fin 12 → Fin 51 := ![0,1,21,22,23,24,25,7,8,9,10,11]
theorem raw21_chunk_face2_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [0,1,21,22,23,24,25,7,8,9,10,11]=raw21ChunkFace2 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [0,1,21,22,23,24,25,7,8,9,10,11] i).val=(raw21ChunkFace2 i).val) i
def raw21ChunkRefFace2 : RefinementFace 51 :=
  ⟨{0,1,7,8,9,10,11,21,22,23,24,25},raw21ChunkSupport3,raw21ChunkFace2⟩

def raw21ChunkFace3 : Fin 12 → Fin 51 := ![0,1,21,26,27,28,29,16,17,18,19,20]
theorem raw21_chunk_face3_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [0,1,21,26,27,28,29,16,17,18,19,20]=raw21ChunkFace3 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [0,1,21,26,27,28,29,16,17,18,19,20] i).val=(raw21ChunkFace3 i).val) i
def raw21ChunkRefFace3 : RefinementFace 51 :=
  ⟨{0,1,16,17,18,19,20,21,26,27,28,29},raw21ChunkSupport4,raw21ChunkFace3⟩

def raw21ChunkFace4 : Fin 12 → Fin 51 := ![0,11,10,36,35,34,33,32,31,30,19,20]
theorem raw21_chunk_face4_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [0,11,10,36,35,34,33,32,31,30,19,20]=raw21ChunkFace4 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [0,11,10,36,35,34,33,32,31,30,19,20] i).val=(raw21ChunkFace4 i).val) i
def raw21ChunkRefFace4 : RefinementFace 51 :=
  ⟨{0,10,11,19,20,30,31,32,33,34,35,36},raw21ChunkSupport5,raw21ChunkFace4⟩

def raw21ChunkFace5 : Fin 12 → Fin 51 := ![1,2,3,4,5,6,7,25,24,23,22,21]
theorem raw21_chunk_face5_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [1,2,3,4,5,6,7,25,24,23,22,21]=raw21ChunkFace5 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [1,2,3,4,5,6,7,25,24,23,22,21] i).val=(raw21ChunkFace5 i).val) i
def raw21ChunkRefFace5 : RefinementFace 51 :=
  ⟨{1,2,3,4,5,6,7,21,22,23,24,25},raw21ChunkSupport6,raw21ChunkFace5⟩

def raw21ChunkFace6 : Fin 12 → Fin 51 := ![1,2,12,13,14,15,16,29,28,27,26,21]
theorem raw21_chunk_face6_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [1,2,12,13,14,15,16,29,28,27,26,21]=raw21ChunkFace6 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [1,2,12,13,14,15,16,29,28,27,26,21] i).val=(raw21ChunkFace6 i).val) i
def raw21ChunkRefFace6 : RefinementFace 51 :=
  ⟨{1,2,12,13,14,15,16,21,26,27,28,29},raw21ChunkSupport7,raw21ChunkFace6⟩

def raw21ChunkFace7 : Fin 12 → Fin 51 := ![2,3,4,43,42,41,40,39,38,37,13,12]
theorem raw21_chunk_face7_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [2,3,4,43,42,41,40,39,38,37,13,12]=raw21ChunkFace7 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [2,3,4,43,42,41,40,39,38,37,13,12] i).val=(raw21ChunkFace7 i).val) i
def raw21ChunkRefFace7 : RefinementFace 51 :=
  ⟨{2,3,4,12,13,37,38,39,40,41,42,43},raw21ChunkSupport8,raw21ChunkFace7⟩

def raw21ChunkFace8 : Fin 12 → Fin 51 := ![21,22,23,50,49,48,47,46,45,44,27,26]
theorem raw21_chunk_face8_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [21,22,23,50,49,48,47,46,45,44,27,26]=raw21ChunkFace8 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [21,22,23,50,49,48,47,46,45,44,27,26] i).val=(raw21ChunkFace8 i).val) i
def raw21ChunkRefFace8 : RefinementFace 51 :=
  ⟨{21,22,23,26,27,44,45,46,47,48,49,50},raw21ChunkSupport9,raw21ChunkFace8⟩

def raw21ChunkPlan9 : List (RefinementFace 51) := []
def raw21ChunkPlan8 : List (RefinementFace 51) := raw21ChunkRefFace8::raw21ChunkPlan9
def raw21ChunkPlan7 : List (RefinementFace 51) := raw21ChunkRefFace7::raw21ChunkPlan8
def raw21ChunkPlan6 : List (RefinementFace 51) := raw21ChunkRefFace6::raw21ChunkPlan7
def raw21ChunkPlan5 : List (RefinementFace 51) := raw21ChunkRefFace5::raw21ChunkPlan6
def raw21ChunkPlan4 : List (RefinementFace 51) := raw21ChunkRefFace4::raw21ChunkPlan5
def raw21ChunkPlan3 : List (RefinementFace 51) := raw21ChunkRefFace3::raw21ChunkPlan4
def raw21ChunkPlan2 : List (RefinementFace 51) := raw21ChunkRefFace2::raw21ChunkPlan3
def raw21ChunkPlan1 : List (RefinementFace 51) := raw21ChunkRefFace1::raw21ChunkPlan2
def raw21ChunkPlan0 : List (RefinementFace 51) := raw21ChunkRefFace0::raw21ChunkPlan1

theorem raw21_chunk_root_support :
    raw21ChunkSupport0=assignmentSupport raw21ChunkRoot := by decide +kernel
theorem raw21_chunk_plan_valid : SupportPlanValid raw21ChunkSupport0 raw21ChunkPlan0 := by
  decide +kernel
theorem raw21_chunk_plan_faces :
    raw21ChunkPlan0.map RefinementFace.face=patchFaceFunctions rawPatch21 rawPatch21_positive := by
  change [raw21ChunkFace0,raw21ChunkFace1,raw21ChunkFace2,raw21ChunkFace3,raw21ChunkFace4,raw21ChunkFace5,raw21ChunkFace6,raw21ChunkFace7,raw21ChunkFace8] = [patchFaceFunction rawPatch21 rawPatch21_positive [0,1,2,3,4,5,6,7,8,9,10,11],patchFaceFunction rawPatch21 rawPatch21_positive [0,1,2,12,13,14,15,16,17,18,19,20],patchFaceFunction rawPatch21 rawPatch21_positive [0,1,21,22,23,24,25,7,8,9,10,11],patchFaceFunction rawPatch21 rawPatch21_positive [0,1,21,26,27,28,29,16,17,18,19,20],patchFaceFunction rawPatch21 rawPatch21_positive [0,11,10,36,35,34,33,32,31,30,19,20],patchFaceFunction rawPatch21 rawPatch21_positive [1,2,3,4,5,6,7,25,24,23,22,21],patchFaceFunction rawPatch21 rawPatch21_positive [1,2,12,13,14,15,16,29,28,27,26,21],patchFaceFunction rawPatch21 rawPatch21_positive [2,3,4,43,42,41,40,39,38,37,13,12],patchFaceFunction rawPatch21 rawPatch21_positive [21,22,23,50,49,48,47,46,45,44,27,26]]
  simp only [raw21_chunk_face0_eq,raw21_chunk_face1_eq,raw21_chunk_face2_eq,raw21_chunk_face3_eq,raw21_chunk_face4_eq,raw21_chunk_face5_eq,raw21_chunk_face6_eq,raw21_chunk_face7_eq,raw21_chunk_face8_eq]
  rfl

def raw21ChunkLeaf (state : PartialState (Fin 51)) (input : List Char) : Option (List Char) :=
  checkLeaf raw21ChunkTargets (extensionEdges raw21EdgeValues (cycleLabel state.2)) input
theorem raw21_chunk_leaf_sound (state : PartialState (Fin 51)) (input rest : List Char)
    (h : raw21ChunkLeaf state input=some rest) :
    LeafEvidence (extensionEdges raw21EdgeValues (cycleLabel state.2)) raw21ChunkTargets :=
  leafEvidence_of_checked h

#print axioms raw21_chunk_plan_valid
#print axioms raw21_chunk_plan_faces
end FullTurnCertificate
