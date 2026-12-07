import Raw20FastInputs
import Raw20CompactLengthInputs
import FullTurnHybridRefinement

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

def raw20ChunkLeaf (state : PartialState (Fin 48)) (input : List Char) : Option (List Char) :=
  checkLeaf raw20ChunkTargets (extensionEdges raw20EdgeValues (cycleLabel state.2)) input
theorem raw20_chunk_leaf_sound (state : PartialState (Fin 48)) (input rest : List Char)
    (h : raw20ChunkLeaf state input=some rest) :
    LeafEvidence (extensionEdges raw20EdgeValues (cycleLabel state.2)) raw20ChunkTargets :=
  leafEvidence_of_checked h

#print axioms raw20_chunk_plan_valid
#print axioms raw20_chunk_plan_faces
end FullTurnCertificate
