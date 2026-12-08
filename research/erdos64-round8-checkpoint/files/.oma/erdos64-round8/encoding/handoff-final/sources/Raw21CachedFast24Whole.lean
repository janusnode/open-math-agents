import RankInputs21
import ArcPruneLiteral
import PackedHybridFastCore
import CachedWordCore
import PoolInputs21

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
abbrev raw21EdgeValues : List (ℕ×ℕ) := rawPatch21.target.edges
theorem raw21_edge_values : rawPatch21.target.edges=raw21EdgeValues := rfl

def raw21ChunkTargets : List NextTarget := []
def raw21ChunkPrune : PartialState (Fin 51) → Bool :=
  literalArcPrune raw21CompactLengthOracle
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

end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21Word24Stage : HybridStage 51 := ⟨raw21EdgeValues,raw21ChunkTargets,cachedFoldLeaf (n:=51) raw21PooledWords raw21ChunkTargets raw21EdgeValues,(fun _ _ _ h => cachedFoldLeaf_sound raw21_pool_checked h),raw21ChunkPrune,10⟩
def raw21Word24Context0 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport0,raw21ChunkRefFace0,raw21ChunkPlan1,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context1 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport1,raw21ChunkRefFace1,raw21ChunkPlan2,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context2 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport2,raw21ChunkRefFace2,raw21ChunkPlan3,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context3 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport3,raw21ChunkRefFace3,raw21ChunkPlan4,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context4 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport4,raw21ChunkRefFace4,raw21ChunkPlan5,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context5 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context6 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context7 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context8 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context86 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0xffffffffffffaab105⟩
def raw21Word24Context169 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xffffffffffe086b105⟩
def raw21Word24Context170 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xffffffffffe086b105⟩
def raw21Word24Context171 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xffffffffffe086b105⟩
def raw21Word24Context172 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0xffffffffffe086b105⟩
def raw21Word24Context271 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xffffffffffe286b105⟩
def raw21Word24Context272 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xffffffffffe286b105⟩
def raw21Word24Context273 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xffffffffffe286b105⟩
def raw21Word24Context274 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0xffffffffffe286b105⟩
def raw21Word24Context373 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfffffffff862feb105⟩
def raw21Word24Context374 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfffffffff862feb105⟩
def raw21Word24Context375 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfffffffff862feb105⟩
def raw21Word24Context517 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfffffffff8e2feb105⟩
def raw21Word24Context518 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfffffffff8e2feb105⟩
def raw21Word24Context519 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfffffffff8e2feb105⟩
def raw21Word24Context615 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfffffffff821feb105⟩
def raw21Word24Context616 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfffffffff821feb105⟩
def raw21Word24Context617 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfffffffff821feb105⟩
def raw21Word24Context737 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfffffffff8a1feb105⟩
def raw21Word24Context738 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfffffffff8a1feb105⟩
def raw21Word24Context739 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfffffffff8a1feb105⟩
def raw21Word24Context859 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfffffffff7e0feb105⟩
def raw21Word24Context860 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfffffffff7e0feb105⟩
def raw21Word24Context861 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfffffffff7e0feb105⟩
def raw21Word24Context957 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfffffffff860feb105⟩
def raw21Word24Context958 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfffffffff860feb105⟩
def raw21Word24Context959 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfffffffff860feb105⟩
def raw21Word24Context1212 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfffffffe18bffeb105⟩
def raw21Word24Context1213 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfffffffe18bffeb105⟩
def raw21Word24Context1214 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfffffffe18bffeb105⟩
def raw21Word24Context1537 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfffffffe183ffeb105⟩
def raw21Word24Context1538 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfffffffe183ffeb105⟩
def raw21Word24Context1539 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfffffffe183ffeb105⟩
def raw21Word24Context2469 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xffffe087fffffeb105⟩
def raw21Word24Context2470 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xffffe087fffffeb105⟩
def raw21Word24Context2471 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xffffe087fffffeb105⟩
def raw21Word24Context2528 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfff7e087fffffeb105⟩
def raw21Word24Context2529 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfff7e087fffffeb105⟩
def raw21Word24Context2530 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfff7e087fffffeb105⟩
def raw21Word24Context2583 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xffffe287fffffeb105⟩
def raw21Word24Context2584 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xffffe287fffffeb105⟩
def raw21Word24Context2585 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xffffe287fffffeb105⟩
def raw21Word24Context2909 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfff862fffffffeb105⟩
def raw21Word24Context2910 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfff862fffffffeb105⟩
def raw21Word24Context2911 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfff862fffffffeb105⟩
def raw21Word24Context2998 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfe0862fffffffeb105⟩
def raw21Word24Context2999 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfe0862fffffffeb105⟩
def raw21Word24Context3000 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfe0862fffffffeb105⟩
def raw21Word24Context3087 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfff821fffffffeb105⟩
def raw21Word24Context3088 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfff821fffffffeb105⟩
def raw21Word24Context3089 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfff821fffffffeb105⟩
def raw21Word24Context3180 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfff7e0fffffffeb105⟩
def raw21Word24Context3181 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfff7e0fffffffeb105⟩
def raw21Word24Context3182 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfff7e0fffffffeb105⟩
def raw21Word24Context3269 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfff860fffffffeb105⟩
def raw21Word24Context3270 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfff860fffffffeb105⟩
def raw21Word24Context3271 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfff860fffffffeb105⟩
def raw21Word24Context3358 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfff81ffffffffeb105⟩
def raw21Word24Context3359 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfff81ffffffffeb105⟩
def raw21Word24Context3360 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfff81ffffffffeb105⟩
def raw21Word24Context3519 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfe087ffffffffeb105⟩
def raw21Word24Context3520 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfe087ffffffffeb105⟩
def raw21Word24Context3521 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfe087ffffffffeb105⟩
def raw21Word24Context3522 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0xfe087ffffffffeb105⟩
def raw21Word24Context3585 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0xfe087fffffffaab105⟩
def raw21Word24Context3646 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfe07fffffffffeb105⟩
def raw21Word24Context3647 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfe07fffffffffeb105⟩
def raw21Word24Context3648 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfe07fffffffffeb105⟩
def raw21Word24Context3649 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0xfe07fffffffffeb105⟩
def raw21Word24Context3705 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0xfe07ffffffffaab105⟩
def raw21Word24Context4517 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport1,raw21ChunkRefFace1,raw21ChunkPlan2,packedAssignment 0x1bfffffffffffeb105⟩
def raw21Word24Context4518 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport2,raw21ChunkRefFace2,raw21ChunkPlan3,packedAssignment 0x1bfffffffffffeb105⟩
def raw21Word24Context4519 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport3,raw21ChunkRefFace3,raw21ChunkPlan4,packedAssignment 0x1bfffffffffffeb105⟩
def raw21Word24Context4520 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport4,raw21ChunkRefFace4,raw21ChunkPlan5,packedAssignment 0x1bfffffffffffeb105⟩
def raw21Word24Context4521 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0x1bfffffffffffeb105⟩
def raw21Word24Context4522 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0x1bfffffffffffeb105⟩
def raw21Word24Context4523 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0x1bfffffffffffeb105⟩
def raw21Word24Context4524 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0x1bfffffffffffeb105⟩
def raw21Word24Context5789 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0x1bf7e0fffffffeb105⟩
def raw21Word24Context5790 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0x1bf7e0fffffffeb105⟩
def raw21Word24Context5791 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0x1bf7e0fffffffeb105⟩
def raw21Word24Jobs0 : List ℕ := [0x23a]
def raw21Word24Jobs1 : List ℕ := [0x8be2f0a82a0a82a188621886206c1b541503999,0xc03188623681e199a,0x2b4ad099c,0x310c4099d]
def raw21Word24Jobs2 : List ℕ := [0x791e409db,0x1dc,0x310c409de,0x3995909e1,0x399ff09e4,0xc0300cb32ccda0781e21e7,0xb379deb0dea,0x1eb]
def raw21Word24Jobs3 : List ℕ := [0x40902408c7330cd360d134cd92a1d,0x40100400c7330cd360d134cd92a1e,0x39dfe0a23]
def raw21Word24Jobs4 : List ℕ := [0xfc3f0fc3f0fc3f1a29,0x8c2308c2308c231a2c,0x2f57f8e739ce71632]
def raw21Word24Jobs5 : List ℕ := [0x98a3288272c4b20e43f0fc3f0fc3f3238,0x98a3288272c4b20e42208822088223239]
def raw21Word24Jobs6 : List ℕ := [0x40501405a16f1db1a6b]
def raw21Word24Jobs7 : List ℕ := [0x2a0a82a0a82a0a8ac2b0ac8c2318d0220882208806088220882208822088070882208822088227e7a]
def raw21Word24Jobs8 : List ℕ := [0x211,0x212,0x25f]
def raw21Word24Jobs9 : List ℕ := [0x14056adca6adcad28731cdf2d244310ee33990,0x14050ac630ac631991,0xad2b4ad0dcf]
def raw21Word24Jobs10 : List ℕ := [0x2bcb0318c62bcaf2c0b021d2,0xc120909d8,0x902409024090240902409024090243211]
def raw21Word24Jobs11 : List ℕ := [0x3823040231bc231b82308c2308c233212,0x17ddfc7ff051617,0x902409024090241a20]
def raw21Word24Jobs12 : List ℕ := [0x7c8cc7c1f34b1f07c1f00e08dfd0090340c1008d0310c2310c231cc433c02310c738b8f08c8237e5f]
def raw21Word24Jobs13 : List ℕ := [0xfa3f8f84100843108020fc4410a45914cdc1747906468080c90e4811c491124899205d924a1184992a84fe]
def raw21Word24Jobs14 : List ℕ := [0xfb3fcf94140843509020fd4450b45d15ce01747d0746c080c90f4851d4951348d9405d944a51949d2b8501]
def raw21Word24Jobs15 : List ℕ := [0x1d87a1d07d02085204081e08920c8d22f3c05c911fc8f0203221c93110761e8741f4082148102078224832348bd10172447f23c080c88724c44b940]
def raw21Word24Jobs16 : List ℕ := [0x401004010020100401004010042cc06ed30ac0806edb3802b381f55943]
def raw21Word24Jobs17 : List ℕ := [0x4010040100401004010040100401004010040100a1f00a1e00802009f600802008020080200b098146]
def raw21Word24Jobs18 : List ℕ := [0x40100401004010040100401004010040100401009fb009f900802009fa00802008020080200a0b8149]
def raw21Word24Jobs19 : List ℕ := [0x380e0380e0200e0380e0380e03acb06c2c0ac0806c2c0b02b0b02c594c]
def raw21Word24Jobs20 : List ℕ := [0x1dc7b1d47e02086208081e48a2108e2333a05c92200900203222094114771ec751f8082188202079228842388cd0c1724880240080c88825045b94f]
def raw21Word24Jobs21 : List ℕ := [0x1dc7b1d47e02086208081e48a2108e2334205c92200900203222094114771ec751f808218820b479228842388c070172488024008070882504511445c181]
def raw21Word24Jobs22 : List ℕ := [0x15c5b1585c0205e174081685f0605716c56170081785d0205a17c18060186182]
def raw21Word24Jobs23 : List ℕ := [0x120481204802048120481204812049124491270012449124491267d9d8496184]
def raw21Word24Jobs24 : List ℕ := [0x48120481204812048120481360c136081304c13610bf2fb0b5188]
def raw21Word24Jobs25 : List ℕ := [0x49fb049f904812049fa04812048120481204a0b04c1304c1304c2d04c130701304c1304c13070bf2f813898a]
def raw21Word24Jobs26 : List ℕ := [0x1d87a1d07d02085204081e08920c8d22f4005c911fc8f0203221c93110761e8741f408214810b478224832348b070172447f23c080708724c4411044c18d]
def raw21Word24Jobs27 : List ℕ := [0x5281b0a429020280a1e55281b0a429020280a03c0b9e5498e]
def raw21Word24Jobs28 : List ℕ := [0x1dc7b1d47e02086208081e48a2108e2334105c92200900203222094114771ec751f808218820b479228842388c070172488024008070882504511445c190]
def raw21Word24Jobs29 : List ℕ := [0x52c1b0ec3b0203a0eaee52c1b0ec3b0203a0e83c0baea4991]
def raw21Word24Jobs30 : List ℕ := [0x3e1f03e1e03c0f03df603c0f03c0f03c0f03f1c04411044110442d04411070110441104411070bd2f0118993]
def raw21Word24Jobs31 : List ℕ := [0x8280f0ce02044330ce012194]
def raw21Word24Jobs32 : List ℕ := [0x3c0f03c0f03c0f03c0f03c1156011558110441155cbd2f1725197]
def raw21Word24Jobs33 : List ℕ := [0x9826098260202609826098260982709c2709c2d09c2709c2709ca3288276199]
def raw21Word24Jobs34 : List ℕ := [0x1d87a1d07d02085204081e08920c8d22f3f05c911fc8f0203221c93110761e8741f408214810b478224832348b070172447f23c080708724c4411044c19c]
def raw21Word24Jobs35 : List ℕ := [0x15c5b1585c0205e174081685f0605716c56170081785d0205a17c1806018619d]
def raw21Word24Jobs36 : List ℕ := [0x1ac6b1ac6b0206b1aec2b0c6b52c1b0ec3bbfc3a0e8e0380bab4af059c3]
def raw21Word24Jobs37 : List ℕ := [0x154590280a028551640a0280a0280a31c4]
def raw21Word24Jobs38 : List ℕ := [0x199581995619866199578320e8360f5c8411044110441104411061285213856118404171c9]
def raw21Word24Jobs39 : List ℕ := [0x198668320e8360f19841106128521385611840ec41ca]
def raw21Word24Jobs40 : List ℕ := [0x15c5b1585c0205e174081685f0601801806060180605716c56170081785d0205a17c180600701c1806018060180601899cf]
def raw21Word24Jobs41 : List ℕ := [0x1505802409018060240902454160090240701c0902409024090240959d0]
def raw21Word24Jobs42 : List ℕ := [0x1a4691a469020691a63d8e00601a47908691a86a1a86a0206a1aa89a100701e93a3a7ea06779e86a81d2]
def raw21Word24Jobs43 : List ℕ := [0x1a183021821a0081a184619850180662187898310c4080c431020310c58e6340701d9063d8b631896283189d5]
def raw21Word24Jobs44 : List ℕ := [0x3a80c0300c0300c0300c3a80c0300c0300c0300c0300c0315a51d6]
def raw21Word24Jobs45 : List ℕ := [0x1a158021561a0081a1576198501806621875c8310c4080c431020310c58e6340701d9063d8b631896283189d8]
def raw21Word24Jobs46 : List ℕ := [0xdc370dc37020370dcc932006018cb328370e0380e038020380e0d53500701cd7358d0348ce33c3881db]
def raw21Word24Jobs47 : List ℕ := [0xdcc932006018cb328370e0d53500701cd7358d0348ce33c3851dc]
def raw21Word24Jobs48 : List ℕ := [0x15c5b1585c0205e174081685f0601801806060180605716c56170081785d0205a17c180600701c1806018060180601899de]
def raw21Word24Jobs49 : List ℕ := [0x154590280a018060280a028551640a0280701c0a0280a0280a0280a59df]
def raw21Word24Jobs50 : List ℕ := [0x808400cc330cc338060a0d0330cc330cc330cc3341e1]
def raw21Word24Jobs51 : List ℕ := [0x101831018210040101845716057962898340d0340d0340d0340d1695b56b5bd675943471e4]
def raw21Word24Jobs52 : List ℕ := [0x100405716057962100340d1695b56b5bd67594ec41e5]
def raw21Word24Jobs53 : List ℕ := [0xe4390e439020390e4b12c8395281b0a429020280a1e97a9e8799ec59ea]
def raw21Word24Jobs54 : List ℕ := [0x15058024090245416009024090240931eb]
def raw21Word24Jobs55 : List ℕ := [0x15459028140280a0540a0280a028060180a0280a028551640a0680a0281d0280a0280a01c070280a0280a0280a0280a9a11]
def raw21Word24Jobs56 : List ℕ := [0xec140e83b0543a0e83d524060194c0ec3d0f43b0683a0ec1d0e83a0f54901c075303b0f54cb3d49b343d8a12]
def raw21Word24Jobs57 : List ℕ := [0x8a629c901405326c941505727c7f20c78060180601b23c87223b191647320681acd3330741dcd72dcbb2c01c0701c07cc72fcc32acaf28ca591ba17]
def raw21Word24Jobs58 : List ℕ := [0xebaa18]
def raw21Word24Jobs59 : List ℕ := [0x3a80c0300c0300c0300c0300c0300c0300c0300c0300c0315a3a80c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300cb223]
def raw21Word24Jobs60 : List ℕ := [0x89e280841405021084150542108421084060180601821084213b2278a0210681a084210741d084210842101c0701c0708421084210842108421ba26]
def raw21Word24Jobs61 : List ℕ := [0x3681e0501e078150781e0781e018060781e0781e3681e0681e0781d0781e0781e01c070781e0781e0781e0781e9229]
def raw21Word24Jobs62 : List ℕ := [0x15058024140240905409024090240601809024090245416009068090241d024090240901c07024090240902409024099a2c]
def raw21Word24Jobs63 : List ℕ := [0xa4140a029054280a03d29006018a50a43d0f429068280a41d0a0280f4a401c07294290f4a578ca47743d8a2d]
def raw21Word24Jobs64 : List ℕ := [0x5900c0315d5855f58d5a5c40c0316a5b96c5c168599714a32]
def raw21Word24Jobs65 : List ℕ := [0x5756157d63590000016a5b96c5c168598eb4233]
def raw21Word24Jobs66 : List ℕ := [0xc0300c030500300c1500c0300c0300c060180300c0300c0300c0300ce800c033a00300c0300c0301c0700c0300c0300c0300c03aa7a]
def raw21Word24Jobs67 : List ℕ := [0x140501405050050141501405014050140601805014050140501405014e8014053a005014050140501c0701405014050140501405aa7b]
def raw21Word24Jobs68 : List ℕ := [0x6c1bb502b0201bb56ed2057]
def raw21Word24Jobs69 : List ℕ := [0x2f10400,0xba04b0,0x15104fe,0xba04bf,0x1520501,0x2e8053f,0xa70540,0x1520542,0x2e90543,0x70545,0x30c0546,0x70548,0x2170549,0x151054b,0x155054c,0x155054e,0xa8054f,0xa80581,0x640582,0x2dd0584,0x720587,0x30e0588,0x1d058a,0xa7058d]
def raw21Word24Jobs70 : List ℕ := [0x1f3058e,0xa80590,0x2eb0591,0x1a0593,0x2080594,0x3160596,0x1810597,0x2dc0599,0xa7059c,0x64059d,0x1f405c3,0x4f05c4,0x5205c9,0xee05ca,0x6405cf,0x4e05d0,0x2de05d2,0x5305d5,0x5305d6,0x2fd05d8,0x1f105db,0x6305dc,0x6405de,0x4f05df]
def raw21Word24Jobs71 : List ℕ := [0x3505e1,0x3505e4,0xee05e5,0x2e405ea,0x4e05eb,0x4f0611,0xe50612,0x320617,0xe90618,0x4e061d,0x2b061e,0x4f0620,0x170623,0x19e0626,0x630629,0x4e062c,0xe5062d,0x170632,0xe90633,0x2e0065f,0x1b0660,0x80665,0x2b066b,0x2df066e]
def raw21Word24Jobs72 : List ℕ := [0x80674,0x2b067a,0x1b067b,0x1b06ad,0x1b06bc]
def raw21Word24Jobs73 : List ℕ := [0x2ef0400,0xe204f2,0xa70409,0x1520501,0xe2043c,0x21604f8,0x6040f,0x2160507,0x60442,0x15104fe,0xe10415,0xe1050d,0xa80448,0xa80581,0x640582,0x2d70584,0x30d0587,0x150588,0x217058a,0xa7058d,0x1f3058e,0xa80590,0x1f40591,0x3360593]
def raw21Word24Jobs74 : List ℕ := [0x510594,0x3450596,0x140597,0x2d60599,0xa7059c,0x64059d,0x2e205c3,0x4f05c4,0x18105c9,0x1c05ca,0x6405cf,0x4e05d0,0x2d805d2,0x22a05d5,0x1705d6,0x18105d8,0x1f005db,0x6305dc,0x6405de,0x4f05df,0x20805e1,0x22a05e4,0x1c05e5,0x2e105ea]
def raw21Word24Jobs75 : List ℕ := [0x4e05eb,0x4f0611,0xe50612,0xee0617,0x80618,0x4e061d,0x2b061e,0x4f0620,0x2070623,0xee0626,0x630629,0x4e062c,0xe5062d,0x2070632,0x17c0633,0x2da065f,0x1b0660,0xe90665,0x2b066b,0x2d9066e,0xe90674,0x2b067a,0x1b067b,0x1b06ad]
def raw21Word24Jobs76 : List ℕ := [0x1b06bc]
def raw21Word24Jobs77 : List ℕ := [0x3e0400,0xb80445,0xb8044b,0xb8043c,0xc20403,0xc20451,0xc20442,0x6c0409,0x6c0457,0x6c0448,0x6c048a,0xc0040f,0x51045d,0xc00406,0xc00490,0x6e0415,0x6e040c,0x6e044e,0x3e05c3,0x3e05c4,0x21805c9,0x21805ca,0xb605cf,0xb605d0]
def raw21Word24Jobs78 : List ℕ := [0xb605d2,0x19305d5,0x1705d6,0x19305d8,0x7005db,0x7005dc,0x7005de,0x7005df,0x5105e1,0x17405e4,0x17405e5,0x3e05ea,0x3e05eb,0x1e00611,0x1e00612,0x1c0617,0x80618,0xb4061d,0xb4061e,0xb40620,0x170623,0x1c0626,0xdd0629,0xdd062c]
def raw21Word24Jobs79 : List ℕ := [0xdd062d,0x1750632,0x1750633,0x1de065f,0x1de0660,0x2d0665,0x14e066b,0x14e066e,0x80674,0x2b067a,0x1b067b,0x1b06ad,0x1b06bc]
def raw21Word24Jobs80 : List ℕ := [0x3e0400,0xb90445,0xb9044b,0xb9043c,0xc30403,0xc30451,0xc30442,0x6d0409,0x6d0457,0x6d0448,0x6d048a,0xc1040f,0x51045d,0xc10406,0xc10490,0x6f0415,0x6f040c,0x6f044e,0x3e05c3,0x3e05c4,0x21905c9,0x21905ca,0xb705cf,0xb705d0]
def raw21Word24Jobs81 : List ℕ := [0xb705d2,0x19505d5,0x1705d6,0x19505d8,0x7105db,0x7105dc,0x7105de,0x7105df,0x5105e1,0x17605e4,0x17605e5,0x3e05ea,0x3e05eb,0x1e10611,0x1e10612,0x1c0617,0x80618,0xb5061d,0xb5061e,0xb50620,0x170623,0x1c0626,0xde0629,0xde062c]
def raw21Word24Jobs82 : List ℕ := [0xde062d,0x1770632,0x1770633,0x1df065f,0x1df0660,0x2d0665,0x14f066b,0x14f066e,0x80674,0x2b067a,0x1b067b,0x1b06ad,0x1b06bc]
def raw21Word24Jobs83 : List ℕ := [0x6c1b06c2b020a62982d370dc60180b944e18c1c05c4a1284a0201cb984f7b9ee5fd7f1442e0b82e0b99c05d9c0f03c0f21d875ed7b6e7b000]
def raw21Word24Jobs84 : List ℕ := [0x4010040100201004008040105ed7b040100433d05c10040100203204010040105e97a14410040100419805d98040100421b86c1004010b056]
def raw21Word24Jobs85 : List ℕ := [0xfb3fcf941408435090b4fd4450b45d150701747d0746c080710f4851d4951348d9d05d9d4a51949d2b8400]
def raw21Word24Jobs86 : List ℕ := [0xfb3fcf94140843509020fd4450b45d15cf81747d0746c080c90f4851d4951348d9905d994a51949d2b8456]
def raw21Word24Jobs87 : List ℕ := [0x80200802008020082d0080200802d18020081c00802008020081cbd0020080200802008020080200802008020080200802a000]
def raw21Word24Jobs88 : List ℕ := [0x7480040100747004010070f56d5b0040100401004010040100401004012ecbb2ec01004010040100401004010060380c01a056]
def raw21Word24Jobs89 : List ℕ := [0x80200802008020082d0080200802c5c020081c00802008020081cc64020080200802008020080200802008020080200802a000]
def raw21Word24Jobs90 : List ℕ := [0x71b0040100718004010071a004010040100401004010040100401004010040100401004010040100401004010040100401a056]
def raw21Word24Jobs91 : List ℕ := [0xfa3f8f841008431080b4fc4410a459140701747906468080710e4811c491124899a05d9a4a1184992a8400]
def raw21Word24Jobs92 : List ℕ := [0xfa3f8f84100843108020fc4410a45914ce41747906468080c90e4811c491124899605d964a1184992a8456]
def raw21Word24Jobs93 : List ℕ := [0x6c1b06c2b020a62982d370dc5f97e0b02c18c1c05c4a1284a0201c0b02c0b02c5f57d1442e0b82e0b99b05d9b0f03c0f21c8702c0b02cb000]
def raw21Word24Jobs94 : List ℕ := [0x380e0380e0200e038080380e5e5790380e03b3b05c0e0380e020320380e0380e5e1781440e0380e0399705d970380e03a1a8680e0380eb056]
def raw21Word24Jobs95 : List ℕ := [0x1304c1304c1304c130b41304c1304e2104c130701304c1304c130722304cbf2f8136c00]
def raw21Word24Jobs96 : List ℕ := [0x12894120481288812048128901204812048120481204812048120481204b0a6456]
def raw21Word24Jobs97 : List ℕ := [0x110441104411044110b41104411046210441107011044110441107223044bd2f0116c00]
def raw21Word24Jobs98 : List ℕ := [0xf8940f03c0f8880f03c0f8900f03c0f03c0f03c0f03c0f03c0f03c0f03f1d6456]
def raw21Word24Jobs99 : List ℕ := [0x54160090241a068090241d0740902409024090240701c0701c09024090240902409024097400]
def raw21Word24Jobs100 : List ℕ := [0x541600902414050090241505409024090240902406018060180902409024096456]
def raw21Word24Jobs101 : List ℕ := [0x300c1a0680300c1d0740300c0300c0300c0701c0701c0300c0300c0300c0300c036c00]
def raw21Word24Jobs102 : List ℕ := [0x300c140500300c150540300c0300c0300c06018060180300c0300c035c56]
def raw21Word24Jobs103 : List ℕ := [0x551640a0281a0680a0281d0740a0280a0280a0280701c0701c0a0280a0280a0280a0280a7400]
def raw21Word24Jobs104 : List ℕ := [0x551640a028140500a028150540a0280a0280a02806018060180a0280a0280a6456]
def raw21Word24Jobs105 : List ℕ := [0x1d50d5d7759f8881d976052769cc735cb068ef069d0745ce73c1d074ef751d274dc4715c270c0701c0701dc8725c671dc0705be6fddcac00]
def raw21Word24Jobs106 : List ℕ := [0x1b6131b86dc360d9ba6e4676edad6b9ac05014051b16c9af6c015054156d5b36d1a5699a36900601806019a96a9a76a1bd9c56]
def raw21Word24Jobs107 : List ℕ := [0x1a20457]
def raw21Word24Jobs108 : List ℕ := [0x1d50d5d7759f8881d976052769cc735cb068ef069d0745ce73c1d074ef751d274dc4715c270c0701c0701dc8725c671dc0705be6fddcac00]
def raw21Word24Jobs109 : List ℕ := [0x1b6131b86dc360d9ba6e4676edad6b9ac05014051b16c9af6c015054156d5b36d1a5699a36900601806019a96a9a76a1bd9c56]
def raw21Word24Jobs110 : List ℕ := [0x1a20457]
def raw21Word24Jobs111 : List ℕ := [0xbe05300000000000000000000c4c000000000000000000007200000000000000000000000000020000000000000000000000b400]
def raw21Word24Jobs112 : List ℕ := [0x2fe0000000000000000000000000000000000080000000000000000000000000000000000000eba456]
def raw21Word24Jobs113 : List ℕ := [0x457]
def raw21Word24Jobs114 : List ℕ := [0x30d40300ef714c0300c5200c0300c0306b110680300c0300c1d0747200c0300c0300c0300c0701c0701c0300c0300c0300c0300c03ac00]
def raw21Word24Jobs115 : List ℕ := [0x31300300c360d80300c6700c0300c03050140500300c0300c150541500c0300c0300c0300c06018060180300c0300c039c56]
def raw21Word24Jobs116 : List ℕ := [0x30457]
def raw21Word24Jobs117 : List ℕ := [0x2ac0d6b1abef914eb7ad052ae69aa729806b1206aa2a929ea801d07472aaaa6aa28aa3285a1c0701c0701e94a5a8fa467fa0a789eec0ac00]
def raw21Word24Jobs118 : List ℕ := [0x2601326598c360da6b9a0679b64e9424c050140525696252950150541597a5a9723e902398ec060180601a4892a43916749c56]
def raw21Word24Jobs119 : List ℕ := [0x2360457]
def raw21Word24Jobs120 : List ℕ := [0x2fa14c000000000000c400000000000001c80000000000000000000000000000000000000000008400]
def raw21Word24Jobs121 : List ℕ := [0xeb7456]
def raw21Word24Jobs122 : List ℕ := [0x50457]
def raw21Word24Jobs123 : List ℕ := [0x50400,0x504b0,0x504fe,0x504bf,0x50501,0x5053f,0x50540,0x50542,0x50543,0x70545,0x70546,0x70548,0x70549,0x5054b,0x5054c,0x5054e,0x5054f,0x50581,0x50582,0x50584,0x720587,0x1d0588,0x1d058a,0x5058d]
def raw21Word24Jobs124 : List ℕ := [0x5058e,0x50590,0x50591,0x1a0593,0x1730594,0x3150596,0x1a0597,0x50599,0x5059c,0x5059d,0x505c3,0x505c4,0x5205c9,0x5205ca,0x505cf,0x505d0,0x505d2,0x5305d5,0x5305d6,0x2fc05d8,0x505db,0x505dc,0x505de,0x505df]
def raw21Word24Jobs125 : List ℕ := [0x3505e1,0x3505e4,0x3505e5,0x505ea,0x505eb,0x50611,0x22c0617,0x5061d,0x50620,0xed0623,0x19e0626,0x50629,0x5062c,0xed0632]
def raw21Word24Jobs126 : List ℕ := [0x50400,0x504f2,0x50409,0x50501,0x5043c,0x604f8,0x6040f,0x60507,0x60442,0x504fe,0x50415,0x5050d,0x50448,0x50581,0x50582,0x50584,0x150587,0x150588,0x15058a,0x5058d,0x5058e,0x50590,0x50591,0x140593]
def raw21Word24Jobs127 : List ℕ := [0x1730594,0x140596,0x140597,0x50599,0x5059c,0x5059d,0x505c3,0x505c4,0x6705c9,0x6705ca,0x505cf,0x505d0,0x505d2,0x3605d5,0xed05d6,0x3605d8,0x505db,0x505dc,0x505de,0x505df,0x17305e1,0x4c05e4,0x4c05e5,0x505ea]
def raw21Word24Jobs128 : List ℕ := [0x505eb,0x50611,0x22c0617,0x5061d,0x50620,0xed0623,0x22d0626,0x50629,0x5062c,0x17c0632]
def raw21Word24Jobs129 : List ℕ := [0x2370457]
def raw21Word24Jobs130 : List ℕ := [0x2c10400,0x27c04b0,0x27904fe,0x28304bf,0x2800501,0x292053f,0x2900540,0x2970542,0x2950543,0x70545,0x70546,0x70548,0x70549,0x288054b,0x286054c,0x28d054e,0x28b054f,0x2a90581,0x2a70582,0x2ab0584,0x720587,0x1d0588,0x1d058a,0x2a1058d]
def raw21Word24Jobs131 : List ℕ := [0x29f058e,0x2a50590,0x2a30591,0x1a0593,0x3140596,0x1a0597,0x2990599,0x29d059c,0x29b059d,0x2bb05c3,0x2ba05c4,0x5205c9,0x5205ca,0x2b605cf,0x2b505d0,0x2b805d2,0x5305d5,0x2fb05d8,0x2b005db,0x2b305de,0x2b205df,0x3505e4,0x3505e5,0x2ae05ea]
def raw21Word24Jobs132 : List ℕ := [0x2ad05eb,0x2bf0611,0x22b0617,0x2bd061d,0x2be0620,0x19e0626,0x2bc062c]
def raw21Word24Jobs133 : List ℕ := [0x2750400,0x24604f2,0x2440409,0x24b0501,0x249043c,0x604f8,0x6040f,0x60507,0x60442,0x23c04fe,0x23a0415,0x241050d,0x23f0448,0x25d0581,0x25b0582,0x25f0584,0x150587,0x150588,0x15058a,0x255058d,0x253058e,0x2590590,0x2570591,0x140593]
def raw21Word24Jobs134 : List ℕ := [0x140596,0x140597,0x24d0599,0x251059c,0x24f059d,0x26f05c3,0x26e05c4,0x6705c9,0x6705ca,0x26a05cf,0x26905d0,0x26c05d2,0x3605d5,0x3605d8,0x26405db,0x26705de,0x26605df,0x4c05e4,0x4c05e5,0x26205ea,0x26105eb,0x2730611,0x22b0617,0x271061d]
def raw21Word24Jobs135 : List ℕ := [0x2720620,0x22d0626,0x270062c]
def raw21Word24Jobs136 : List ℕ := [0xa82a18ac91199,0x100418950119a,0x2b8ae099c,0x314c5099d,0x36cdb09db,0x1dc,0x314c509de,0x3995909e1,0x3995909e4]
def raw21Word24Jobs137 : List ℕ := [0x1004010b379deb19e7,0xb336cdb0dea,0x1eb,0x4b92e4b8c7330cd360d134cd92a1d]
def raw21Word24Jobs138 : List ℕ := [0x4b12c4b0c7330cd360d134cd92a1e,0x2acab0a23,0x535ef5354db39ef1a29,0x7c1f07c1f07c1f1a2c]
def raw21Word24Jobs139 : List ℕ := [0x2f62acab2acab1632,0x98a3288272c4b20e5e97a9e8799ec3238]
def raw21Word24Jobs140 : List ℕ := [0x98a328827080200802008020080203239,0x4b52d4b5a16f1db1a6b]
def raw21Word24Jobs141 : List ℕ := [0x2a0a82a0a82a0a8ac2b0ac8c2318d0200802008006080200802008020080070802008020080207e7a]
def raw21Word24Jobs142 : List ℕ := [0x211,0x212,0x25f]
def raw21Word24Jobs143 : List ℕ := [0x1cde210de21190,0x141f2140e41191,0xae2b8ae0dcf,0x318c62bcaf2c0b019d2,0xc1e0909d8]
def raw21Word24Jobs144 : List ℕ := [0x942509425094250942509425094253211,0x7c1f07c1f07c1f07c1f07c1f07c1f3212]
def raw21Word24Jobs145 : List ℕ := [0x17ddfcc23061617,0x942509425094251a20]
def raw21Word24Jobs146 : List ℕ := [0x958cc952574c254952541f07dfd0092f4bc1f07d2f10c1f10c1f1cc433c01f10c738b8f08c81f7e5f]
def raw21Word24Jobs147 : List ℕ := [0xb414e5d42f374162d0b40bc4b5d0421c0701c01664cb62d86e1b86e300423006c1b06c308c23dcb82e03e88b0]
def raw21Word24Jobs148 : List ℕ := [0x1304d13a4e0164c93e50936500166493c511463cfe]
def raw21Word24Jobs149 : List ℕ := [0xb454f5dc2f378162d4b50bc4b5d8421c4711c416654b72dc6f1bc6f304423046d1b46d30cc33dcb92e43e88bf]
def raw21Word24Jobs150 : List ℕ := [0x1314d53b4e4164cd3f50d37504166513d515473d01]
def raw21Word24Jobs151 : List ℕ := [0x40105ec100401604010040105e84204010040166601004010140a66002f390161284a0bc4b5fc420b82e0b8166703c0f1f5a13f]
def raw21Word24Jobs152 : List ℕ := [0x2589a2789c05898280462589a2789c05898280464140]
def raw21Word24Jobs153 : List ℕ := [0x4c5354ed39059334fd434dd41059994f54551d314d53b4e4164cd3f50d37504166753d515477942]
def raw21Word24Jobs154 : List ℕ := [0x3d4f43d99f3d4f43d9a02143]
def raw21Word24Jobs155 : List ℕ := [0x40156c0100401004012ecbb004010040100401004010080200802008020080200802008020080200802008029145]
def raw21Word24Jobs156 : List ℕ := [0x401004010040200802008022946]
def raw21Word24Jobs157 : List ℕ := [0x40100401004010040100401004010040100401004010080200802008020080200802008020080200802008029148]
def raw21Word24Jobs158 : List ℕ := [0x4c1344e938059324f9424d940059964f144519304d13a4e0164c93e50936500166693c51146794b]
def raw21Word24Jobs159 : List ℕ := [0x380e0380eb1ec6b22ca214c]
def raw21Word24Jobs160 : List ℕ := [0x380e5e40e038160380e0380e5e0420380e0381665c0e0380e0b0a65f82f0b0161284a0bc4b5f4420b82e0b81666c3c0f02ca14e]
def raw21Word24Jobs161 : List ℕ := [0x25c9b27c9d058992844725c9b27c9d0589928447414f]
def raw21Word24Jobs162 : List ℕ := [0x25c9b27c9d058992844725c9b27c9d058992844711c474981]
def raw21Word24Jobs163 : List ℕ := [0x180610646018419064192182,0x3d4f43d9a03d4f43d99f67da02984]
def raw21Word24Jobs164 : List ℕ := [0x48120481204812048120481304c1304c1304c1304cbf2f8135187]
def raw21Word24Jobs165 : List ℕ := [0x481204cbf2f8131988,0x2589a2789c05898280462589a2789c058982804611846498d]
def raw21Word24Jobs166 : List ℕ := [0x5204d5204d1344d198e,0x25c9b27c9d058992844725c9b27c9d058992844711c474990]
def raw21Word24Jobs167 : List ℕ := [0x3c0f03c0f03c1104411044bd2f0113193,0xc0300c0301194]
def raw21Word24Jobs168 : List ℕ := [0x3c0f03c0f03c0f03c0f03c11044110441104411044bd2f0115196]
def raw21Word24Jobs169 : List ℕ := [0x98260982609c2709ca3288272999]
def raw21Word24Jobs170 : List ℕ := [0x2589a2789c05898280462589a2789c058982804611846499c]
def raw21Word24Jobs171 : List ℕ := [0x18061064601841906419219d]
def raw21Word24Jobs172 : List ℕ := [0x1806106419018060641906460184190640701c1906419064190641959cf]
def raw21Word24Jobs173 : List ℕ := [0x2c0b0180602c0b02c0b02c0701c0b02c0b02c0b02c0b49d0]
def raw21Word24Jobs174 : List ℕ := [0x1a186614060198861c680c58e6340701d9063d8b631896283151d5]
def raw21Word24Jobs175 : List ℕ := [0x340d0340d0340d0340d0340d0340d0340d0340d0340d49d6]
def raw21Word24Jobs176 : List ℕ := [0xdcc932006018cb328370e0d53500701cd7358d0348ce33c3851db]
def raw21Word24Jobs177 : List ℕ := [0x324c80180632cca0dcd53500701cd7358d0348ce33c3849dc]
def raw21Word24Jobs178 : List ℕ := [0x1806106419018060641906460184190640701c1906419064190641959de]
def raw21Word24Jobs179 : List ℕ := [0xc0300c0300c0300c0300c0300c03031e1]
def raw21Word24Jobs180 : List ℕ := [0x1015c5815e588400d1695b56b5bd675943439e4,0xe4b12c8395204d1344d1344d29ea]
def raw21Word24Jobs181 : List ℕ := [0x2c0b02c0b02c0b02c0b21eb]
def raw21Word24Jobs182 : List ℕ := [0x2c0b0501402c0b054f302c0b02c0b02c06018063cc0b02c0b02c0b02c1a0680b02c1d3cc0b02c0b02c0b01c0701cf302c0b02c0b02c0b02c0bba1d]
def raw21Word24Jobs183 : List ℕ := [0x10040501401004054f1010040100401006018063c40401004010040101a068040101d3c404010040100401c0701cf101004010040100401004ba1e]
def raw21Word24Jobs184 : List ℕ := [0x340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d9a23]
def raw21Word24Jobs185 : List ℕ := [0xa4140a029054280a0e129006018a50a4e238c29068280a41d0a02838ca401c072942938ca578ca4774e38a29]
def raw21Word24Jobs186 : List ℕ := [0x2c1402c0b0540b02c0b02c060180b02c0b02c0b0680b02c1d02c0b02c0b01c0702c0b02c0b02c0b02c0b8a2c]
def raw21Word24Jobs187 : List ℕ := [0x340d5756157d635900d0356a5b96c5c168599714232]
def raw21Word24Jobs188 : List ℕ := [0x100401004050040101501004010040100601804010040100401004012040100481004010040100401c0701004010040100401004aa7a]
def raw21Word24Jobs189 : List ℕ := [0x501417c0bce4058500bc2f12c4c108657c04b058360bc65194a937c14108142a84b2a41505635194aa2a8e137d5301806018f7550a938af2b456]
def raw21Word24Jobs190 : List ℕ := [0xb12c50857]
def raw21Word24Jobs191 : List ℕ := [0x2f30400,0xba04b0,0x15304fe,0xba04bf,0x1540501,0x2ec053f,0xa90540,0x1540542,0x2350543,0x70545,0x70546,0x70548,0x153054b,0xdf054c,0x155054e,0xaa054f,0xaa0581,0x650582,0xf70584,0x2060587,0x1d0588,0xa9058d,0x4b058e,0xaa0590]
def raw21Word24Jobs192 : List ℕ := [0x1a0593,0x420594,0x2060596,0xdf0599,0xa9059c,0x65059d,0x6505cf,0x2f05d0,0x30305d5,0x30205d6,0x4b05db,0x1f105dc,0x6505de,0x3505e1,0x3505e4,0x4b05ea,0x2f05eb,0x2f061d,0x50061e,0x160623,0xe40629,0x2f062c,0x160632,0x50066b]
def raw21Word24Jobs193 : List ℕ := [0x50067a]
def raw21Word24Jobs194 : List ℕ := [0x40d4040130101004010048141a010040101d814f201004010040100401c0701cf2010040100401004010048c00]
def raw21Word24Jobs195 : List ℕ := [0x413004010360100401004050140100401015054f201004010040100401806018f201004010047c56]
def raw21Word24Jobs196 : List ℕ := [0x40457]
def raw21ChunkNode5791 : AssignmentTree 51 := raw21Word24Context5791.node ((raw21Word24Jobs194.map raw21Word24Context5791.tree)++((raw21Word24Jobs195.map raw21Word24Context5791.tree)++(raw21Word24Jobs196.map raw21Word24Context5791.tree)))
def raw21ChunkNode5790 : AssignmentTree 51 := raw21Word24Context5790.node [raw21ChunkNode5791]
def raw21ChunkNode5789 : AssignmentTree 51 := raw21Word24Context5789.node [raw21ChunkNode5790]
def raw21ChunkNode4524 : AssignmentTree 51 := raw21Word24Context4524.node ((raw21Word24Jobs191.map raw21Word24Context4524.tree)++((raw21Word24Jobs192.map raw21Word24Context4524.tree)++(raw21Word24Jobs193.map raw21Word24Context4524.tree)))
def raw21ChunkNode4523 : AssignmentTree 51 := raw21Word24Context4523.node ([raw21ChunkNode4524]++((raw21Word24Jobs189.map raw21Word24Context4523.tree)++(raw21Word24Jobs190.map raw21Word24Context4523.tree)))
def raw21ChunkNode4522 : AssignmentTree 51 := raw21Word24Context4522.node [raw21ChunkNode4523]
def raw21ChunkNode4521 : AssignmentTree 51 := raw21Word24Context4521.node [raw21ChunkNode4522]
def raw21ChunkNode4520 : AssignmentTree 51 := raw21Word24Context4520.node ((((([raw21ChunkNode4521]++(raw21Word24Jobs147.map raw21Word24Context4520.tree))++((raw21Word24Jobs148.map raw21Word24Context4520.tree)++((raw21Word24Jobs149.map raw21Word24Context4520.tree)++(raw21Word24Jobs150.map raw21Word24Context4520.tree))))++(((raw21Word24Jobs151.map raw21Word24Context4520.tree)++((raw21Word24Jobs152.map raw21Word24Context4520.tree)++(raw21Word24Jobs153.map raw21Word24Context4520.tree)))++((raw21Word24Jobs154.map raw21Word24Context4520.tree)++((raw21Word24Jobs155.map raw21Word24Context4520.tree)++(raw21Word24Jobs156.map raw21Word24Context4520.tree)))))++((((raw21Word24Jobs157.map raw21Word24Context4520.tree)++(raw21Word24Jobs158.map raw21Word24Context4520.tree))++((raw21Word24Jobs159.map raw21Word24Context4520.tree)++((raw21Word24Jobs160.map raw21Word24Context4520.tree)++(raw21Word24Jobs161.map raw21Word24Context4520.tree))))++(((raw21Word24Jobs162.map raw21Word24Context4520.tree)++((raw21Word24Jobs163.map raw21Word24Context4520.tree)++(raw21Word24Jobs164.map raw21Word24Context4520.tree)))++((raw21Word24Jobs165.map raw21Word24Context4520.tree)++((raw21Word24Jobs166.map raw21Word24Context4520.tree)++(raw21Word24Jobs167.map raw21Word24Context4520.tree))))))++(((((raw21Word24Jobs168.map raw21Word24Context4520.tree)++(raw21Word24Jobs169.map raw21Word24Context4520.tree))++((raw21Word24Jobs170.map raw21Word24Context4520.tree)++((raw21Word24Jobs171.map raw21Word24Context4520.tree)++(raw21Word24Jobs172.map raw21Word24Context4520.tree))))++(((raw21Word24Jobs173.map raw21Word24Context4520.tree)++((raw21Word24Jobs174.map raw21Word24Context4520.tree)++(raw21Word24Jobs175.map raw21Word24Context4520.tree)))++((raw21Word24Jobs176.map raw21Word24Context4520.tree)++((raw21Word24Jobs177.map raw21Word24Context4520.tree)++(raw21Word24Jobs178.map raw21Word24Context4520.tree)))))++((((raw21Word24Jobs179.map raw21Word24Context4520.tree)++(raw21Word24Jobs180.map raw21Word24Context4520.tree))++((raw21Word24Jobs181.map raw21Word24Context4520.tree)++((raw21Word24Jobs182.map raw21Word24Context4520.tree)++(raw21Word24Jobs183.map raw21Word24Context4520.tree))))++(((raw21Word24Jobs184.map raw21Word24Context4520.tree)++((raw21Word24Jobs185.map raw21Word24Context4520.tree)++(raw21Word24Jobs186.map raw21Word24Context4520.tree)))++((raw21Word24Jobs187.map raw21Word24Context4520.tree)++([raw21ChunkNode5789]++(raw21Word24Jobs188.map raw21Word24Context4520.tree)))))))
def raw21ChunkNode4519 : AssignmentTree 51 := raw21Word24Context4519.node (([raw21ChunkNode4520]++(raw21Word24Jobs143.map raw21Word24Context4519.tree))++((raw21Word24Jobs144.map raw21Word24Context4519.tree)++((raw21Word24Jobs145.map raw21Word24Context4519.tree)++(raw21Word24Jobs146.map raw21Word24Context4519.tree))))
def raw21ChunkNode4518 : AssignmentTree 51 := raw21Word24Context4518.node ([raw21ChunkNode4519]++(raw21Word24Jobs142.map raw21Word24Context4518.tree))
def raw21ChunkNode4517 : AssignmentTree 51 := raw21Word24Context4517.node (([raw21ChunkNode4518]++((raw21Word24Jobs136.map raw21Word24Context4517.tree)++(raw21Word24Jobs137.map raw21Word24Context4517.tree)))++(((raw21Word24Jobs138.map raw21Word24Context4517.tree)++(raw21Word24Jobs139.map raw21Word24Context4517.tree))++((raw21Word24Jobs140.map raw21Word24Context4517.tree)++(raw21Word24Jobs141.map raw21Word24Context4517.tree))))
def raw21ChunkNode3705 : AssignmentTree 51 := raw21Word24Context3705.node ((raw21Word24Jobs133.map raw21Word24Context3705.tree)++((raw21Word24Jobs134.map raw21Word24Context3705.tree)++(raw21Word24Jobs135.map raw21Word24Context3705.tree)))
def raw21ChunkNode3649 : AssignmentTree 51 := raw21Word24Context3649.node ((raw21Word24Jobs130.map raw21Word24Context3649.tree)++((raw21Word24Jobs131.map raw21Word24Context3649.tree)++(raw21Word24Jobs132.map raw21Word24Context3649.tree)))
def raw21ChunkNode3648 : AssignmentTree 51 := raw21Word24Context3648.node ([raw21ChunkNode3649]++([raw21ChunkNode3705]++(raw21Word24Jobs129.map raw21Word24Context3648.tree)))
def raw21ChunkNode3647 : AssignmentTree 51 := raw21Word24Context3647.node [raw21ChunkNode3648]
def raw21ChunkNode3646 : AssignmentTree 51 := raw21Word24Context3646.node [raw21ChunkNode3647]
def raw21ChunkNode3585 : AssignmentTree 51 := raw21Word24Context3585.node ((raw21Word24Jobs126.map raw21Word24Context3585.tree)++((raw21Word24Jobs127.map raw21Word24Context3585.tree)++(raw21Word24Jobs128.map raw21Word24Context3585.tree)))
def raw21ChunkNode3522 : AssignmentTree 51 := raw21Word24Context3522.node ((raw21Word24Jobs123.map raw21Word24Context3522.tree)++((raw21Word24Jobs124.map raw21Word24Context3522.tree)++(raw21Word24Jobs125.map raw21Word24Context3522.tree)))
def raw21ChunkNode3521 : AssignmentTree 51 := raw21Word24Context3521.node ([raw21ChunkNode3522]++([raw21ChunkNode3585]++(raw21Word24Jobs122.map raw21Word24Context3521.tree)))
def raw21ChunkNode3520 : AssignmentTree 51 := raw21Word24Context3520.node [raw21ChunkNode3521]
def raw21ChunkNode3519 : AssignmentTree 51 := raw21Word24Context3519.node [raw21ChunkNode3520]
def raw21ChunkNode3360 : AssignmentTree 51 := raw21Word24Context3360.node ((raw21Word24Jobs120.map raw21Word24Context3360.tree)++(raw21Word24Jobs121.map raw21Word24Context3360.tree))
def raw21ChunkNode3359 : AssignmentTree 51 := raw21Word24Context3359.node [raw21ChunkNode3360]
def raw21ChunkNode3358 : AssignmentTree 51 := raw21Word24Context3358.node [raw21ChunkNode3359]
def raw21ChunkNode3271 : AssignmentTree 51 := raw21Word24Context3271.node ((raw21Word24Jobs117.map raw21Word24Context3271.tree)++((raw21Word24Jobs118.map raw21Word24Context3271.tree)++(raw21Word24Jobs119.map raw21Word24Context3271.tree)))
def raw21ChunkNode3270 : AssignmentTree 51 := raw21Word24Context3270.node [raw21ChunkNode3271]
def raw21ChunkNode3269 : AssignmentTree 51 := raw21Word24Context3269.node [raw21ChunkNode3270]
def raw21ChunkNode3182 : AssignmentTree 51 := raw21Word24Context3182.node ((raw21Word24Jobs114.map raw21Word24Context3182.tree)++((raw21Word24Jobs115.map raw21Word24Context3182.tree)++(raw21Word24Jobs116.map raw21Word24Context3182.tree)))
def raw21ChunkNode3181 : AssignmentTree 51 := raw21Word24Context3181.node [raw21ChunkNode3182]
def raw21ChunkNode3180 : AssignmentTree 51 := raw21Word24Context3180.node [raw21ChunkNode3181]
def raw21ChunkNode3089 : AssignmentTree 51 := raw21Word24Context3089.node ((raw21Word24Jobs111.map raw21Word24Context3089.tree)++((raw21Word24Jobs112.map raw21Word24Context3089.tree)++(raw21Word24Jobs113.map raw21Word24Context3089.tree)))
def raw21ChunkNode3088 : AssignmentTree 51 := raw21Word24Context3088.node [raw21ChunkNode3089]
def raw21ChunkNode3087 : AssignmentTree 51 := raw21Word24Context3087.node [raw21ChunkNode3088]
def raw21ChunkNode3000 : AssignmentTree 51 := raw21Word24Context3000.node ((raw21Word24Jobs108.map raw21Word24Context3000.tree)++((raw21Word24Jobs109.map raw21Word24Context3000.tree)++(raw21Word24Jobs110.map raw21Word24Context3000.tree)))
def raw21ChunkNode2999 : AssignmentTree 51 := raw21Word24Context2999.node [raw21ChunkNode3000]
def raw21ChunkNode2998 : AssignmentTree 51 := raw21Word24Context2998.node [raw21ChunkNode2999]
def raw21ChunkNode2911 : AssignmentTree 51 := raw21Word24Context2911.node ((raw21Word24Jobs105.map raw21Word24Context2911.tree)++((raw21Word24Jobs106.map raw21Word24Context2911.tree)++(raw21Word24Jobs107.map raw21Word24Context2911.tree)))
def raw21ChunkNode2910 : AssignmentTree 51 := raw21Word24Context2910.node [raw21ChunkNode2911]
def raw21ChunkNode2909 : AssignmentTree 51 := raw21Word24Context2909.node [raw21ChunkNode2910]
def raw21ChunkNode2585 : AssignmentTree 51 := raw21Word24Context2585.node ((raw21Word24Jobs103.map raw21Word24Context2585.tree)++(raw21Word24Jobs104.map raw21Word24Context2585.tree))
def raw21ChunkNode2584 : AssignmentTree 51 := raw21Word24Context2584.node [raw21ChunkNode2585]
def raw21ChunkNode2583 : AssignmentTree 51 := raw21Word24Context2583.node [raw21ChunkNode2584]
def raw21ChunkNode2530 : AssignmentTree 51 := raw21Word24Context2530.node ((raw21Word24Jobs101.map raw21Word24Context2530.tree)++(raw21Word24Jobs102.map raw21Word24Context2530.tree))
def raw21ChunkNode2529 : AssignmentTree 51 := raw21Word24Context2529.node [raw21ChunkNode2530]
def raw21ChunkNode2528 : AssignmentTree 51 := raw21Word24Context2528.node [raw21ChunkNode2529]
def raw21ChunkNode2471 : AssignmentTree 51 := raw21Word24Context2471.node ((raw21Word24Jobs99.map raw21Word24Context2471.tree)++(raw21Word24Jobs100.map raw21Word24Context2471.tree))
def raw21ChunkNode2470 : AssignmentTree 51 := raw21Word24Context2470.node [raw21ChunkNode2471]
def raw21ChunkNode2469 : AssignmentTree 51 := raw21Word24Context2469.node [raw21ChunkNode2470]
def raw21ChunkNode1539 : AssignmentTree 51 := raw21Word24Context1539.node ((raw21Word24Jobs97.map raw21Word24Context1539.tree)++(raw21Word24Jobs98.map raw21Word24Context1539.tree))
def raw21ChunkNode1538 : AssignmentTree 51 := raw21Word24Context1538.node [raw21ChunkNode1539]
def raw21ChunkNode1537 : AssignmentTree 51 := raw21Word24Context1537.node [raw21ChunkNode1538]
def raw21ChunkNode1214 : AssignmentTree 51 := raw21Word24Context1214.node ((raw21Word24Jobs95.map raw21Word24Context1214.tree)++(raw21Word24Jobs96.map raw21Word24Context1214.tree))
def raw21ChunkNode1213 : AssignmentTree 51 := raw21Word24Context1213.node [raw21ChunkNode1214]
def raw21ChunkNode1212 : AssignmentTree 51 := raw21Word24Context1212.node [raw21ChunkNode1213]
def raw21ChunkNode959 : AssignmentTree 51 := raw21Word24Context959.node ((raw21Word24Jobs93.map raw21Word24Context959.tree)++(raw21Word24Jobs94.map raw21Word24Context959.tree))
def raw21ChunkNode958 : AssignmentTree 51 := raw21Word24Context958.node [raw21ChunkNode959]
def raw21ChunkNode957 : AssignmentTree 51 := raw21Word24Context957.node [raw21ChunkNode958]
def raw21ChunkNode861 : AssignmentTree 51 := raw21Word24Context861.node ((raw21Word24Jobs91.map raw21Word24Context861.tree)++(raw21Word24Jobs92.map raw21Word24Context861.tree))
def raw21ChunkNode860 : AssignmentTree 51 := raw21Word24Context860.node [raw21ChunkNode861]
def raw21ChunkNode859 : AssignmentTree 51 := raw21Word24Context859.node [raw21ChunkNode860]
def raw21ChunkNode739 : AssignmentTree 51 := raw21Word24Context739.node ((raw21Word24Jobs89.map raw21Word24Context739.tree)++(raw21Word24Jobs90.map raw21Word24Context739.tree))
def raw21ChunkNode738 : AssignmentTree 51 := raw21Word24Context738.node [raw21ChunkNode739]
def raw21ChunkNode737 : AssignmentTree 51 := raw21Word24Context737.node [raw21ChunkNode738]
def raw21ChunkNode617 : AssignmentTree 51 := raw21Word24Context617.node ((raw21Word24Jobs87.map raw21Word24Context617.tree)++(raw21Word24Jobs88.map raw21Word24Context617.tree))
def raw21ChunkNode616 : AssignmentTree 51 := raw21Word24Context616.node [raw21ChunkNode617]
def raw21ChunkNode615 : AssignmentTree 51 := raw21Word24Context615.node [raw21ChunkNode616]
def raw21ChunkNode519 : AssignmentTree 51 := raw21Word24Context519.node ((raw21Word24Jobs85.map raw21Word24Context519.tree)++(raw21Word24Jobs86.map raw21Word24Context519.tree))
def raw21ChunkNode518 : AssignmentTree 51 := raw21Word24Context518.node [raw21ChunkNode519]
def raw21ChunkNode517 : AssignmentTree 51 := raw21Word24Context517.node [raw21ChunkNode518]
def raw21ChunkNode375 : AssignmentTree 51 := raw21Word24Context375.node ((raw21Word24Jobs83.map raw21Word24Context375.tree)++(raw21Word24Jobs84.map raw21Word24Context375.tree))
def raw21ChunkNode374 : AssignmentTree 51 := raw21Word24Context374.node [raw21ChunkNode375]
def raw21ChunkNode373 : AssignmentTree 51 := raw21Word24Context373.node [raw21ChunkNode374]
def raw21ChunkNode274 : AssignmentTree 51 := raw21Word24Context274.node ((raw21Word24Jobs80.map raw21Word24Context274.tree)++((raw21Word24Jobs81.map raw21Word24Context274.tree)++(raw21Word24Jobs82.map raw21Word24Context274.tree)))
def raw21ChunkNode273 : AssignmentTree 51 := raw21Word24Context273.node [raw21ChunkNode274]
def raw21ChunkNode272 : AssignmentTree 51 := raw21Word24Context272.node [raw21ChunkNode273]
def raw21ChunkNode271 : AssignmentTree 51 := raw21Word24Context271.node [raw21ChunkNode272]
def raw21ChunkNode172 : AssignmentTree 51 := raw21Word24Context172.node ((raw21Word24Jobs77.map raw21Word24Context172.tree)++((raw21Word24Jobs78.map raw21Word24Context172.tree)++(raw21Word24Jobs79.map raw21Word24Context172.tree)))
def raw21ChunkNode171 : AssignmentTree 51 := raw21Word24Context171.node [raw21ChunkNode172]
def raw21ChunkNode170 : AssignmentTree 51 := raw21Word24Context170.node [raw21ChunkNode171]
def raw21ChunkNode169 : AssignmentTree 51 := raw21Word24Context169.node [raw21ChunkNode170]
def raw21ChunkNode86 : AssignmentTree 51 := raw21Word24Context86.node (((raw21Word24Jobs73.map raw21Word24Context86.tree)++(raw21Word24Jobs74.map raw21Word24Context86.tree))++((raw21Word24Jobs75.map raw21Word24Context86.tree)++(raw21Word24Jobs76.map raw21Word24Context86.tree)))
def raw21ChunkNode8 : AssignmentTree 51 := raw21Word24Context8.node (((raw21Word24Jobs69.map raw21Word24Context8.tree)++(raw21Word24Jobs70.map raw21Word24Context8.tree))++((raw21Word24Jobs71.map raw21Word24Context8.tree)++(raw21Word24Jobs72.map raw21Word24Context8.tree)))
def raw21ChunkNode7 : AssignmentTree 51 := raw21Word24Context7.node ([raw21ChunkNode8]++([raw21ChunkNode86]++(raw21Word24Jobs68.map raw21Word24Context7.tree)))
def raw21ChunkNode6 : AssignmentTree 51 := raw21Word24Context6.node [raw21ChunkNode7]
def raw21ChunkNode5 : AssignmentTree 51 := raw21Word24Context5.node [raw21ChunkNode6]
def raw21ChunkNode4 : AssignmentTree 51 := raw21Word24Context4.node (((((([raw21ChunkNode5]++[raw21ChunkNode169])++((raw21Word24Jobs13.map raw21Word24Context4.tree)++[raw21ChunkNode271]))++(((raw21Word24Jobs14.map raw21Word24Context4.tree)++[raw21ChunkNode373])++((raw21Word24Jobs15.map raw21Word24Context4.tree)++([raw21ChunkNode517]++(raw21Word24Jobs16.map raw21Word24Context4.tree)))))++((([raw21ChunkNode615]++(raw21Word24Jobs17.map raw21Word24Context4.tree))++([raw21ChunkNode737]++((raw21Word24Jobs18.map raw21Word24Context4.tree)++[raw21ChunkNode859])))++(((raw21Word24Jobs19.map raw21Word24Context4.tree)++[raw21ChunkNode957])++((raw21Word24Jobs20.map raw21Word24Context4.tree)++((raw21Word24Jobs21.map raw21Word24Context4.tree)++(raw21Word24Jobs22.map raw21Word24Context4.tree))))))++(((((raw21Word24Jobs23.map raw21Word24Context4.tree)++[raw21ChunkNode1212])++((raw21Word24Jobs24.map raw21Word24Context4.tree)++(raw21Word24Jobs25.map raw21Word24Context4.tree)))++(((raw21Word24Jobs26.map raw21Word24Context4.tree)++(raw21Word24Jobs27.map raw21Word24Context4.tree))++((raw21Word24Jobs28.map raw21Word24Context4.tree)++((raw21Word24Jobs29.map raw21Word24Context4.tree)++(raw21Word24Jobs30.map raw21Word24Context4.tree)))))++((((raw21Word24Jobs31.map raw21Word24Context4.tree)++[raw21ChunkNode1537])++((raw21Word24Jobs32.map raw21Word24Context4.tree)++((raw21Word24Jobs33.map raw21Word24Context4.tree)++(raw21Word24Jobs34.map raw21Word24Context4.tree))))++(((raw21Word24Jobs35.map raw21Word24Context4.tree)++(raw21Word24Jobs36.map raw21Word24Context4.tree))++((raw21Word24Jobs37.map raw21Word24Context4.tree)++((raw21Word24Jobs38.map raw21Word24Context4.tree)++(raw21Word24Jobs39.map raw21Word24Context4.tree)))))))++((((((raw21Word24Jobs40.map raw21Word24Context4.tree)++(raw21Word24Jobs41.map raw21Word24Context4.tree))++((raw21Word24Jobs42.map raw21Word24Context4.tree)++(raw21Word24Jobs43.map raw21Word24Context4.tree)))++(((raw21Word24Jobs44.map raw21Word24Context4.tree)++(raw21Word24Jobs45.map raw21Word24Context4.tree))++((raw21Word24Jobs46.map raw21Word24Context4.tree)++((raw21Word24Jobs47.map raw21Word24Context4.tree)++(raw21Word24Jobs48.map raw21Word24Context4.tree)))))++((((raw21Word24Jobs49.map raw21Word24Context4.tree)++(raw21Word24Jobs50.map raw21Word24Context4.tree))++((raw21Word24Jobs51.map raw21Word24Context4.tree)++((raw21Word24Jobs52.map raw21Word24Context4.tree)++(raw21Word24Jobs53.map raw21Word24Context4.tree))))++(((raw21Word24Jobs54.map raw21Word24Context4.tree)++(raw21Word24Jobs55.map raw21Word24Context4.tree))++((raw21Word24Jobs56.map raw21Word24Context4.tree)++((raw21Word24Jobs57.map raw21Word24Context4.tree)++(raw21Word24Jobs58.map raw21Word24Context4.tree))))))++(((([raw21ChunkNode2469]++[raw21ChunkNode2528])++([raw21ChunkNode2583]++((raw21Word24Jobs59.map raw21Word24Context4.tree)++(raw21Word24Jobs60.map raw21Word24Context4.tree))))++(((raw21Word24Jobs61.map raw21Word24Context4.tree)++(raw21Word24Jobs62.map raw21Word24Context4.tree))++((raw21Word24Jobs63.map raw21Word24Context4.tree)++((raw21Word24Jobs64.map raw21Word24Context4.tree)++(raw21Word24Jobs65.map raw21Word24Context4.tree)))))++((([raw21ChunkNode2909]++[raw21ChunkNode2998])++([raw21ChunkNode3087]++([raw21ChunkNode3180]++[raw21ChunkNode3269])))++(([raw21ChunkNode3358]++(raw21Word24Jobs66.map raw21Word24Context4.tree))++((raw21Word24Jobs67.map raw21Word24Context4.tree)++([raw21ChunkNode3519]++[raw21ChunkNode3646])))))))
def raw21ChunkNode3 : AssignmentTree 51 := raw21Word24Context3.node (([raw21ChunkNode4]++(raw21Word24Jobs9.map raw21Word24Context3.tree))++((raw21Word24Jobs10.map raw21Word24Context3.tree)++((raw21Word24Jobs11.map raw21Word24Context3.tree)++(raw21Word24Jobs12.map raw21Word24Context3.tree))))
def raw21ChunkNode2 : AssignmentTree 51 := raw21Word24Context2.node ([raw21ChunkNode3]++(raw21Word24Jobs8.map raw21Word24Context2.tree))
def raw21ChunkNode1 : AssignmentTree 51 := raw21Word24Context1.node ((([raw21ChunkNode2]++(raw21Word24Jobs1.map raw21Word24Context1.tree))++((raw21Word24Jobs2.map raw21Word24Context1.tree)++(raw21Word24Jobs3.map raw21Word24Context1.tree)))++(((raw21Word24Jobs4.map raw21Word24Context1.tree)++(raw21Word24Jobs5.map raw21Word24Context1.tree))++((raw21Word24Jobs6.map raw21Word24Context1.tree)++(raw21Word24Jobs7.map raw21Word24Context1.tree))))
def raw21ChunkNode0 : AssignmentTree 51 := raw21Word24Context0.node ([raw21ChunkNode1]++([raw21ChunkNode4517]++(raw21Word24Jobs0.map raw21Word24Context0.tree)))
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw21_chunk_root_eq : raw21ChunkNode0.assignment=raw21ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw21_chunk_children_0 : raw21Word24Context0.c raw21ChunkNode0.children=true := by decide +kernel
theorem raw21_chunk_children_1 : raw21Word24Context1.c raw21ChunkNode1.children=true := by decide +kernel
theorem raw21_chunk_children_2 : raw21Word24Context2.c raw21ChunkNode2.children=true := by decide +kernel
theorem raw21_chunk_children_3 : raw21Word24Context3.c raw21ChunkNode3.children=true := by decide +kernel
theorem raw21_chunk_children_4 : raw21Word24Context4.c raw21ChunkNode4.children=true := by decide +kernel
theorem raw21_chunk_children_5 : raw21Word24Context5.c raw21ChunkNode5.children=true := by decide +kernel
theorem raw21_chunk_children_6 : raw21Word24Context6.c raw21ChunkNode6.children=true := by decide +kernel
theorem raw21_chunk_children_7 : raw21Word24Context7.c raw21ChunkNode7.children=true := by decide +kernel
theorem raw21_chunk_children_8 : raw21Word24Context8.c raw21ChunkNode8.children=true := by decide +kernel
theorem raw21_chunk_children_86 : raw21Word24Context86.c raw21ChunkNode86.children=true := by decide +kernel
theorem raw21_chunk_children_169 : raw21Word24Context169.c raw21ChunkNode169.children=true := by decide +kernel
theorem raw21_chunk_children_170 : raw21Word24Context170.c raw21ChunkNode170.children=true := by decide +kernel
theorem raw21_chunk_children_171 : raw21Word24Context171.c raw21ChunkNode171.children=true := by decide +kernel
theorem raw21_chunk_children_172 : raw21Word24Context172.c raw21ChunkNode172.children=true := by decide +kernel
theorem raw21_chunk_children_271 : raw21Word24Context271.c raw21ChunkNode271.children=true := by decide +kernel
theorem raw21_chunk_children_272 : raw21Word24Context272.c raw21ChunkNode272.children=true := by decide +kernel
theorem raw21_chunk_children_273 : raw21Word24Context273.c raw21ChunkNode273.children=true := by decide +kernel
theorem raw21_chunk_children_274 : raw21Word24Context274.c raw21ChunkNode274.children=true := by decide +kernel
theorem raw21_chunk_children_373 : raw21Word24Context373.c raw21ChunkNode373.children=true := by decide +kernel
theorem raw21_chunk_children_374 : raw21Word24Context374.c raw21ChunkNode374.children=true := by decide +kernel
theorem raw21_chunk_children_375 : raw21Word24Context375.c raw21ChunkNode375.children=true := by decide +kernel
theorem raw21_chunk_children_517 : raw21Word24Context517.c raw21ChunkNode517.children=true := by decide +kernel
theorem raw21_chunk_children_518 : raw21Word24Context518.c raw21ChunkNode518.children=true := by decide +kernel
theorem raw21_chunk_children_519 : raw21Word24Context519.c raw21ChunkNode519.children=true := by decide +kernel
theorem raw21_chunk_children_615 : raw21Word24Context615.c raw21ChunkNode615.children=true := by decide +kernel
theorem raw21_chunk_children_616 : raw21Word24Context616.c raw21ChunkNode616.children=true := by decide +kernel
theorem raw21_chunk_children_617 : raw21Word24Context617.c raw21ChunkNode617.children=true := by decide +kernel
theorem raw21_chunk_children_737 : raw21Word24Context737.c raw21ChunkNode737.children=true := by decide +kernel
theorem raw21_chunk_children_738 : raw21Word24Context738.c raw21ChunkNode738.children=true := by decide +kernel
theorem raw21_chunk_children_739 : raw21Word24Context739.c raw21ChunkNode739.children=true := by decide +kernel
theorem raw21_chunk_children_859 : raw21Word24Context859.c raw21ChunkNode859.children=true := by decide +kernel
theorem raw21_chunk_children_860 : raw21Word24Context860.c raw21ChunkNode860.children=true := by decide +kernel
theorem raw21_chunk_children_861 : raw21Word24Context861.c raw21ChunkNode861.children=true := by decide +kernel
theorem raw21_chunk_children_957 : raw21Word24Context957.c raw21ChunkNode957.children=true := by decide +kernel
theorem raw21_chunk_children_958 : raw21Word24Context958.c raw21ChunkNode958.children=true := by decide +kernel
theorem raw21_chunk_children_959 : raw21Word24Context959.c raw21ChunkNode959.children=true := by decide +kernel
theorem raw21_chunk_children_1212 : raw21Word24Context1212.c raw21ChunkNode1212.children=true := by decide +kernel
theorem raw21_chunk_children_1213 : raw21Word24Context1213.c raw21ChunkNode1213.children=true := by decide +kernel
theorem raw21_chunk_children_1214 : raw21Word24Context1214.c raw21ChunkNode1214.children=true := by decide +kernel
theorem raw21_chunk_children_1537 : raw21Word24Context1537.c raw21ChunkNode1537.children=true := by decide +kernel
theorem raw21_chunk_children_1538 : raw21Word24Context1538.c raw21ChunkNode1538.children=true := by decide +kernel
theorem raw21_chunk_children_1539 : raw21Word24Context1539.c raw21ChunkNode1539.children=true := by decide +kernel
theorem raw21_chunk_children_2469 : raw21Word24Context2469.c raw21ChunkNode2469.children=true := by decide +kernel
theorem raw21_chunk_children_2470 : raw21Word24Context2470.c raw21ChunkNode2470.children=true := by decide +kernel
theorem raw21_chunk_children_2471 : raw21Word24Context2471.c raw21ChunkNode2471.children=true := by decide +kernel
theorem raw21_chunk_children_2528 : raw21Word24Context2528.c raw21ChunkNode2528.children=true := by decide +kernel
theorem raw21_chunk_children_2529 : raw21Word24Context2529.c raw21ChunkNode2529.children=true := by decide +kernel
theorem raw21_chunk_children_2530 : raw21Word24Context2530.c raw21ChunkNode2530.children=true := by decide +kernel
theorem raw21_chunk_children_2583 : raw21Word24Context2583.c raw21ChunkNode2583.children=true := by decide +kernel
theorem raw21_chunk_children_2584 : raw21Word24Context2584.c raw21ChunkNode2584.children=true := by decide +kernel
theorem raw21_chunk_children_2585 : raw21Word24Context2585.c raw21ChunkNode2585.children=true := by decide +kernel
theorem raw21_chunk_children_2909 : raw21Word24Context2909.c raw21ChunkNode2909.children=true := by decide +kernel
theorem raw21_chunk_children_2910 : raw21Word24Context2910.c raw21ChunkNode2910.children=true := by decide +kernel
theorem raw21_chunk_children_2911 : raw21Word24Context2911.c raw21ChunkNode2911.children=true := by decide +kernel
theorem raw21_chunk_children_2998 : raw21Word24Context2998.c raw21ChunkNode2998.children=true := by decide +kernel
theorem raw21_chunk_children_2999 : raw21Word24Context2999.c raw21ChunkNode2999.children=true := by decide +kernel
theorem raw21_chunk_children_3000 : raw21Word24Context3000.c raw21ChunkNode3000.children=true := by decide +kernel
theorem raw21_chunk_children_3087 : raw21Word24Context3087.c raw21ChunkNode3087.children=true := by decide +kernel
theorem raw21_chunk_children_3088 : raw21Word24Context3088.c raw21ChunkNode3088.children=true := by decide +kernel
theorem raw21_chunk_children_3089 : raw21Word24Context3089.c raw21ChunkNode3089.children=true := by decide +kernel
theorem raw21_chunk_children_3180 : raw21Word24Context3180.c raw21ChunkNode3180.children=true := by decide +kernel
theorem raw21_chunk_children_3181 : raw21Word24Context3181.c raw21ChunkNode3181.children=true := by decide +kernel
theorem raw21_chunk_children_3182 : raw21Word24Context3182.c raw21ChunkNode3182.children=true := by decide +kernel
theorem raw21_chunk_children_3269 : raw21Word24Context3269.c raw21ChunkNode3269.children=true := by decide +kernel
theorem raw21_chunk_children_3270 : raw21Word24Context3270.c raw21ChunkNode3270.children=true := by decide +kernel
theorem raw21_chunk_children_3271 : raw21Word24Context3271.c raw21ChunkNode3271.children=true := by decide +kernel
theorem raw21_chunk_children_3358 : raw21Word24Context3358.c raw21ChunkNode3358.children=true := by decide +kernel
theorem raw21_chunk_children_3359 : raw21Word24Context3359.c raw21ChunkNode3359.children=true := by decide +kernel
theorem raw21_chunk_children_3360 : raw21Word24Context3360.c raw21ChunkNode3360.children=true := by decide +kernel
theorem raw21_chunk_children_3519 : raw21Word24Context3519.c raw21ChunkNode3519.children=true := by decide +kernel
theorem raw21_chunk_children_3520 : raw21Word24Context3520.c raw21ChunkNode3520.children=true := by decide +kernel
theorem raw21_chunk_children_3521 : raw21Word24Context3521.c raw21ChunkNode3521.children=true := by decide +kernel
theorem raw21_chunk_children_3522 : raw21Word24Context3522.c raw21ChunkNode3522.children=true := by decide +kernel
theorem raw21_chunk_children_3585 : raw21Word24Context3585.c raw21ChunkNode3585.children=true := by decide +kernel
theorem raw21_chunk_children_3646 : raw21Word24Context3646.c raw21ChunkNode3646.children=true := by decide +kernel
theorem raw21_chunk_children_3647 : raw21Word24Context3647.c raw21ChunkNode3647.children=true := by decide +kernel
theorem raw21_chunk_children_3648 : raw21Word24Context3648.c raw21ChunkNode3648.children=true := by decide +kernel
theorem raw21_chunk_children_3649 : raw21Word24Context3649.c raw21ChunkNode3649.children=true := by decide +kernel
theorem raw21_chunk_children_3705 : raw21Word24Context3705.c raw21ChunkNode3705.children=true := by decide +kernel
theorem raw21_chunk_children_4517 : raw21Word24Context4517.c raw21ChunkNode4517.children=true := by decide +kernel
theorem raw21_chunk_children_4518 : raw21Word24Context4518.c raw21ChunkNode4518.children=true := by decide +kernel
theorem raw21_chunk_children_4519 : raw21Word24Context4519.c raw21ChunkNode4519.children=true := by decide +kernel
theorem raw21_chunk_children_4520 : raw21Word24Context4520.c raw21ChunkNode4520.children=true := by decide +kernel
theorem raw21_chunk_children_4521 : raw21Word24Context4521.c raw21ChunkNode4521.children=true := by decide +kernel
theorem raw21_chunk_children_4522 : raw21Word24Context4522.c raw21ChunkNode4522.children=true := by decide +kernel
theorem raw21_chunk_children_4523 : raw21Word24Context4523.c raw21ChunkNode4523.children=true := by decide +kernel
theorem raw21_chunk_children_4524 : raw21Word24Context4524.c raw21ChunkNode4524.children=true := by decide +kernel
theorem raw21_chunk_children_5789 : raw21Word24Context5789.c raw21ChunkNode5789.children=true := by decide +kernel
theorem raw21_chunk_children_5790 : raw21Word24Context5790.c raw21ChunkNode5790.children=true := by decide +kernel
theorem raw21_chunk_children_5791 : raw21Word24Context5791.c raw21ChunkNode5791.children=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw21_word_checked_0 : raw21Word24Context0.check raw21Word24Jobs0=true := by decide +kernel
theorem raw21_word_checked_1 : raw21Word24Context1.check raw21Word24Jobs1=true := by decide +kernel
theorem raw21_word_checked_2 : raw21Word24Context1.check raw21Word24Jobs2=true := by decide +kernel
theorem raw21_word_checked_3 : raw21Word24Context1.check raw21Word24Jobs3=true := by decide +kernel
theorem raw21_word_checked_4 : raw21Word24Context1.check raw21Word24Jobs4=true := by decide +kernel
theorem raw21_word_checked_5 : raw21Word24Context1.check raw21Word24Jobs5=true := by decide +kernel
theorem raw21_word_checked_6 : raw21Word24Context1.check raw21Word24Jobs6=true := by decide +kernel
theorem raw21_word_checked_7 : raw21Word24Context1.check raw21Word24Jobs7=true := by decide +kernel
theorem raw21_word_checked_8 : raw21Word24Context2.check raw21Word24Jobs8=true := by decide +kernel
theorem raw21_word_checked_9 : raw21Word24Context3.check raw21Word24Jobs9=true := by decide +kernel
theorem raw21_word_checked_10 : raw21Word24Context3.check raw21Word24Jobs10=true := by decide +kernel
theorem raw21_word_checked_11 : raw21Word24Context3.check raw21Word24Jobs11=true := by decide +kernel
theorem raw21_word_checked_12 : raw21Word24Context3.check raw21Word24Jobs12=true := by decide +kernel
theorem raw21_word_checked_13 : raw21Word24Context4.check raw21Word24Jobs13=true := by decide +kernel
theorem raw21_word_checked_14 : raw21Word24Context4.check raw21Word24Jobs14=true := by decide +kernel
theorem raw21_word_checked_15 : raw21Word24Context4.check raw21Word24Jobs15=true := by decide +kernel
theorem raw21_word_checked_16 : raw21Word24Context4.check raw21Word24Jobs16=true := by decide +kernel
theorem raw21_word_checked_17 : raw21Word24Context4.check raw21Word24Jobs17=true := by decide +kernel
theorem raw21_word_checked_18 : raw21Word24Context4.check raw21Word24Jobs18=true := by decide +kernel
theorem raw21_word_checked_19 : raw21Word24Context4.check raw21Word24Jobs19=true := by decide +kernel
theorem raw21_word_checked_20 : raw21Word24Context4.check raw21Word24Jobs20=true := by decide +kernel
theorem raw21_word_checked_21 : raw21Word24Context4.check raw21Word24Jobs21=true := by decide +kernel
theorem raw21_word_checked_22 : raw21Word24Context4.check raw21Word24Jobs22=true := by decide +kernel
theorem raw21_word_checked_23 : raw21Word24Context4.check raw21Word24Jobs23=true := by decide +kernel
theorem raw21_word_checked_24 : raw21Word24Context4.check raw21Word24Jobs24=true := by decide +kernel
theorem raw21_word_checked_25 : raw21Word24Context4.check raw21Word24Jobs25=true := by decide +kernel
theorem raw21_word_checked_26 : raw21Word24Context4.check raw21Word24Jobs26=true := by decide +kernel
theorem raw21_word_checked_27 : raw21Word24Context4.check raw21Word24Jobs27=true := by decide +kernel
theorem raw21_word_checked_28 : raw21Word24Context4.check raw21Word24Jobs28=true := by decide +kernel
theorem raw21_word_checked_29 : raw21Word24Context4.check raw21Word24Jobs29=true := by decide +kernel
theorem raw21_word_checked_30 : raw21Word24Context4.check raw21Word24Jobs30=true := by decide +kernel
theorem raw21_word_checked_31 : raw21Word24Context4.check raw21Word24Jobs31=true := by decide +kernel
theorem raw21_word_checked_32 : raw21Word24Context4.check raw21Word24Jobs32=true := by decide +kernel
theorem raw21_word_checked_33 : raw21Word24Context4.check raw21Word24Jobs33=true := by decide +kernel
theorem raw21_word_checked_34 : raw21Word24Context4.check raw21Word24Jobs34=true := by decide +kernel
theorem raw21_word_checked_35 : raw21Word24Context4.check raw21Word24Jobs35=true := by decide +kernel
theorem raw21_word_checked_36 : raw21Word24Context4.check raw21Word24Jobs36=true := by decide +kernel
theorem raw21_word_checked_37 : raw21Word24Context4.check raw21Word24Jobs37=true := by decide +kernel
theorem raw21_word_checked_38 : raw21Word24Context4.check raw21Word24Jobs38=true := by decide +kernel
theorem raw21_word_checked_39 : raw21Word24Context4.check raw21Word24Jobs39=true := by decide +kernel
theorem raw21_word_checked_40 : raw21Word24Context4.check raw21Word24Jobs40=true := by decide +kernel
theorem raw21_word_checked_41 : raw21Word24Context4.check raw21Word24Jobs41=true := by decide +kernel
theorem raw21_word_checked_42 : raw21Word24Context4.check raw21Word24Jobs42=true := by decide +kernel
theorem raw21_word_checked_43 : raw21Word24Context4.check raw21Word24Jobs43=true := by decide +kernel
theorem raw21_word_checked_44 : raw21Word24Context4.check raw21Word24Jobs44=true := by decide +kernel
theorem raw21_word_checked_45 : raw21Word24Context4.check raw21Word24Jobs45=true := by decide +kernel
theorem raw21_word_checked_46 : raw21Word24Context4.check raw21Word24Jobs46=true := by decide +kernel
theorem raw21_word_checked_47 : raw21Word24Context4.check raw21Word24Jobs47=true := by decide +kernel
theorem raw21_word_checked_48 : raw21Word24Context4.check raw21Word24Jobs48=true := by decide +kernel
theorem raw21_word_checked_49 : raw21Word24Context4.check raw21Word24Jobs49=true := by decide +kernel
theorem raw21_word_checked_50 : raw21Word24Context4.check raw21Word24Jobs50=true := by decide +kernel
theorem raw21_word_checked_51 : raw21Word24Context4.check raw21Word24Jobs51=true := by decide +kernel
theorem raw21_word_checked_52 : raw21Word24Context4.check raw21Word24Jobs52=true := by decide +kernel
theorem raw21_word_checked_53 : raw21Word24Context4.check raw21Word24Jobs53=true := by decide +kernel
theorem raw21_word_checked_54 : raw21Word24Context4.check raw21Word24Jobs54=true := by decide +kernel
theorem raw21_word_checked_55 : raw21Word24Context4.check raw21Word24Jobs55=true := by decide +kernel
theorem raw21_word_checked_56 : raw21Word24Context4.check raw21Word24Jobs56=true := by decide +kernel
theorem raw21_word_checked_57 : raw21Word24Context4.check raw21Word24Jobs57=true := by decide +kernel
theorem raw21_word_checked_58 : raw21Word24Context4.check raw21Word24Jobs58=true := by decide +kernel
theorem raw21_word_checked_59 : raw21Word24Context4.check raw21Word24Jobs59=true := by decide +kernel
theorem raw21_word_checked_60 : raw21Word24Context4.check raw21Word24Jobs60=true := by decide +kernel
theorem raw21_word_checked_61 : raw21Word24Context4.check raw21Word24Jobs61=true := by decide +kernel
theorem raw21_word_checked_62 : raw21Word24Context4.check raw21Word24Jobs62=true := by decide +kernel
theorem raw21_word_checked_63 : raw21Word24Context4.check raw21Word24Jobs63=true := by decide +kernel
theorem raw21_word_checked_64 : raw21Word24Context4.check raw21Word24Jobs64=true := by decide +kernel
theorem raw21_word_checked_65 : raw21Word24Context4.check raw21Word24Jobs65=true := by decide +kernel
theorem raw21_word_checked_66 : raw21Word24Context4.check raw21Word24Jobs66=true := by decide +kernel
theorem raw21_word_checked_67 : raw21Word24Context4.check raw21Word24Jobs67=true := by decide +kernel
theorem raw21_word_checked_68 : raw21Word24Context7.check raw21Word24Jobs68=true := by decide +kernel
theorem raw21_word_checked_69 : raw21Word24Context8.check raw21Word24Jobs69=true := by decide +kernel
theorem raw21_word_checked_70 : raw21Word24Context8.check raw21Word24Jobs70=true := by decide +kernel
theorem raw21_word_checked_71 : raw21Word24Context8.check raw21Word24Jobs71=true := by decide +kernel
theorem raw21_word_checked_72 : raw21Word24Context8.check raw21Word24Jobs72=true := by decide +kernel
theorem raw21_word_checked_73 : raw21Word24Context86.check raw21Word24Jobs73=true := by decide +kernel
theorem raw21_word_checked_74 : raw21Word24Context86.check raw21Word24Jobs74=true := by decide +kernel
theorem raw21_word_checked_75 : raw21Word24Context86.check raw21Word24Jobs75=true := by decide +kernel
theorem raw21_word_checked_76 : raw21Word24Context86.check raw21Word24Jobs76=true := by decide +kernel
theorem raw21_word_checked_77 : raw21Word24Context172.check raw21Word24Jobs77=true := by decide +kernel
theorem raw21_word_checked_78 : raw21Word24Context172.check raw21Word24Jobs78=true := by decide +kernel
theorem raw21_word_checked_79 : raw21Word24Context172.check raw21Word24Jobs79=true := by decide +kernel
theorem raw21_word_checked_80 : raw21Word24Context274.check raw21Word24Jobs80=true := by decide +kernel
theorem raw21_word_checked_81 : raw21Word24Context274.check raw21Word24Jobs81=true := by decide +kernel
theorem raw21_word_checked_82 : raw21Word24Context274.check raw21Word24Jobs82=true := by decide +kernel
theorem raw21_word_checked_83 : raw21Word24Context375.check raw21Word24Jobs83=true := by decide +kernel
theorem raw21_word_checked_84 : raw21Word24Context375.check raw21Word24Jobs84=true := by decide +kernel
theorem raw21_word_checked_85 : raw21Word24Context519.check raw21Word24Jobs85=true := by decide +kernel
theorem raw21_word_checked_86 : raw21Word24Context519.check raw21Word24Jobs86=true := by decide +kernel
theorem raw21_word_checked_87 : raw21Word24Context617.check raw21Word24Jobs87=true := by decide +kernel
theorem raw21_word_checked_88 : raw21Word24Context617.check raw21Word24Jobs88=true := by decide +kernel
theorem raw21_word_checked_89 : raw21Word24Context739.check raw21Word24Jobs89=true := by decide +kernel
theorem raw21_word_checked_90 : raw21Word24Context739.check raw21Word24Jobs90=true := by decide +kernel
theorem raw21_word_checked_91 : raw21Word24Context861.check raw21Word24Jobs91=true := by decide +kernel
theorem raw21_word_checked_92 : raw21Word24Context861.check raw21Word24Jobs92=true := by decide +kernel
theorem raw21_word_checked_93 : raw21Word24Context959.check raw21Word24Jobs93=true := by decide +kernel
theorem raw21_word_checked_94 : raw21Word24Context959.check raw21Word24Jobs94=true := by decide +kernel
theorem raw21_word_checked_95 : raw21Word24Context1214.check raw21Word24Jobs95=true := by decide +kernel
theorem raw21_word_checked_96 : raw21Word24Context1214.check raw21Word24Jobs96=true := by decide +kernel
theorem raw21_word_checked_97 : raw21Word24Context1539.check raw21Word24Jobs97=true := by decide +kernel
theorem raw21_word_checked_98 : raw21Word24Context1539.check raw21Word24Jobs98=true := by decide +kernel
theorem raw21_word_checked_99 : raw21Word24Context2471.check raw21Word24Jobs99=true := by decide +kernel
theorem raw21_word_checked_100 : raw21Word24Context2471.check raw21Word24Jobs100=true := by decide +kernel
theorem raw21_word_checked_101 : raw21Word24Context2530.check raw21Word24Jobs101=true := by decide +kernel
theorem raw21_word_checked_102 : raw21Word24Context2530.check raw21Word24Jobs102=true := by decide +kernel
theorem raw21_word_checked_103 : raw21Word24Context2585.check raw21Word24Jobs103=true := by decide +kernel
theorem raw21_word_checked_104 : raw21Word24Context2585.check raw21Word24Jobs104=true := by decide +kernel
theorem raw21_word_checked_105 : raw21Word24Context2911.check raw21Word24Jobs105=true := by decide +kernel
theorem raw21_word_checked_106 : raw21Word24Context2911.check raw21Word24Jobs106=true := by decide +kernel
theorem raw21_word_checked_107 : raw21Word24Context2911.check raw21Word24Jobs107=true := by decide +kernel
theorem raw21_word_checked_108 : raw21Word24Context3000.check raw21Word24Jobs108=true := by decide +kernel
theorem raw21_word_checked_109 : raw21Word24Context3000.check raw21Word24Jobs109=true := by decide +kernel
theorem raw21_word_checked_110 : raw21Word24Context3000.check raw21Word24Jobs110=true := by decide +kernel
theorem raw21_word_checked_111 : raw21Word24Context3089.check raw21Word24Jobs111=true := by decide +kernel
theorem raw21_word_checked_112 : raw21Word24Context3089.check raw21Word24Jobs112=true := by decide +kernel
theorem raw21_word_checked_113 : raw21Word24Context3089.check raw21Word24Jobs113=true := by decide +kernel
theorem raw21_word_checked_114 : raw21Word24Context3182.check raw21Word24Jobs114=true := by decide +kernel
theorem raw21_word_checked_115 : raw21Word24Context3182.check raw21Word24Jobs115=true := by decide +kernel
theorem raw21_word_checked_116 : raw21Word24Context3182.check raw21Word24Jobs116=true := by decide +kernel
theorem raw21_word_checked_117 : raw21Word24Context3271.check raw21Word24Jobs117=true := by decide +kernel
theorem raw21_word_checked_118 : raw21Word24Context3271.check raw21Word24Jobs118=true := by decide +kernel
theorem raw21_word_checked_119 : raw21Word24Context3271.check raw21Word24Jobs119=true := by decide +kernel
theorem raw21_word_checked_120 : raw21Word24Context3360.check raw21Word24Jobs120=true := by decide +kernel
theorem raw21_word_checked_121 : raw21Word24Context3360.check raw21Word24Jobs121=true := by decide +kernel
theorem raw21_word_checked_122 : raw21Word24Context3521.check raw21Word24Jobs122=true := by decide +kernel
theorem raw21_word_checked_123 : raw21Word24Context3522.check raw21Word24Jobs123=true := by decide +kernel
theorem raw21_word_checked_124 : raw21Word24Context3522.check raw21Word24Jobs124=true := by decide +kernel
theorem raw21_word_checked_125 : raw21Word24Context3522.check raw21Word24Jobs125=true := by decide +kernel
theorem raw21_word_checked_126 : raw21Word24Context3585.check raw21Word24Jobs126=true := by decide +kernel
theorem raw21_word_checked_127 : raw21Word24Context3585.check raw21Word24Jobs127=true := by decide +kernel
theorem raw21_word_checked_128 : raw21Word24Context3585.check raw21Word24Jobs128=true := by decide +kernel
theorem raw21_word_checked_129 : raw21Word24Context3648.check raw21Word24Jobs129=true := by decide +kernel
theorem raw21_word_checked_130 : raw21Word24Context3649.check raw21Word24Jobs130=true := by decide +kernel
theorem raw21_word_checked_131 : raw21Word24Context3649.check raw21Word24Jobs131=true := by decide +kernel
theorem raw21_word_checked_132 : raw21Word24Context3649.check raw21Word24Jobs132=true := by decide +kernel
theorem raw21_word_checked_133 : raw21Word24Context3705.check raw21Word24Jobs133=true := by decide +kernel
theorem raw21_word_checked_134 : raw21Word24Context3705.check raw21Word24Jobs134=true := by decide +kernel
theorem raw21_word_checked_135 : raw21Word24Context3705.check raw21Word24Jobs135=true := by decide +kernel
theorem raw21_word_checked_136 : raw21Word24Context4517.check raw21Word24Jobs136=true := by decide +kernel
theorem raw21_word_checked_137 : raw21Word24Context4517.check raw21Word24Jobs137=true := by decide +kernel
theorem raw21_word_checked_138 : raw21Word24Context4517.check raw21Word24Jobs138=true := by decide +kernel
theorem raw21_word_checked_139 : raw21Word24Context4517.check raw21Word24Jobs139=true := by decide +kernel
theorem raw21_word_checked_140 : raw21Word24Context4517.check raw21Word24Jobs140=true := by decide +kernel
theorem raw21_word_checked_141 : raw21Word24Context4517.check raw21Word24Jobs141=true := by decide +kernel
theorem raw21_word_checked_142 : raw21Word24Context4518.check raw21Word24Jobs142=true := by decide +kernel
theorem raw21_word_checked_143 : raw21Word24Context4519.check raw21Word24Jobs143=true := by decide +kernel
theorem raw21_word_checked_144 : raw21Word24Context4519.check raw21Word24Jobs144=true := by decide +kernel
theorem raw21_word_checked_145 : raw21Word24Context4519.check raw21Word24Jobs145=true := by decide +kernel
theorem raw21_word_checked_146 : raw21Word24Context4519.check raw21Word24Jobs146=true := by decide +kernel
theorem raw21_word_checked_147 : raw21Word24Context4520.check raw21Word24Jobs147=true := by decide +kernel
theorem raw21_word_checked_148 : raw21Word24Context4520.check raw21Word24Jobs148=true := by decide +kernel
theorem raw21_word_checked_149 : raw21Word24Context4520.check raw21Word24Jobs149=true := by decide +kernel
theorem raw21_word_checked_150 : raw21Word24Context4520.check raw21Word24Jobs150=true := by decide +kernel
theorem raw21_word_checked_151 : raw21Word24Context4520.check raw21Word24Jobs151=true := by decide +kernel
theorem raw21_word_checked_152 : raw21Word24Context4520.check raw21Word24Jobs152=true := by decide +kernel
theorem raw21_word_checked_153 : raw21Word24Context4520.check raw21Word24Jobs153=true := by decide +kernel
theorem raw21_word_checked_154 : raw21Word24Context4520.check raw21Word24Jobs154=true := by decide +kernel
theorem raw21_word_checked_155 : raw21Word24Context4520.check raw21Word24Jobs155=true := by decide +kernel
theorem raw21_word_checked_156 : raw21Word24Context4520.check raw21Word24Jobs156=true := by decide +kernel
theorem raw21_word_checked_157 : raw21Word24Context4520.check raw21Word24Jobs157=true := by decide +kernel
theorem raw21_word_checked_158 : raw21Word24Context4520.check raw21Word24Jobs158=true := by decide +kernel
theorem raw21_word_checked_159 : raw21Word24Context4520.check raw21Word24Jobs159=true := by decide +kernel
theorem raw21_word_checked_160 : raw21Word24Context4520.check raw21Word24Jobs160=true := by decide +kernel
theorem raw21_word_checked_161 : raw21Word24Context4520.check raw21Word24Jobs161=true := by decide +kernel
theorem raw21_word_checked_162 : raw21Word24Context4520.check raw21Word24Jobs162=true := by decide +kernel
theorem raw21_word_checked_163 : raw21Word24Context4520.check raw21Word24Jobs163=true := by decide +kernel
theorem raw21_word_checked_164 : raw21Word24Context4520.check raw21Word24Jobs164=true := by decide +kernel
theorem raw21_word_checked_165 : raw21Word24Context4520.check raw21Word24Jobs165=true := by decide +kernel
theorem raw21_word_checked_166 : raw21Word24Context4520.check raw21Word24Jobs166=true := by decide +kernel
theorem raw21_word_checked_167 : raw21Word24Context4520.check raw21Word24Jobs167=true := by decide +kernel
theorem raw21_word_checked_168 : raw21Word24Context4520.check raw21Word24Jobs168=true := by decide +kernel
theorem raw21_word_checked_169 : raw21Word24Context4520.check raw21Word24Jobs169=true := by decide +kernel
theorem raw21_word_checked_170 : raw21Word24Context4520.check raw21Word24Jobs170=true := by decide +kernel
theorem raw21_word_checked_171 : raw21Word24Context4520.check raw21Word24Jobs171=true := by decide +kernel
theorem raw21_word_checked_172 : raw21Word24Context4520.check raw21Word24Jobs172=true := by decide +kernel
theorem raw21_word_checked_173 : raw21Word24Context4520.check raw21Word24Jobs173=true := by decide +kernel
theorem raw21_word_checked_174 : raw21Word24Context4520.check raw21Word24Jobs174=true := by decide +kernel
theorem raw21_word_checked_175 : raw21Word24Context4520.check raw21Word24Jobs175=true := by decide +kernel
theorem raw21_word_checked_176 : raw21Word24Context4520.check raw21Word24Jobs176=true := by decide +kernel
theorem raw21_word_checked_177 : raw21Word24Context4520.check raw21Word24Jobs177=true := by decide +kernel
theorem raw21_word_checked_178 : raw21Word24Context4520.check raw21Word24Jobs178=true := by decide +kernel
theorem raw21_word_checked_179 : raw21Word24Context4520.check raw21Word24Jobs179=true := by decide +kernel
theorem raw21_word_checked_180 : raw21Word24Context4520.check raw21Word24Jobs180=true := by decide +kernel
theorem raw21_word_checked_181 : raw21Word24Context4520.check raw21Word24Jobs181=true := by decide +kernel
theorem raw21_word_checked_182 : raw21Word24Context4520.check raw21Word24Jobs182=true := by decide +kernel
theorem raw21_word_checked_183 : raw21Word24Context4520.check raw21Word24Jobs183=true := by decide +kernel
theorem raw21_word_checked_184 : raw21Word24Context4520.check raw21Word24Jobs184=true := by decide +kernel
theorem raw21_word_checked_185 : raw21Word24Context4520.check raw21Word24Jobs185=true := by decide +kernel
theorem raw21_word_checked_186 : raw21Word24Context4520.check raw21Word24Jobs186=true := by decide +kernel
theorem raw21_word_checked_187 : raw21Word24Context4520.check raw21Word24Jobs187=true := by decide +kernel
theorem raw21_word_checked_188 : raw21Word24Context4520.check raw21Word24Jobs188=true := by decide +kernel
theorem raw21_word_checked_189 : raw21Word24Context4523.check raw21Word24Jobs189=true := by decide +kernel
theorem raw21_word_checked_190 : raw21Word24Context4523.check raw21Word24Jobs190=true := by decide +kernel
theorem raw21_word_checked_191 : raw21Word24Context4524.check raw21Word24Jobs191=true := by decide +kernel
theorem raw21_word_checked_192 : raw21Word24Context4524.check raw21Word24Jobs192=true := by decide +kernel
theorem raw21_word_checked_193 : raw21Word24Context4524.check raw21Word24Jobs193=true := by decide +kernel
theorem raw21_word_checked_194 : raw21Word24Context5791.check raw21Word24Jobs194=true := by decide +kernel
theorem raw21_word_checked_195 : raw21Word24Context5791.check raw21Word24Jobs195=true := by decide +kernel
theorem raw21_word_checked_196 : raw21Word24Context5791.check raw21Word24Jobs196=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw21_chunk_evidence_5791 : raw21Word24Context5791.E raw21ChunkNode5791 :=
  PatternContext.step (ctx:=raw21Word24Context5791) raw21_chunk_children_5791 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_194) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_195) (PatternContext.evidence raw21_word_checked_196)))
theorem raw21_chunk_evidence_5790 : raw21Word24Context5790.E raw21ChunkNode5790 :=
  PatternContext.step (ctx:=raw21Word24Context5790) raw21_chunk_children_5790 (refinementEvidence_singleton raw21_chunk_evidence_5791)
theorem raw21_chunk_evidence_5789 : raw21Word24Context5789.E raw21ChunkNode5789 :=
  PatternContext.step (ctx:=raw21Word24Context5789) raw21_chunk_children_5789 (refinementEvidence_singleton raw21_chunk_evidence_5790)
theorem raw21_chunk_evidence_4524 : raw21Word24Context4524.E raw21ChunkNode4524 :=
  PatternContext.step (ctx:=raw21Word24Context4524) raw21_chunk_children_4524 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_191) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_192) (PatternContext.evidence raw21_word_checked_193)))
theorem raw21_chunk_evidence_4523 : raw21Word24Context4523.E raw21ChunkNode4523 :=
  PatternContext.step (ctx:=raw21Word24Context4523) raw21_chunk_children_4523 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4524) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_189) (PatternContext.evidence raw21_word_checked_190)))
theorem raw21_chunk_evidence_4522 : raw21Word24Context4522.E raw21ChunkNode4522 :=
  PatternContext.step (ctx:=raw21Word24Context4522) raw21_chunk_children_4522 (refinementEvidence_singleton raw21_chunk_evidence_4523)
theorem raw21_chunk_evidence_4521 : raw21Word24Context4521.E raw21ChunkNode4521 :=
  PatternContext.step (ctx:=raw21Word24Context4521) raw21_chunk_children_4521 (refinementEvidence_singleton raw21_chunk_evidence_4522)
theorem raw21_chunk_evidence_4520 : raw21Word24Context4520.E raw21ChunkNode4520 :=
  PatternContext.step (ctx:=raw21Word24Context4520) raw21_chunk_children_4520 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4521) (PatternContext.evidence raw21_word_checked_147)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_148) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_149) (PatternContext.evidence raw21_word_checked_150)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_151) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_152) (PatternContext.evidence raw21_word_checked_153))) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_154) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_155) (PatternContext.evidence raw21_word_checked_156))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_157) (PatternContext.evidence raw21_word_checked_158)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_159) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_160) (PatternContext.evidence raw21_word_checked_161)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_162) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_163) (PatternContext.evidence raw21_word_checked_164))) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_165) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_166) (PatternContext.evidence raw21_word_checked_167)))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_168) (PatternContext.evidence raw21_word_checked_169)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_170) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_171) (PatternContext.evidence raw21_word_checked_172)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_173) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_174) (PatternContext.evidence raw21_word_checked_175))) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_176) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_177) (PatternContext.evidence raw21_word_checked_178))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_179) (PatternContext.evidence raw21_word_checked_180)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_181) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_182) (PatternContext.evidence raw21_word_checked_183)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_184) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_185) (PatternContext.evidence raw21_word_checked_186))) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_187) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_5789) (PatternContext.evidence raw21_word_checked_188)))))))
theorem raw21_chunk_evidence_4519 : raw21Word24Context4519.E raw21ChunkNode4519 :=
  PatternContext.step (ctx:=raw21Word24Context4519) raw21_chunk_children_4519 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4520) (PatternContext.evidence raw21_word_checked_143)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_144) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_145) (PatternContext.evidence raw21_word_checked_146))))
theorem raw21_chunk_evidence_4518 : raw21Word24Context4518.E raw21ChunkNode4518 :=
  PatternContext.step (ctx:=raw21Word24Context4518) raw21_chunk_children_4518 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4519) (PatternContext.evidence raw21_word_checked_142))
theorem raw21_chunk_evidence_4517 : raw21Word24Context4517.E raw21ChunkNode4517 :=
  PatternContext.step (ctx:=raw21Word24Context4517) raw21_chunk_children_4517 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4518) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_136) (PatternContext.evidence raw21_word_checked_137))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_138) (PatternContext.evidence raw21_word_checked_139)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_140) (PatternContext.evidence raw21_word_checked_141))))
theorem raw21_chunk_evidence_3705 : raw21Word24Context3705.E raw21ChunkNode3705 :=
  PatternContext.step (ctx:=raw21Word24Context3705) raw21_chunk_children_3705 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_133) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_134) (PatternContext.evidence raw21_word_checked_135)))
theorem raw21_chunk_evidence_3649 : raw21Word24Context3649.E raw21ChunkNode3649 :=
  PatternContext.step (ctx:=raw21Word24Context3649) raw21_chunk_children_3649 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_130) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_131) (PatternContext.evidence raw21_word_checked_132)))
theorem raw21_chunk_evidence_3648 : raw21Word24Context3648.E raw21ChunkNode3648 :=
  PatternContext.step (ctx:=raw21Word24Context3648) raw21_chunk_children_3648 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3649) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3705) (PatternContext.evidence raw21_word_checked_129)))
theorem raw21_chunk_evidence_3647 : raw21Word24Context3647.E raw21ChunkNode3647 :=
  PatternContext.step (ctx:=raw21Word24Context3647) raw21_chunk_children_3647 (refinementEvidence_singleton raw21_chunk_evidence_3648)
theorem raw21_chunk_evidence_3646 : raw21Word24Context3646.E raw21ChunkNode3646 :=
  PatternContext.step (ctx:=raw21Word24Context3646) raw21_chunk_children_3646 (refinementEvidence_singleton raw21_chunk_evidence_3647)
theorem raw21_chunk_evidence_3585 : raw21Word24Context3585.E raw21ChunkNode3585 :=
  PatternContext.step (ctx:=raw21Word24Context3585) raw21_chunk_children_3585 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_126) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_127) (PatternContext.evidence raw21_word_checked_128)))
theorem raw21_chunk_evidence_3522 : raw21Word24Context3522.E raw21ChunkNode3522 :=
  PatternContext.step (ctx:=raw21Word24Context3522) raw21_chunk_children_3522 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_123) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_124) (PatternContext.evidence raw21_word_checked_125)))
theorem raw21_chunk_evidence_3521 : raw21Word24Context3521.E raw21ChunkNode3521 :=
  PatternContext.step (ctx:=raw21Word24Context3521) raw21_chunk_children_3521 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3522) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3585) (PatternContext.evidence raw21_word_checked_122)))
theorem raw21_chunk_evidence_3520 : raw21Word24Context3520.E raw21ChunkNode3520 :=
  PatternContext.step (ctx:=raw21Word24Context3520) raw21_chunk_children_3520 (refinementEvidence_singleton raw21_chunk_evidence_3521)
theorem raw21_chunk_evidence_3519 : raw21Word24Context3519.E raw21ChunkNode3519 :=
  PatternContext.step (ctx:=raw21Word24Context3519) raw21_chunk_children_3519 (refinementEvidence_singleton raw21_chunk_evidence_3520)
theorem raw21_chunk_evidence_3360 : raw21Word24Context3360.E raw21ChunkNode3360 :=
  PatternContext.step (ctx:=raw21Word24Context3360) raw21_chunk_children_3360 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_120) (PatternContext.evidence raw21_word_checked_121))
theorem raw21_chunk_evidence_3359 : raw21Word24Context3359.E raw21ChunkNode3359 :=
  PatternContext.step (ctx:=raw21Word24Context3359) raw21_chunk_children_3359 (refinementEvidence_singleton raw21_chunk_evidence_3360)
theorem raw21_chunk_evidence_3358 : raw21Word24Context3358.E raw21ChunkNode3358 :=
  PatternContext.step (ctx:=raw21Word24Context3358) raw21_chunk_children_3358 (refinementEvidence_singleton raw21_chunk_evidence_3359)
theorem raw21_chunk_evidence_3271 : raw21Word24Context3271.E raw21ChunkNode3271 :=
  PatternContext.step (ctx:=raw21Word24Context3271) raw21_chunk_children_3271 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_117) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_118) (PatternContext.evidence raw21_word_checked_119)))
theorem raw21_chunk_evidence_3270 : raw21Word24Context3270.E raw21ChunkNode3270 :=
  PatternContext.step (ctx:=raw21Word24Context3270) raw21_chunk_children_3270 (refinementEvidence_singleton raw21_chunk_evidence_3271)
theorem raw21_chunk_evidence_3269 : raw21Word24Context3269.E raw21ChunkNode3269 :=
  PatternContext.step (ctx:=raw21Word24Context3269) raw21_chunk_children_3269 (refinementEvidence_singleton raw21_chunk_evidence_3270)
theorem raw21_chunk_evidence_3182 : raw21Word24Context3182.E raw21ChunkNode3182 :=
  PatternContext.step (ctx:=raw21Word24Context3182) raw21_chunk_children_3182 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_114) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_115) (PatternContext.evidence raw21_word_checked_116)))
theorem raw21_chunk_evidence_3181 : raw21Word24Context3181.E raw21ChunkNode3181 :=
  PatternContext.step (ctx:=raw21Word24Context3181) raw21_chunk_children_3181 (refinementEvidence_singleton raw21_chunk_evidence_3182)
theorem raw21_chunk_evidence_3180 : raw21Word24Context3180.E raw21ChunkNode3180 :=
  PatternContext.step (ctx:=raw21Word24Context3180) raw21_chunk_children_3180 (refinementEvidence_singleton raw21_chunk_evidence_3181)
theorem raw21_chunk_evidence_3089 : raw21Word24Context3089.E raw21ChunkNode3089 :=
  PatternContext.step (ctx:=raw21Word24Context3089) raw21_chunk_children_3089 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_111) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_112) (PatternContext.evidence raw21_word_checked_113)))
theorem raw21_chunk_evidence_3088 : raw21Word24Context3088.E raw21ChunkNode3088 :=
  PatternContext.step (ctx:=raw21Word24Context3088) raw21_chunk_children_3088 (refinementEvidence_singleton raw21_chunk_evidence_3089)
theorem raw21_chunk_evidence_3087 : raw21Word24Context3087.E raw21ChunkNode3087 :=
  PatternContext.step (ctx:=raw21Word24Context3087) raw21_chunk_children_3087 (refinementEvidence_singleton raw21_chunk_evidence_3088)
theorem raw21_chunk_evidence_3000 : raw21Word24Context3000.E raw21ChunkNode3000 :=
  PatternContext.step (ctx:=raw21Word24Context3000) raw21_chunk_children_3000 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_108) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_109) (PatternContext.evidence raw21_word_checked_110)))
theorem raw21_chunk_evidence_2999 : raw21Word24Context2999.E raw21ChunkNode2999 :=
  PatternContext.step (ctx:=raw21Word24Context2999) raw21_chunk_children_2999 (refinementEvidence_singleton raw21_chunk_evidence_3000)
theorem raw21_chunk_evidence_2998 : raw21Word24Context2998.E raw21ChunkNode2998 :=
  PatternContext.step (ctx:=raw21Word24Context2998) raw21_chunk_children_2998 (refinementEvidence_singleton raw21_chunk_evidence_2999)
theorem raw21_chunk_evidence_2911 : raw21Word24Context2911.E raw21ChunkNode2911 :=
  PatternContext.step (ctx:=raw21Word24Context2911) raw21_chunk_children_2911 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_105) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_106) (PatternContext.evidence raw21_word_checked_107)))
theorem raw21_chunk_evidence_2910 : raw21Word24Context2910.E raw21ChunkNode2910 :=
  PatternContext.step (ctx:=raw21Word24Context2910) raw21_chunk_children_2910 (refinementEvidence_singleton raw21_chunk_evidence_2911)
theorem raw21_chunk_evidence_2909 : raw21Word24Context2909.E raw21ChunkNode2909 :=
  PatternContext.step (ctx:=raw21Word24Context2909) raw21_chunk_children_2909 (refinementEvidence_singleton raw21_chunk_evidence_2910)
theorem raw21_chunk_evidence_2585 : raw21Word24Context2585.E raw21ChunkNode2585 :=
  PatternContext.step (ctx:=raw21Word24Context2585) raw21_chunk_children_2585 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_103) (PatternContext.evidence raw21_word_checked_104))
theorem raw21_chunk_evidence_2584 : raw21Word24Context2584.E raw21ChunkNode2584 :=
  PatternContext.step (ctx:=raw21Word24Context2584) raw21_chunk_children_2584 (refinementEvidence_singleton raw21_chunk_evidence_2585)
theorem raw21_chunk_evidence_2583 : raw21Word24Context2583.E raw21ChunkNode2583 :=
  PatternContext.step (ctx:=raw21Word24Context2583) raw21_chunk_children_2583 (refinementEvidence_singleton raw21_chunk_evidence_2584)
theorem raw21_chunk_evidence_2530 : raw21Word24Context2530.E raw21ChunkNode2530 :=
  PatternContext.step (ctx:=raw21Word24Context2530) raw21_chunk_children_2530 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_101) (PatternContext.evidence raw21_word_checked_102))
theorem raw21_chunk_evidence_2529 : raw21Word24Context2529.E raw21ChunkNode2529 :=
  PatternContext.step (ctx:=raw21Word24Context2529) raw21_chunk_children_2529 (refinementEvidence_singleton raw21_chunk_evidence_2530)
theorem raw21_chunk_evidence_2528 : raw21Word24Context2528.E raw21ChunkNode2528 :=
  PatternContext.step (ctx:=raw21Word24Context2528) raw21_chunk_children_2528 (refinementEvidence_singleton raw21_chunk_evidence_2529)
theorem raw21_chunk_evidence_2471 : raw21Word24Context2471.E raw21ChunkNode2471 :=
  PatternContext.step (ctx:=raw21Word24Context2471) raw21_chunk_children_2471 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_99) (PatternContext.evidence raw21_word_checked_100))
theorem raw21_chunk_evidence_2470 : raw21Word24Context2470.E raw21ChunkNode2470 :=
  PatternContext.step (ctx:=raw21Word24Context2470) raw21_chunk_children_2470 (refinementEvidence_singleton raw21_chunk_evidence_2471)
theorem raw21_chunk_evidence_2469 : raw21Word24Context2469.E raw21ChunkNode2469 :=
  PatternContext.step (ctx:=raw21Word24Context2469) raw21_chunk_children_2469 (refinementEvidence_singleton raw21_chunk_evidence_2470)
theorem raw21_chunk_evidence_1539 : raw21Word24Context1539.E raw21ChunkNode1539 :=
  PatternContext.step (ctx:=raw21Word24Context1539) raw21_chunk_children_1539 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_97) (PatternContext.evidence raw21_word_checked_98))
theorem raw21_chunk_evidence_1538 : raw21Word24Context1538.E raw21ChunkNode1538 :=
  PatternContext.step (ctx:=raw21Word24Context1538) raw21_chunk_children_1538 (refinementEvidence_singleton raw21_chunk_evidence_1539)
theorem raw21_chunk_evidence_1537 : raw21Word24Context1537.E raw21ChunkNode1537 :=
  PatternContext.step (ctx:=raw21Word24Context1537) raw21_chunk_children_1537 (refinementEvidence_singleton raw21_chunk_evidence_1538)
theorem raw21_chunk_evidence_1214 : raw21Word24Context1214.E raw21ChunkNode1214 :=
  PatternContext.step (ctx:=raw21Word24Context1214) raw21_chunk_children_1214 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_95) (PatternContext.evidence raw21_word_checked_96))
theorem raw21_chunk_evidence_1213 : raw21Word24Context1213.E raw21ChunkNode1213 :=
  PatternContext.step (ctx:=raw21Word24Context1213) raw21_chunk_children_1213 (refinementEvidence_singleton raw21_chunk_evidence_1214)
theorem raw21_chunk_evidence_1212 : raw21Word24Context1212.E raw21ChunkNode1212 :=
  PatternContext.step (ctx:=raw21Word24Context1212) raw21_chunk_children_1212 (refinementEvidence_singleton raw21_chunk_evidence_1213)
theorem raw21_chunk_evidence_959 : raw21Word24Context959.E raw21ChunkNode959 :=
  PatternContext.step (ctx:=raw21Word24Context959) raw21_chunk_children_959 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_93) (PatternContext.evidence raw21_word_checked_94))
theorem raw21_chunk_evidence_958 : raw21Word24Context958.E raw21ChunkNode958 :=
  PatternContext.step (ctx:=raw21Word24Context958) raw21_chunk_children_958 (refinementEvidence_singleton raw21_chunk_evidence_959)
theorem raw21_chunk_evidence_957 : raw21Word24Context957.E raw21ChunkNode957 :=
  PatternContext.step (ctx:=raw21Word24Context957) raw21_chunk_children_957 (refinementEvidence_singleton raw21_chunk_evidence_958)
theorem raw21_chunk_evidence_861 : raw21Word24Context861.E raw21ChunkNode861 :=
  PatternContext.step (ctx:=raw21Word24Context861) raw21_chunk_children_861 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_91) (PatternContext.evidence raw21_word_checked_92))
theorem raw21_chunk_evidence_860 : raw21Word24Context860.E raw21ChunkNode860 :=
  PatternContext.step (ctx:=raw21Word24Context860) raw21_chunk_children_860 (refinementEvidence_singleton raw21_chunk_evidence_861)
theorem raw21_chunk_evidence_859 : raw21Word24Context859.E raw21ChunkNode859 :=
  PatternContext.step (ctx:=raw21Word24Context859) raw21_chunk_children_859 (refinementEvidence_singleton raw21_chunk_evidence_860)
theorem raw21_chunk_evidence_739 : raw21Word24Context739.E raw21ChunkNode739 :=
  PatternContext.step (ctx:=raw21Word24Context739) raw21_chunk_children_739 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_89) (PatternContext.evidence raw21_word_checked_90))
theorem raw21_chunk_evidence_738 : raw21Word24Context738.E raw21ChunkNode738 :=
  PatternContext.step (ctx:=raw21Word24Context738) raw21_chunk_children_738 (refinementEvidence_singleton raw21_chunk_evidence_739)
theorem raw21_chunk_evidence_737 : raw21Word24Context737.E raw21ChunkNode737 :=
  PatternContext.step (ctx:=raw21Word24Context737) raw21_chunk_children_737 (refinementEvidence_singleton raw21_chunk_evidence_738)
theorem raw21_chunk_evidence_617 : raw21Word24Context617.E raw21ChunkNode617 :=
  PatternContext.step (ctx:=raw21Word24Context617) raw21_chunk_children_617 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_87) (PatternContext.evidence raw21_word_checked_88))
theorem raw21_chunk_evidence_616 : raw21Word24Context616.E raw21ChunkNode616 :=
  PatternContext.step (ctx:=raw21Word24Context616) raw21_chunk_children_616 (refinementEvidence_singleton raw21_chunk_evidence_617)
theorem raw21_chunk_evidence_615 : raw21Word24Context615.E raw21ChunkNode615 :=
  PatternContext.step (ctx:=raw21Word24Context615) raw21_chunk_children_615 (refinementEvidence_singleton raw21_chunk_evidence_616)
theorem raw21_chunk_evidence_519 : raw21Word24Context519.E raw21ChunkNode519 :=
  PatternContext.step (ctx:=raw21Word24Context519) raw21_chunk_children_519 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_85) (PatternContext.evidence raw21_word_checked_86))
theorem raw21_chunk_evidence_518 : raw21Word24Context518.E raw21ChunkNode518 :=
  PatternContext.step (ctx:=raw21Word24Context518) raw21_chunk_children_518 (refinementEvidence_singleton raw21_chunk_evidence_519)
theorem raw21_chunk_evidence_517 : raw21Word24Context517.E raw21ChunkNode517 :=
  PatternContext.step (ctx:=raw21Word24Context517) raw21_chunk_children_517 (refinementEvidence_singleton raw21_chunk_evidence_518)
theorem raw21_chunk_evidence_375 : raw21Word24Context375.E raw21ChunkNode375 :=
  PatternContext.step (ctx:=raw21Word24Context375) raw21_chunk_children_375 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_83) (PatternContext.evidence raw21_word_checked_84))
theorem raw21_chunk_evidence_374 : raw21Word24Context374.E raw21ChunkNode374 :=
  PatternContext.step (ctx:=raw21Word24Context374) raw21_chunk_children_374 (refinementEvidence_singleton raw21_chunk_evidence_375)
theorem raw21_chunk_evidence_373 : raw21Word24Context373.E raw21ChunkNode373 :=
  PatternContext.step (ctx:=raw21Word24Context373) raw21_chunk_children_373 (refinementEvidence_singleton raw21_chunk_evidence_374)
theorem raw21_chunk_evidence_274 : raw21Word24Context274.E raw21ChunkNode274 :=
  PatternContext.step (ctx:=raw21Word24Context274) raw21_chunk_children_274 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_80) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_81) (PatternContext.evidence raw21_word_checked_82)))
theorem raw21_chunk_evidence_273 : raw21Word24Context273.E raw21ChunkNode273 :=
  PatternContext.step (ctx:=raw21Word24Context273) raw21_chunk_children_273 (refinementEvidence_singleton raw21_chunk_evidence_274)
theorem raw21_chunk_evidence_272 : raw21Word24Context272.E raw21ChunkNode272 :=
  PatternContext.step (ctx:=raw21Word24Context272) raw21_chunk_children_272 (refinementEvidence_singleton raw21_chunk_evidence_273)
theorem raw21_chunk_evidence_271 : raw21Word24Context271.E raw21ChunkNode271 :=
  PatternContext.step (ctx:=raw21Word24Context271) raw21_chunk_children_271 (refinementEvidence_singleton raw21_chunk_evidence_272)
theorem raw21_chunk_evidence_172 : raw21Word24Context172.E raw21ChunkNode172 :=
  PatternContext.step (ctx:=raw21Word24Context172) raw21_chunk_children_172 (refinementEvidence_append (PatternContext.evidence raw21_word_checked_77) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_78) (PatternContext.evidence raw21_word_checked_79)))
theorem raw21_chunk_evidence_171 : raw21Word24Context171.E raw21ChunkNode171 :=
  PatternContext.step (ctx:=raw21Word24Context171) raw21_chunk_children_171 (refinementEvidence_singleton raw21_chunk_evidence_172)
theorem raw21_chunk_evidence_170 : raw21Word24Context170.E raw21ChunkNode170 :=
  PatternContext.step (ctx:=raw21Word24Context170) raw21_chunk_children_170 (refinementEvidence_singleton raw21_chunk_evidence_171)
theorem raw21_chunk_evidence_169 : raw21Word24Context169.E raw21ChunkNode169 :=
  PatternContext.step (ctx:=raw21Word24Context169) raw21_chunk_children_169 (refinementEvidence_singleton raw21_chunk_evidence_170)
theorem raw21_chunk_evidence_86 : raw21Word24Context86.E raw21ChunkNode86 :=
  PatternContext.step (ctx:=raw21Word24Context86) raw21_chunk_children_86 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_73) (PatternContext.evidence raw21_word_checked_74)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_75) (PatternContext.evidence raw21_word_checked_76)))
theorem raw21_chunk_evidence_8 : raw21Word24Context8.E raw21ChunkNode8 :=
  PatternContext.step (ctx:=raw21Word24Context8) raw21_chunk_children_8 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_69) (PatternContext.evidence raw21_word_checked_70)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_71) (PatternContext.evidence raw21_word_checked_72)))
theorem raw21_chunk_evidence_7 : raw21Word24Context7.E raw21ChunkNode7 :=
  PatternContext.step (ctx:=raw21Word24Context7) raw21_chunk_children_7 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_8) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_86) (PatternContext.evidence raw21_word_checked_68)))
theorem raw21_chunk_evidence_6 : raw21Word24Context6.E raw21ChunkNode6 :=
  PatternContext.step (ctx:=raw21Word24Context6) raw21_chunk_children_6 (refinementEvidence_singleton raw21_chunk_evidence_7)
theorem raw21_chunk_evidence_5 : raw21Word24Context5.E raw21ChunkNode5 :=
  PatternContext.step (ctx:=raw21Word24Context5) raw21_chunk_children_5 (refinementEvidence_singleton raw21_chunk_evidence_6)
theorem raw21_chunk_evidence_4 : raw21Word24Context4.E raw21ChunkNode4 :=
  PatternContext.step (ctx:=raw21Word24Context4) raw21_chunk_children_4 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_5) (refinementEvidence_singleton raw21_chunk_evidence_169)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_13) (refinementEvidence_singleton raw21_chunk_evidence_271))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_14) (refinementEvidence_singleton raw21_chunk_evidence_373)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_15) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_517) (PatternContext.evidence raw21_word_checked_16))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_615) (PatternContext.evidence raw21_word_checked_17)) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_737) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_18) (refinementEvidence_singleton raw21_chunk_evidence_859)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_19) (refinementEvidence_singleton raw21_chunk_evidence_957)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_20) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_21) (PatternContext.evidence raw21_word_checked_22)))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_23) (refinementEvidence_singleton raw21_chunk_evidence_1212)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_24) (PatternContext.evidence raw21_word_checked_25))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_26) (PatternContext.evidence raw21_word_checked_27)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_28) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_29) (PatternContext.evidence raw21_word_checked_30))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_31) (refinementEvidence_singleton raw21_chunk_evidence_1537)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_32) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_33) (PatternContext.evidence raw21_word_checked_34)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_35) (PatternContext.evidence raw21_word_checked_36)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_37) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_38) (PatternContext.evidence raw21_word_checked_39))))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_40) (PatternContext.evidence raw21_word_checked_41)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_42) (PatternContext.evidence raw21_word_checked_43))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_44) (PatternContext.evidence raw21_word_checked_45)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_46) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_47) (PatternContext.evidence raw21_word_checked_48))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_49) (PatternContext.evidence raw21_word_checked_50)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_51) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_52) (PatternContext.evidence raw21_word_checked_53)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_54) (PatternContext.evidence raw21_word_checked_55)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_56) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_57) (PatternContext.evidence raw21_word_checked_58)))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2469) (refinementEvidence_singleton raw21_chunk_evidence_2528)) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2583) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_59) (PatternContext.evidence raw21_word_checked_60)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_61) (PatternContext.evidence raw21_word_checked_62)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_63) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_64) (PatternContext.evidence raw21_word_checked_65))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2909) (refinementEvidence_singleton raw21_chunk_evidence_2998)) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3087) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3180) (refinementEvidence_singleton raw21_chunk_evidence_3269)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3358) (PatternContext.evidence raw21_word_checked_66)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_67) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3519) (refinementEvidence_singleton raw21_chunk_evidence_3646))))))))
theorem raw21_chunk_evidence_3 : raw21Word24Context3.E raw21ChunkNode3 :=
  PatternContext.step (ctx:=raw21Word24Context3) raw21_chunk_children_3 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4) (PatternContext.evidence raw21_word_checked_9)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_10) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_11) (PatternContext.evidence raw21_word_checked_12))))
theorem raw21_chunk_evidence_2 : raw21Word24Context2.E raw21ChunkNode2 :=
  PatternContext.step (ctx:=raw21Word24Context2) raw21_chunk_children_2 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3) (PatternContext.evidence raw21_word_checked_8))
theorem raw21_chunk_evidence_1 : raw21Word24Context1.E raw21ChunkNode1 :=
  PatternContext.step (ctx:=raw21Word24Context1) raw21_chunk_children_1 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2) (PatternContext.evidence raw21_word_checked_1)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_2) (PatternContext.evidence raw21_word_checked_3))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw21_word_checked_4) (PatternContext.evidence raw21_word_checked_5)) (refinementEvidence_append (PatternContext.evidence raw21_word_checked_6) (PatternContext.evidence raw21_word_checked_7))))
theorem raw21_chunk_evidence_0 : raw21Word24Context0.E raw21ChunkNode0 :=
  PatternContext.step (ctx:=raw21Word24Context0) raw21_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4517) (PatternContext.evidence raw21_word_checked_0)))
theorem raw21_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch21.target.vertexCount rawPatch21.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw21ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune raw21ChunkSupport0 raw21ChunkPlan0 raw21ChunkNode0 := raw21_chunk_evidence_0
  rw [←raw21_edge_values] at hcert
  exact rawPatch_transition_of_literalArcEvidence avoid cover rawPatch21 rawPatch21_positive
    raw21FastOracle raw21CompactLengthOracle
    raw21_fast_oracle_valid raw21_compact_length_summary
    raw21ChunkTargets raw21ChunkSupport0 raw21ChunkPlan0 raw21ChunkNode0
    raw21_chunk_root_support raw21_chunk_root_eq raw21_chunk_plan_valid raw21_chunk_plan_faces hcert f

#print axioms raw21_chunked_transition
end FullTurnCertificate
