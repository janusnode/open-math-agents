import RankInputs21
import ArcPruneLiteral
import PackedHybridRunCore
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
open SimpleGraph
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
def raw21RunJobs0 : Fin 1 → List ℕ := ![[0x23a]]
def raw21RunJobs1 : Fin 7 → List ℕ := ![[0x8be2f0a82a0a82a188621886206c1b541503999,0xc03188623681e199a,0x2b4ad099c,0x310c4099d],[0x791e409db,0x1dc,0x310c409de,0x3995909e1,0x399ff09e4,0xc0300cb32ccda0781e21e7,0xb379deb0dea,0x1eb],[0x40902408c7330cd360d134cd92a1d,0x40100400c7330cd360d134cd92a1e,0x39dfe0a23],[0xfc3f0fc3f0fc3f1a29,0x8c2308c2308c231a2c,0x2f57f8e739ce71632],[0x98a3288272c4b20e43f0fc3f0fc3f3238,0x98a3288272c4b20e42208822088223239],[0x40501405a16f1db1a6b],[0x2a0a82a0a82a0a8ac2b0ac8c2318d0220882208806088220882208822088070882208822088227e7a]]
def raw21RunJobs2 : Fin 1 → List ℕ := ![[0x211,0x212,0x25f]]
def raw21RunJobs3 : Fin 4 → List ℕ := ![[0x14056adca6adcad28731cdf2d244310ee33990,0x14050ac630ac631991,0xad2b4ad0dcf],[0x2bcb0318c62bcaf2c0b021d2,0xc120909d8,0x902409024090240902409024090243211],[0x3823040231bc231b82308c2308c233212,0x17ddfc7ff051617,0x902409024090241a20],[0x7c8cc7c1f34b1f07c1f00e08dfd0090340c1008d0310c2310c231cc433c02310c738b8f08c8237e5f]]
def raw21RunJobs4 : Fin 1 → List ℕ := ![[0xfa3f8f84100843108020fc4410a45914cdc1747906468080c90e4811c491124899205d924a1184992a84fe]]
def raw21RunJobs5 : Fin 1 → List ℕ := ![[0xfb3fcf94140843509020fd4450b45d15ce01747d0746c080c90f4851d4951348d9405d944a51949d2b8501]]
def raw21RunJobs6 : Fin 1 → List ℕ := ![[0x1d87a1d07d02085204081e08920c8d22f3c05c911fc8f0203221c93110761e8741f4082148102078224832348bd10172447f23c080c88724c44b940]]
def raw21RunJobs7 : Fin 1 → List ℕ := ![[0x401004010020100401004010042cc06ed30ac0806edb3802b381f55943]]
def raw21RunJobs8 : Fin 1 → List ℕ := ![[0x4010040100401004010040100401004010040100a1f00a1e00802009f600802008020080200b098146]]
def raw21RunJobs9 : Fin 1 → List ℕ := ![[0x40100401004010040100401004010040100401009fb009f900802009fa00802008020080200a0b8149]]
def raw21RunJobs10 : Fin 1 → List ℕ := ![[0x380e0380e0200e0380e0380e03acb06c2c0ac0806c2c0b02b0b02c594c]]
def raw21RunJobs11 : Fin 4 → List ℕ := ![[0x1dc7b1d47e02086208081e48a2108e2333a05c92200900203222094114771ec751f8082188202079228842388cd0c1724880240080c88825045b94f],[0x1dc7b1d47e02086208081e48a2108e2334205c92200900203222094114771ec751f808218820b479228842388c070172488024008070882504511445c181],[0x15c5b1585c0205e174081685f0605716c56170081785d0205a17c18060186182],[0x120481204802048120481204812049124491270012449124491267d9d8496184]]
def raw21RunJobs12 : Fin 8 → List ℕ := ![[0x48120481204812048120481360c136081304c13610bf2fb0b5188],[0x49fb049f904812049fa04812048120481204a0b04c1304c1304c2d04c130701304c1304c13070bf2f813898a],[0x1d87a1d07d02085204081e08920c8d22f4005c911fc8f0203221c93110761e8741f408214810b478224832348b070172447f23c080708724c4411044c18d],[0x5281b0a429020280a1e55281b0a429020280a03c0b9e5498e],[0x1dc7b1d47e02086208081e48a2108e2334105c92200900203222094114771ec751f808218820b479228842388c070172488024008070882504511445c190],[0x52c1b0ec3b0203a0eaee52c1b0ec3b0203a0e83c0baea4991],[0x3e1f03e1e03c0f03df603c0f03c0f03c0f03f1c04411044110442d04411070110441104411070bd2f0118993],[0x8280f0ce02044330ce012194]]
def raw21RunJobs13 : Fin 27 → List ℕ := ![[0x3c0f03c0f03c0f03c0f03c1156011558110441155cbd2f1725197],[0x9826098260202609826098260982709c2709c2d09c2709c2709ca3288276199],[0x1d87a1d07d02085204081e08920c8d22f3f05c911fc8f0203221c93110761e8741f408214810b478224832348b070172447f23c080708724c4411044c19c],[0x15c5b1585c0205e174081685f0605716c56170081785d0205a17c1806018619d],[0x1ac6b1ac6b0206b1aec2b0c6b52c1b0ec3bbfc3a0e8e0380bab4af059c3],[0x154590280a028551640a0280a0280a31c4],[0x199581995619866199578320e8360f5c8411044110441104411061285213856118404171c9],[0x198668320e8360f19841106128521385611840ec41ca],[0x15c5b1585c0205e174081685f0601801806060180605716c56170081785d0205a17c180600701c1806018060180601899cf],[0x1505802409018060240902454160090240701c0902409024090240959d0],[0x1a4691a469020691a63d8e00601a47908691a86a1a86a0206a1aa89a100701e93a3a7ea06779e86a81d2],[0x1a183021821a0081a184619850180662187898310c4080c431020310c58e6340701d9063d8b631896283189d5],[0x3a80c0300c0300c0300c3a80c0300c0300c0300c0300c0315a51d6],[0x1a158021561a0081a1576198501806621875c8310c4080c431020310c58e6340701d9063d8b631896283189d8],[0xdc370dc37020370dcc932006018cb328370e0380e038020380e0d53500701cd7358d0348ce33c3881db],[0xdcc932006018cb328370e0d53500701cd7358d0348ce33c3851dc],[0x15c5b1585c0205e174081685f0601801806060180605716c56170081785d0205a17c180600701c1806018060180601899de],[0x154590280a018060280a028551640a0280701c0a0280a0280a0280a59df],[0x808400cc330cc338060a0d0330cc330cc330cc3341e1],[0x101831018210040101845716057962898340d0340d0340d0340d1695b56b5bd675943471e4],[0x100405716057962100340d1695b56b5bd67594ec41e5],[0xe4390e439020390e4b12c8395281b0a429020280a1e97a9e8799ec59ea],[0x15058024090245416009024090240931eb],[0x15459028140280a0540a0280a028060180a0280a028551640a0680a0281d0280a0280a01c070280a0280a0280a0280a9a11],[0xec140e83b0543a0e83d524060194c0ec3d0f43b0683a0ec1d0e83a0f54901c075303b0f54cb3d49b343d8a12],[0x8a629c901405326c941505727c7f20c78060180601b23c87223b191647320681acd3330741dcd72dcbb2c01c0701c07cc72fcc32acaf28ca591ba17],[0xebaa18]]
def raw21RunJobs14 : Fin 7 → List ℕ := ![[0x3a80c0300c0300c0300c0300c0300c0300c0300c0300c0315a3a80c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300cb223],[0x89e280841405021084150542108421084060180601821084213b2278a0210681a084210741d084210842101c0701c0708421084210842108421ba26],[0x3681e0501e078150781e0781e018060781e0781e3681e0681e0781d0781e0781e01c070781e0781e0781e0781e9229],[0x15058024140240905409024090240601809024090245416009068090241d024090240901c07024090240902409024099a2c],[0xa4140a029054280a03d29006018a50a43d0f429068280a41d0a0280f4a401c07294290f4a578ca47743d8a2d],[0x5900c0315d5855f58d5a5c40c0316a5b96c5c168599714a32],[0x5756157d63590000016a5b96c5c168598eb4233]]
def raw21RunJobs15 : Fin 2 → List ℕ := ![[0xc0300c030500300c1500c0300c0300c060180300c0300c0300c0300ce800c033a00300c0300c0301c0700c0300c0300c0300c03aa7a],[0x140501405050050141501405014050140601805014050140501405014e8014053a005014050140501c0701405014050140501405aa7b]]
def raw21RunJobs16 : Fin 1 → List ℕ := ![[0x6c1bb502b0201bb56ed2057]]
def raw21RunJobs17 : Fin 4 → List ℕ := ![[0x2f10400,0xba04b0,0x15104fe,0xba04bf,0x1520501,0x2e8053f,0xa70540,0x1520542,0x2e90543,0x70545,0x30c0546,0x70548,0x2170549,0x151054b,0x155054c,0x155054e,0xa8054f,0xa80581,0x640582,0x2dd0584,0x720587,0x30e0588,0x1d058a,0xa7058d],[0x1f3058e,0xa80590,0x2eb0591,0x1a0593,0x2080594,0x3160596,0x1810597,0x2dc0599,0xa7059c,0x64059d,0x1f405c3,0x4f05c4,0x5205c9,0xee05ca,0x6405cf,0x4e05d0,0x2de05d2,0x5305d5,0x5305d6,0x2fd05d8,0x1f105db,0x6305dc,0x6405de,0x4f05df],[0x3505e1,0x3505e4,0xee05e5,0x2e405ea,0x4e05eb,0x4f0611,0xe50612,0x320617,0xe90618,0x4e061d,0x2b061e,0x4f0620,0x170623,0x19e0626,0x630629,0x4e062c,0xe5062d,0x170632,0xe90633,0x2e0065f,0x1b0660,0x80665,0x2b066b,0x2df066e],[0x80674,0x2b067a,0x1b067b,0x1b06ad,0x1b06bc]]
def raw21RunJobs18 : Fin 4 → List ℕ := ![[0x2ef0400,0xe204f2,0xa70409,0x1520501,0xe2043c,0x21604f8,0x6040f,0x2160507,0x60442,0x15104fe,0xe10415,0xe1050d,0xa80448,0xa80581,0x640582,0x2d70584,0x30d0587,0x150588,0x217058a,0xa7058d,0x1f3058e,0xa80590,0x1f40591,0x3360593],[0x510594,0x3450596,0x140597,0x2d60599,0xa7059c,0x64059d,0x2e205c3,0x4f05c4,0x18105c9,0x1c05ca,0x6405cf,0x4e05d0,0x2d805d2,0x22a05d5,0x1705d6,0x18105d8,0x1f005db,0x6305dc,0x6405de,0x4f05df,0x20805e1,0x22a05e4,0x1c05e5,0x2e105ea],[0x4e05eb,0x4f0611,0xe50612,0xee0617,0x80618,0x4e061d,0x2b061e,0x4f0620,0x2070623,0xee0626,0x630629,0x4e062c,0xe5062d,0x2070632,0x17c0633,0x2da065f,0x1b0660,0xe90665,0x2b066b,0x2d9066e,0xe90674,0x2b067a,0x1b067b,0x1b06ad],[0x1b06bc]]
def raw21RunJobs19 : Fin 3 → List ℕ := ![[0x3e0400,0xb80445,0xb8044b,0xb8043c,0xc20403,0xc20451,0xc20442,0x6c0409,0x6c0457,0x6c0448,0x6c048a,0xc0040f,0x51045d,0xc00406,0xc00490,0x6e0415,0x6e040c,0x6e044e,0x3e05c3,0x3e05c4,0x21805c9,0x21805ca,0xb605cf,0xb605d0],[0xb605d2,0x19305d5,0x1705d6,0x19305d8,0x7005db,0x7005dc,0x7005de,0x7005df,0x5105e1,0x17405e4,0x17405e5,0x3e05ea,0x3e05eb,0x1e00611,0x1e00612,0x1c0617,0x80618,0xb4061d,0xb4061e,0xb40620,0x170623,0x1c0626,0xdd0629,0xdd062c],[0xdd062d,0x1750632,0x1750633,0x1de065f,0x1de0660,0x2d0665,0x14e066b,0x14e066e,0x80674,0x2b067a,0x1b067b,0x1b06ad,0x1b06bc]]
def raw21RunJobs20 : Fin 3 → List ℕ := ![[0x3e0400,0xb90445,0xb9044b,0xb9043c,0xc30403,0xc30451,0xc30442,0x6d0409,0x6d0457,0x6d0448,0x6d048a,0xc1040f,0x51045d,0xc10406,0xc10490,0x6f0415,0x6f040c,0x6f044e,0x3e05c3,0x3e05c4,0x21905c9,0x21905ca,0xb705cf,0xb705d0],[0xb705d2,0x19505d5,0x1705d6,0x19505d8,0x7105db,0x7105dc,0x7105de,0x7105df,0x5105e1,0x17605e4,0x17605e5,0x3e05ea,0x3e05eb,0x1e10611,0x1e10612,0x1c0617,0x80618,0xb5061d,0xb5061e,0xb50620,0x170623,0x1c0626,0xde0629,0xde062c],[0xde062d,0x1770632,0x1770633,0x1df065f,0x1df0660,0x2d0665,0x14f066b,0x14f066e,0x80674,0x2b067a,0x1b067b,0x1b06ad,0x1b06bc]]
def raw21RunJobs21 : Fin 2 → List ℕ := ![[0x6c1b06c2b020a62982d370dc60180b944e18c1c05c4a1284a0201cb984f7b9ee5fd7f1442e0b82e0b99c05d9c0f03c0f21d875ed7b6e7b000],[0x4010040100201004008040105ed7b040100433d05c10040100203204010040105e97a14410040100419805d98040100421b86c1004010b056]]
def raw21RunJobs22 : Fin 2 → List ℕ := ![[0xfb3fcf941408435090b4fd4450b45d150701747d0746c080710f4851d4951348d9d05d9d4a51949d2b8400],[0xfb3fcf94140843509020fd4450b45d15cf81747d0746c080c90f4851d4951348d9905d994a51949d2b8456]]
def raw21RunJobs23 : Fin 2 → List ℕ := ![[0x80200802008020082d0080200802d18020081c00802008020081cbd0020080200802008020080200802008020080200802a000],[0x7480040100747004010070f56d5b0040100401004010040100401004012ecbb2ec01004010040100401004010060380c01a056]]
def raw21RunJobs24 : Fin 2 → List ℕ := ![[0x80200802008020082d0080200802c5c020081c00802008020081cc64020080200802008020080200802008020080200802a000],[0x71b0040100718004010071a004010040100401004010040100401004010040100401004010040100401004010040100401a056]]
def raw21RunJobs25 : Fin 2 → List ℕ := ![[0xfa3f8f841008431080b4fc4410a459140701747906468080710e4811c491124899a05d9a4a1184992a8400],[0xfa3f8f84100843108020fc4410a45914ce41747906468080c90e4811c491124899605d964a1184992a8456]]
def raw21RunJobs26 : Fin 2 → List ℕ := ![[0x6c1b06c2b020a62982d370dc5f97e0b02c18c1c05c4a1284a0201c0b02c0b02c5f57d1442e0b82e0b99b05d9b0f03c0f21c8702c0b02cb000],[0x380e0380e0200e038080380e5e5790380e03b3b05c0e0380e020320380e0380e5e1781440e0380e0399705d970380e03a1a8680e0380eb056]]
def raw21RunJobs27 : Fin 2 → List ℕ := ![[0x1304c1304c1304c130b41304c1304e2104c130701304c1304c130722304cbf2f8136c00],[0x12894120481288812048128901204812048120481204812048120481204b0a6456]]
def raw21RunJobs28 : Fin 2 → List ℕ := ![[0x110441104411044110b41104411046210441107011044110441107223044bd2f0116c00],[0xf8940f03c0f8880f03c0f8900f03c0f03c0f03c0f03c0f03c0f03c0f03f1d6456]]
def raw21RunJobs29 : Fin 2 → List ℕ := ![[0x54160090241a068090241d0740902409024090240701c0701c09024090240902409024097400],[0x541600902414050090241505409024090240902406018060180902409024096456]]
def raw21RunJobs30 : Fin 2 → List ℕ := ![[0x300c1a0680300c1d0740300c0300c0300c0701c0701c0300c0300c0300c0300c036c00],[0x300c140500300c150540300c0300c0300c06018060180300c0300c035c56]]
def raw21RunJobs31 : Fin 2 → List ℕ := ![[0x551640a0281a0680a0281d0740a0280a0280a0280701c0701c0a0280a0280a0280a0280a7400],[0x551640a028140500a028150540a0280a0280a02806018060180a0280a0280a6456]]
def raw21RunJobs32 : Fin 3 → List ℕ := ![[0x1d50d5d7759f8881d976052769cc735cb068ef069d0745ce73c1d074ef751d274dc4715c270c0701c0701dc8725c671dc0705be6fddcac00],[0x1b6131b86dc360d9ba6e4676edad6b9ac05014051b16c9af6c015054156d5b36d1a5699a36900601806019a96a9a76a1bd9c56],[0x1a20457]]
def raw21RunJobs33 : Fin 3 → List ℕ := ![[0x1d50d5d7759f8881d976052769cc735cb068ef069d0745ce73c1d074ef751d274dc4715c270c0701c0701dc8725c671dc0705be6fddcac00],[0x1b6131b86dc360d9ba6e4676edad6b9ac05014051b16c9af6c015054156d5b36d1a5699a36900601806019a96a9a76a1bd9c56],[0x1a20457]]
def raw21RunJobs34 : Fin 3 → List ℕ := ![[0xbe05300000000000000000000c4c000000000000000000007200000000000000000000000000020000000000000000000000b400],[0x2fe0000000000000000000000000000000000080000000000000000000000000000000000000eba456],[0x457]]
def raw21RunJobs35 : Fin 3 → List ℕ := ![[0x30d40300ef714c0300c5200c0300c0306b110680300c0300c1d0747200c0300c0300c0300c0701c0701c0300c0300c0300c0300c03ac00],[0x31300300c360d80300c6700c0300c03050140500300c0300c150541500c0300c0300c0300c06018060180300c0300c039c56],[0x30457]]
def raw21RunJobs36 : Fin 3 → List ℕ := ![[0x2ac0d6b1abef914eb7ad052ae69aa729806b1206aa2a929ea801d07472aaaa6aa28aa3285a1c0701c0701e94a5a8fa467fa0a789eec0ac00],[0x2601326598c360da6b9a0679b64e9424c050140525696252950150541597a5a9723e902398ec060180601a4892a43916749c56],[0x2360457]]
def raw21RunJobs37 : Fin 2 → List ℕ := ![[0x2fa14c000000000000c400000000000001c80000000000000000000000000000000000000000008400],[0xeb7456]]
def raw21RunJobs38 : Fin 1 → List ℕ := ![[0x50457]]
def raw21RunJobs39 : Fin 3 → List ℕ := ![[0x50400,0x504b0,0x504fe,0x504bf,0x50501,0x5053f,0x50540,0x50542,0x50543,0x70545,0x70546,0x70548,0x70549,0x5054b,0x5054c,0x5054e,0x5054f,0x50581,0x50582,0x50584,0x720587,0x1d0588,0x1d058a,0x5058d],[0x5058e,0x50590,0x50591,0x1a0593,0x1730594,0x3150596,0x1a0597,0x50599,0x5059c,0x5059d,0x505c3,0x505c4,0x5205c9,0x5205ca,0x505cf,0x505d0,0x505d2,0x5305d5,0x5305d6,0x2fc05d8,0x505db,0x505dc,0x505de,0x505df],[0x3505e1,0x3505e4,0x3505e5,0x505ea,0x505eb,0x50611,0x22c0617,0x5061d,0x50620,0xed0623,0x19e0626,0x50629,0x5062c,0xed0632]]
def raw21RunJobs40 : Fin 3 → List ℕ := ![[0x50400,0x504f2,0x50409,0x50501,0x5043c,0x604f8,0x6040f,0x60507,0x60442,0x504fe,0x50415,0x5050d,0x50448,0x50581,0x50582,0x50584,0x150587,0x150588,0x15058a,0x5058d,0x5058e,0x50590,0x50591,0x140593],[0x1730594,0x140596,0x140597,0x50599,0x5059c,0x5059d,0x505c3,0x505c4,0x6705c9,0x6705ca,0x505cf,0x505d0,0x505d2,0x3605d5,0xed05d6,0x3605d8,0x505db,0x505dc,0x505de,0x505df,0x17305e1,0x4c05e4,0x4c05e5,0x505ea],[0x505eb,0x50611,0x22c0617,0x5061d,0x50620,0xed0623,0x22d0626,0x50629,0x5062c,0x17c0632]]
def raw21RunJobs41 : Fin 1 → List ℕ := ![[0x2370457]]
def raw21RunJobs42 : Fin 3 → List ℕ := ![[0x2c10400,0x27c04b0,0x27904fe,0x28304bf,0x2800501,0x292053f,0x2900540,0x2970542,0x2950543,0x70545,0x70546,0x70548,0x70549,0x288054b,0x286054c,0x28d054e,0x28b054f,0x2a90581,0x2a70582,0x2ab0584,0x720587,0x1d0588,0x1d058a,0x2a1058d],[0x29f058e,0x2a50590,0x2a30591,0x1a0593,0x3140596,0x1a0597,0x2990599,0x29d059c,0x29b059d,0x2bb05c3,0x2ba05c4,0x5205c9,0x5205ca,0x2b605cf,0x2b505d0,0x2b805d2,0x5305d5,0x2fb05d8,0x2b005db,0x2b305de,0x2b205df,0x3505e4,0x3505e5,0x2ae05ea],[0x2ad05eb,0x2bf0611,0x22b0617,0x2bd061d,0x2be0620,0x19e0626,0x2bc062c]]
def raw21RunJobs43 : Fin 3 → List ℕ := ![[0x2750400,0x24604f2,0x2440409,0x24b0501,0x249043c,0x604f8,0x6040f,0x60507,0x60442,0x23c04fe,0x23a0415,0x241050d,0x23f0448,0x25d0581,0x25b0582,0x25f0584,0x150587,0x150588,0x15058a,0x255058d,0x253058e,0x2590590,0x2570591,0x140593],[0x140596,0x140597,0x24d0599,0x251059c,0x24f059d,0x26f05c3,0x26e05c4,0x6705c9,0x6705ca,0x26a05cf,0x26905d0,0x26c05d2,0x3605d5,0x3605d8,0x26405db,0x26705de,0x26605df,0x4c05e4,0x4c05e5,0x26205ea,0x26105eb,0x2730611,0x22b0617,0x271061d],[0x2720620,0x22d0626,0x270062c]]
def raw21RunJobs44 : Fin 6 → List ℕ := ![[0xa82a18ac91199,0x100418950119a,0x2b8ae099c,0x314c5099d,0x36cdb09db,0x1dc,0x314c509de,0x3995909e1,0x3995909e4],[0x1004010b379deb19e7,0xb336cdb0dea,0x1eb,0x4b92e4b8c7330cd360d134cd92a1d],[0x4b12c4b0c7330cd360d134cd92a1e,0x2acab0a23,0x535ef5354db39ef1a29,0x7c1f07c1f07c1f1a2c],[0x2f62acab2acab1632,0x98a3288272c4b20e5e97a9e8799ec3238],[0x98a328827080200802008020080203239,0x4b52d4b5a16f1db1a6b],[0x2a0a82a0a82a0a8ac2b0ac8c2318d0200802008006080200802008020080070802008020080207e7a]]
def raw21RunJobs45 : Fin 1 → List ℕ := ![[0x211,0x212,0x25f]]
def raw21RunJobs46 : Fin 4 → List ℕ := ![[0x1cde210de21190,0x141f2140e41191,0xae2b8ae0dcf,0x318c62bcaf2c0b019d2,0xc1e0909d8],[0x942509425094250942509425094253211,0x7c1f07c1f07c1f07c1f07c1f07c1f3212],[0x17ddfcc23061617,0x942509425094251a20],[0x958cc952574c254952541f07dfd0092f4bc1f07d2f10c1f10c1f1cc433c01f10c738b8f08c81f7e5f]]
def raw21RunJobs47 : Fin 41 → List ℕ := ![[0xb414e5d42f374162d0b40bc4b5d0421c0701c01664cb62d86e1b86e300423006c1b06c308c23dcb82e03e88b0],[0x1304d13a4e0164c93e50936500166493c511463cfe],[0xb454f5dc2f378162d4b50bc4b5d8421c4711c416654b72dc6f1bc6f304423046d1b46d30cc33dcb92e43e88bf],[0x1314d53b4e4164cd3f50d37504166513d515473d01],[0x40105ec100401604010040105e84204010040166601004010140a66002f390161284a0bc4b5fc420b82e0b8166703c0f1f5a13f],[0x2589a2789c05898280462589a2789c05898280464140],[0x4c5354ed39059334fd434dd41059994f54551d314d53b4e4164cd3f50d37504166753d515477942],[0x3d4f43d99f3d4f43d9a02143],[0x40156c0100401004012ecbb004010040100401004010080200802008020080200802008020080200802008029145],[0x401004010040200802008022946],[0x40100401004010040100401004010040100401004010080200802008020080200802008020080200802008029148],[0x4c1344e938059324f9424d940059964f144519304d13a4e0164c93e50936500166693c51146794b],[0x380e0380eb1ec6b22ca214c],[0x380e5e40e038160380e0380e5e0420380e0381665c0e0380e0b0a65f82f0b0161284a0bc4b5f4420b82e0b81666c3c0f02ca14e],[0x25c9b27c9d058992844725c9b27c9d0589928447414f],[0x25c9b27c9d058992844725c9b27c9d058992844711c474981],[0x180610646018419064192182,0x3d4f43d9a03d4f43d99f67da02984],[0x48120481204812048120481304c1304c1304c1304cbf2f8135187],[0x481204cbf2f8131988,0x2589a2789c05898280462589a2789c058982804611846498d],[0x5204d5204d1344d198e,0x25c9b27c9d058992844725c9b27c9d058992844711c474990],[0x3c0f03c0f03c1104411044bd2f0113193,0xc0300c0301194],[0x3c0f03c0f03c0f03c0f03c11044110441104411044bd2f0115196],[0x98260982609c2709ca3288272999],[0x2589a2789c05898280462589a2789c058982804611846499c],[0x18061064601841906419219d],[0x1806106419018060641906460184190640701c1906419064190641959cf],[0x2c0b0180602c0b02c0b02c0701c0b02c0b02c0b02c0b49d0],[0x1a186614060198861c680c58e6340701d9063d8b631896283151d5],[0x340d0340d0340d0340d0340d0340d0340d0340d0340d49d6],[0xdcc932006018cb328370e0d53500701cd7358d0348ce33c3851db],[0x324c80180632cca0dcd53500701cd7358d0348ce33c3849dc],[0x1806106419018060641906460184190640701c1906419064190641959de],[0xc0300c0300c0300c0300c0300c03031e1],[0x1015c5815e588400d1695b56b5bd675943439e4,0xe4b12c8395204d1344d1344d29ea],[0x2c0b02c0b02c0b02c0b21eb],[0x2c0b0501402c0b054f302c0b02c0b02c06018063cc0b02c0b02c0b02c1a0680b02c1d3cc0b02c0b02c0b01c0701cf302c0b02c0b02c0b02c0bba1d],[0x10040501401004054f1010040100401006018063c40401004010040101a068040101d3c404010040100401c0701cf101004010040100401004ba1e],[0x340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d0340d9a23],[0xa4140a029054280a0e129006018a50a4e238c29068280a41d0a02838ca401c072942938ca578ca4774e38a29],[0x2c1402c0b0540b02c0b02c060180b02c0b02c0b0680b02c1d02c0b02c0b01c0702c0b02c0b02c0b02c0b8a2c],[0x340d5756157d635900d0356a5b96c5c168599714232]]
def raw21RunJobs48 : Fin 1 → List ℕ := ![[0x100401004050040101501004010040100601804010040100401004012040100481004010040100401c0701004010040100401004aa7a]]
def raw21RunJobs49 : Fin 2 → List ℕ := ![[0x501417c0bce4058500bc2f12c4c108657c04b058360bc65194a937c14108142a84b2a41505635194aa2a8e137d5301806018f7550a938af2b456],[0xb12c50857]]
def raw21RunJobs50 : Fin 3 → List ℕ := ![[0x2f30400,0xba04b0,0x15304fe,0xba04bf,0x1540501,0x2ec053f,0xa90540,0x1540542,0x2350543,0x70545,0x70546,0x70548,0x153054b,0xdf054c,0x155054e,0xaa054f,0xaa0581,0x650582,0xf70584,0x2060587,0x1d0588,0xa9058d,0x4b058e,0xaa0590],[0x1a0593,0x420594,0x2060596,0xdf0599,0xa9059c,0x65059d,0x6505cf,0x2f05d0,0x30305d5,0x30205d6,0x4b05db,0x1f105dc,0x6505de,0x3505e1,0x3505e4,0x4b05ea,0x2f05eb,0x2f061d,0x50061e,0x160623,0xe40629,0x2f062c,0x160632,0x50066b],[0x50067a]]
def raw21RunJobs51 : Fin 3 → List ℕ := ![[0x40d4040130101004010048141a010040101d814f201004010040100401c0701cf2010040100401004010048c00],[0x413004010360100401004050140100401015054f201004010040100401806018f201004010047c56],[0x40457]]
def raw21ChunkNode5791 : AssignmentTree 51 := raw21Word24Context5791.node (raw21Word24Context5791.runTrees raw21RunJobs51)
def raw21ChunkNode5790 : AssignmentTree 51 := raw21Word24Context5790.node [raw21ChunkNode5791]
def raw21ChunkNode5789 : AssignmentTree 51 := raw21Word24Context5789.node [raw21ChunkNode5790]
def raw21ChunkNode4524 : AssignmentTree 51 := raw21Word24Context4524.node (raw21Word24Context4524.runTrees raw21RunJobs50)
def raw21ChunkNode4523 : AssignmentTree 51 := raw21Word24Context4523.node ([raw21ChunkNode4524]++(raw21Word24Context4523.runTrees raw21RunJobs49))
def raw21ChunkNode4522 : AssignmentTree 51 := raw21Word24Context4522.node [raw21ChunkNode4523]
def raw21ChunkNode4521 : AssignmentTree 51 := raw21Word24Context4521.node [raw21ChunkNode4522]
def raw21ChunkNode4520 : AssignmentTree 51 := raw21Word24Context4520.node (([raw21ChunkNode4521]++(raw21Word24Context4520.runTrees raw21RunJobs47))++([raw21ChunkNode5789]++(raw21Word24Context4520.runTrees raw21RunJobs48)))
def raw21ChunkNode4519 : AssignmentTree 51 := raw21Word24Context4519.node ([raw21ChunkNode4520]++(raw21Word24Context4519.runTrees raw21RunJobs46))
def raw21ChunkNode4518 : AssignmentTree 51 := raw21Word24Context4518.node ([raw21ChunkNode4519]++(raw21Word24Context4518.runTrees raw21RunJobs45))
def raw21ChunkNode4517 : AssignmentTree 51 := raw21Word24Context4517.node ([raw21ChunkNode4518]++(raw21Word24Context4517.runTrees raw21RunJobs44))
def raw21ChunkNode3705 : AssignmentTree 51 := raw21Word24Context3705.node (raw21Word24Context3705.runTrees raw21RunJobs43)
def raw21ChunkNode3649 : AssignmentTree 51 := raw21Word24Context3649.node (raw21Word24Context3649.runTrees raw21RunJobs42)
def raw21ChunkNode3648 : AssignmentTree 51 := raw21Word24Context3648.node ([raw21ChunkNode3649]++([raw21ChunkNode3705]++(raw21Word24Context3648.runTrees raw21RunJobs41)))
def raw21ChunkNode3647 : AssignmentTree 51 := raw21Word24Context3647.node [raw21ChunkNode3648]
def raw21ChunkNode3646 : AssignmentTree 51 := raw21Word24Context3646.node [raw21ChunkNode3647]
def raw21ChunkNode3585 : AssignmentTree 51 := raw21Word24Context3585.node (raw21Word24Context3585.runTrees raw21RunJobs40)
def raw21ChunkNode3522 : AssignmentTree 51 := raw21Word24Context3522.node (raw21Word24Context3522.runTrees raw21RunJobs39)
def raw21ChunkNode3521 : AssignmentTree 51 := raw21Word24Context3521.node ([raw21ChunkNode3522]++([raw21ChunkNode3585]++(raw21Word24Context3521.runTrees raw21RunJobs38)))
def raw21ChunkNode3520 : AssignmentTree 51 := raw21Word24Context3520.node [raw21ChunkNode3521]
def raw21ChunkNode3519 : AssignmentTree 51 := raw21Word24Context3519.node [raw21ChunkNode3520]
def raw21ChunkNode3360 : AssignmentTree 51 := raw21Word24Context3360.node (raw21Word24Context3360.runTrees raw21RunJobs37)
def raw21ChunkNode3359 : AssignmentTree 51 := raw21Word24Context3359.node [raw21ChunkNode3360]
def raw21ChunkNode3358 : AssignmentTree 51 := raw21Word24Context3358.node [raw21ChunkNode3359]
def raw21ChunkNode3271 : AssignmentTree 51 := raw21Word24Context3271.node (raw21Word24Context3271.runTrees raw21RunJobs36)
def raw21ChunkNode3270 : AssignmentTree 51 := raw21Word24Context3270.node [raw21ChunkNode3271]
def raw21ChunkNode3269 : AssignmentTree 51 := raw21Word24Context3269.node [raw21ChunkNode3270]
def raw21ChunkNode3182 : AssignmentTree 51 := raw21Word24Context3182.node (raw21Word24Context3182.runTrees raw21RunJobs35)
def raw21ChunkNode3181 : AssignmentTree 51 := raw21Word24Context3181.node [raw21ChunkNode3182]
def raw21ChunkNode3180 : AssignmentTree 51 := raw21Word24Context3180.node [raw21ChunkNode3181]
def raw21ChunkNode3089 : AssignmentTree 51 := raw21Word24Context3089.node (raw21Word24Context3089.runTrees raw21RunJobs34)
def raw21ChunkNode3088 : AssignmentTree 51 := raw21Word24Context3088.node [raw21ChunkNode3089]
def raw21ChunkNode3087 : AssignmentTree 51 := raw21Word24Context3087.node [raw21ChunkNode3088]
def raw21ChunkNode3000 : AssignmentTree 51 := raw21Word24Context3000.node (raw21Word24Context3000.runTrees raw21RunJobs33)
def raw21ChunkNode2999 : AssignmentTree 51 := raw21Word24Context2999.node [raw21ChunkNode3000]
def raw21ChunkNode2998 : AssignmentTree 51 := raw21Word24Context2998.node [raw21ChunkNode2999]
def raw21ChunkNode2911 : AssignmentTree 51 := raw21Word24Context2911.node (raw21Word24Context2911.runTrees raw21RunJobs32)
def raw21ChunkNode2910 : AssignmentTree 51 := raw21Word24Context2910.node [raw21ChunkNode2911]
def raw21ChunkNode2909 : AssignmentTree 51 := raw21Word24Context2909.node [raw21ChunkNode2910]
def raw21ChunkNode2585 : AssignmentTree 51 := raw21Word24Context2585.node (raw21Word24Context2585.runTrees raw21RunJobs31)
def raw21ChunkNode2584 : AssignmentTree 51 := raw21Word24Context2584.node [raw21ChunkNode2585]
def raw21ChunkNode2583 : AssignmentTree 51 := raw21Word24Context2583.node [raw21ChunkNode2584]
def raw21ChunkNode2530 : AssignmentTree 51 := raw21Word24Context2530.node (raw21Word24Context2530.runTrees raw21RunJobs30)
def raw21ChunkNode2529 : AssignmentTree 51 := raw21Word24Context2529.node [raw21ChunkNode2530]
def raw21ChunkNode2528 : AssignmentTree 51 := raw21Word24Context2528.node [raw21ChunkNode2529]
def raw21ChunkNode2471 : AssignmentTree 51 := raw21Word24Context2471.node (raw21Word24Context2471.runTrees raw21RunJobs29)
def raw21ChunkNode2470 : AssignmentTree 51 := raw21Word24Context2470.node [raw21ChunkNode2471]
def raw21ChunkNode2469 : AssignmentTree 51 := raw21Word24Context2469.node [raw21ChunkNode2470]
def raw21ChunkNode1539 : AssignmentTree 51 := raw21Word24Context1539.node (raw21Word24Context1539.runTrees raw21RunJobs28)
def raw21ChunkNode1538 : AssignmentTree 51 := raw21Word24Context1538.node [raw21ChunkNode1539]
def raw21ChunkNode1537 : AssignmentTree 51 := raw21Word24Context1537.node [raw21ChunkNode1538]
def raw21ChunkNode1214 : AssignmentTree 51 := raw21Word24Context1214.node (raw21Word24Context1214.runTrees raw21RunJobs27)
def raw21ChunkNode1213 : AssignmentTree 51 := raw21Word24Context1213.node [raw21ChunkNode1214]
def raw21ChunkNode1212 : AssignmentTree 51 := raw21Word24Context1212.node [raw21ChunkNode1213]
def raw21ChunkNode959 : AssignmentTree 51 := raw21Word24Context959.node (raw21Word24Context959.runTrees raw21RunJobs26)
def raw21ChunkNode958 : AssignmentTree 51 := raw21Word24Context958.node [raw21ChunkNode959]
def raw21ChunkNode957 : AssignmentTree 51 := raw21Word24Context957.node [raw21ChunkNode958]
def raw21ChunkNode861 : AssignmentTree 51 := raw21Word24Context861.node (raw21Word24Context861.runTrees raw21RunJobs25)
def raw21ChunkNode860 : AssignmentTree 51 := raw21Word24Context860.node [raw21ChunkNode861]
def raw21ChunkNode859 : AssignmentTree 51 := raw21Word24Context859.node [raw21ChunkNode860]
def raw21ChunkNode739 : AssignmentTree 51 := raw21Word24Context739.node (raw21Word24Context739.runTrees raw21RunJobs24)
def raw21ChunkNode738 : AssignmentTree 51 := raw21Word24Context738.node [raw21ChunkNode739]
def raw21ChunkNode737 : AssignmentTree 51 := raw21Word24Context737.node [raw21ChunkNode738]
def raw21ChunkNode617 : AssignmentTree 51 := raw21Word24Context617.node (raw21Word24Context617.runTrees raw21RunJobs23)
def raw21ChunkNode616 : AssignmentTree 51 := raw21Word24Context616.node [raw21ChunkNode617]
def raw21ChunkNode615 : AssignmentTree 51 := raw21Word24Context615.node [raw21ChunkNode616]
def raw21ChunkNode519 : AssignmentTree 51 := raw21Word24Context519.node (raw21Word24Context519.runTrees raw21RunJobs22)
def raw21ChunkNode518 : AssignmentTree 51 := raw21Word24Context518.node [raw21ChunkNode519]
def raw21ChunkNode517 : AssignmentTree 51 := raw21Word24Context517.node [raw21ChunkNode518]
def raw21ChunkNode375 : AssignmentTree 51 := raw21Word24Context375.node (raw21Word24Context375.runTrees raw21RunJobs21)
def raw21ChunkNode374 : AssignmentTree 51 := raw21Word24Context374.node [raw21ChunkNode375]
def raw21ChunkNode373 : AssignmentTree 51 := raw21Word24Context373.node [raw21ChunkNode374]
def raw21ChunkNode274 : AssignmentTree 51 := raw21Word24Context274.node (raw21Word24Context274.runTrees raw21RunJobs20)
def raw21ChunkNode273 : AssignmentTree 51 := raw21Word24Context273.node [raw21ChunkNode274]
def raw21ChunkNode272 : AssignmentTree 51 := raw21Word24Context272.node [raw21ChunkNode273]
def raw21ChunkNode271 : AssignmentTree 51 := raw21Word24Context271.node [raw21ChunkNode272]
def raw21ChunkNode172 : AssignmentTree 51 := raw21Word24Context172.node (raw21Word24Context172.runTrees raw21RunJobs19)
def raw21ChunkNode171 : AssignmentTree 51 := raw21Word24Context171.node [raw21ChunkNode172]
def raw21ChunkNode170 : AssignmentTree 51 := raw21Word24Context170.node [raw21ChunkNode171]
def raw21ChunkNode169 : AssignmentTree 51 := raw21Word24Context169.node [raw21ChunkNode170]
def raw21ChunkNode86 : AssignmentTree 51 := raw21Word24Context86.node (raw21Word24Context86.runTrees raw21RunJobs18)
def raw21ChunkNode8 : AssignmentTree 51 := raw21Word24Context8.node (raw21Word24Context8.runTrees raw21RunJobs17)
def raw21ChunkNode7 : AssignmentTree 51 := raw21Word24Context7.node ([raw21ChunkNode8]++([raw21ChunkNode86]++(raw21Word24Context7.runTrees raw21RunJobs16)))
def raw21ChunkNode6 : AssignmentTree 51 := raw21Word24Context6.node [raw21ChunkNode7]
def raw21ChunkNode5 : AssignmentTree 51 := raw21Word24Context5.node [raw21ChunkNode6]
def raw21ChunkNode4 : AssignmentTree 51 := raw21Word24Context4.node ((((([raw21ChunkNode5]++[raw21ChunkNode169])++((raw21Word24Context4.runTrees raw21RunJobs4)++[raw21ChunkNode271]))++(((raw21Word24Context4.runTrees raw21RunJobs5)++[raw21ChunkNode373])++((raw21Word24Context4.runTrees raw21RunJobs6)++[raw21ChunkNode517])))++((((raw21Word24Context4.runTrees raw21RunJobs7)++[raw21ChunkNode615])++((raw21Word24Context4.runTrees raw21RunJobs8)++[raw21ChunkNode737]))++(((raw21Word24Context4.runTrees raw21RunJobs9)++[raw21ChunkNode859])++((raw21Word24Context4.runTrees raw21RunJobs10)++([raw21ChunkNode957]++(raw21Word24Context4.runTrees raw21RunJobs11))))))++(((([raw21ChunkNode1212]++(raw21Word24Context4.runTrees raw21RunJobs12))++([raw21ChunkNode1537]++(raw21Word24Context4.runTrees raw21RunJobs13)))++(([raw21ChunkNode2469]++[raw21ChunkNode2528])++([raw21ChunkNode2583]++(raw21Word24Context4.runTrees raw21RunJobs14))))++((([raw21ChunkNode2909]++[raw21ChunkNode2998])++([raw21ChunkNode3087]++[raw21ChunkNode3180]))++(([raw21ChunkNode3269]++[raw21ChunkNode3358])++((raw21Word24Context4.runTrees raw21RunJobs15)++([raw21ChunkNode3519]++[raw21ChunkNode3646]))))))
def raw21ChunkNode3 : AssignmentTree 51 := raw21Word24Context3.node ([raw21ChunkNode4]++(raw21Word24Context3.runTrees raw21RunJobs3))
def raw21ChunkNode2 : AssignmentTree 51 := raw21Word24Context2.node ([raw21ChunkNode3]++(raw21Word24Context2.runTrees raw21RunJobs2))
def raw21ChunkNode1 : AssignmentTree 51 := raw21Word24Context1.node ([raw21ChunkNode2]++(raw21Word24Context1.runTrees raw21RunJobs1))
def raw21ChunkNode0 : AssignmentTree 51 := raw21Word24Context0.node ([raw21ChunkNode1]++([raw21ChunkNode4517]++(raw21Word24Context0.runTrees raw21RunJobs0)))
theorem raw21_chunk_root_eq : raw21ChunkNode0.assignment=raw21ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel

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
theorem raw21_run_checked_0 : ∀i : Fin 1,raw21Word24Context0.check (raw21RunJobs0 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw21_run_checked_1 : ∀i : Fin 7,raw21Word24Context1.check (raw21RunJobs1 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_2 : ∀i : Fin 1,raw21Word24Context2.check (raw21RunJobs2 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw21_run_checked_3 : ∀i : Fin 4,raw21Word24Context3.check (raw21RunJobs3 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_4 : ∀i : Fin 1,raw21Word24Context4.check (raw21RunJobs4 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw21_run_checked_5 : ∀i : Fin 1,raw21Word24Context4.check (raw21RunJobs5 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw21_run_checked_6 : ∀i : Fin 1,raw21Word24Context4.check (raw21RunJobs6 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw21_run_checked_7 : ∀i : Fin 1,raw21Word24Context4.check (raw21RunJobs7 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw21_run_checked_8 : ∀i : Fin 1,raw21Word24Context4.check (raw21RunJobs8 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw21_run_checked_9 : ∀i : Fin 1,raw21Word24Context4.check (raw21RunJobs9 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw21_run_checked_10 : ∀i : Fin 1,raw21Word24Context4.check (raw21RunJobs10 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw21_run_checked_11 : ∀i : Fin 4,raw21Word24Context4.check (raw21RunJobs11 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_12 : ∀i : Fin 8,raw21Word24Context4.check (raw21RunJobs12 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_13 : ∀i : Fin 27,raw21Word24Context4.check (raw21RunJobs13 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_14 : ∀i : Fin 7,raw21Word24Context4.check (raw21RunJobs14 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_15 : ∀i : Fin 2,raw21Word24Context4.check (raw21RunJobs15 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_16 : ∀i : Fin 1,raw21Word24Context7.check (raw21RunJobs16 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw21_run_checked_17 : ∀i : Fin 4,raw21Word24Context8.check (raw21RunJobs17 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_18 : ∀i : Fin 4,raw21Word24Context86.check (raw21RunJobs18 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_19 : ∀i : Fin 3,raw21Word24Context172.check (raw21RunJobs19 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_20 : ∀i : Fin 3,raw21Word24Context274.check (raw21RunJobs20 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_21 : ∀i : Fin 2,raw21Word24Context375.check (raw21RunJobs21 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_22 : ∀i : Fin 2,raw21Word24Context519.check (raw21RunJobs22 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_23 : ∀i : Fin 2,raw21Word24Context617.check (raw21RunJobs23 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_24 : ∀i : Fin 2,raw21Word24Context739.check (raw21RunJobs24 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_25 : ∀i : Fin 2,raw21Word24Context861.check (raw21RunJobs25 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_26 : ∀i : Fin 2,raw21Word24Context959.check (raw21RunJobs26 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_27 : ∀i : Fin 2,raw21Word24Context1214.check (raw21RunJobs27 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_28 : ∀i : Fin 2,raw21Word24Context1539.check (raw21RunJobs28 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_29 : ∀i : Fin 2,raw21Word24Context2471.check (raw21RunJobs29 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_30 : ∀i : Fin 2,raw21Word24Context2530.check (raw21RunJobs30 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_31 : ∀i : Fin 2,raw21Word24Context2585.check (raw21RunJobs31 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_32 : ∀i : Fin 3,raw21Word24Context2911.check (raw21RunJobs32 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_33 : ∀i : Fin 3,raw21Word24Context3000.check (raw21RunJobs33 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_34 : ∀i : Fin 3,raw21Word24Context3089.check (raw21RunJobs34 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_35 : ∀i : Fin 3,raw21Word24Context3182.check (raw21RunJobs35 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_36 : ∀i : Fin 3,raw21Word24Context3271.check (raw21RunJobs36 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_37 : ∀i : Fin 2,raw21Word24Context3360.check (raw21RunJobs37 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_38 : ∀i : Fin 1,raw21Word24Context3521.check (raw21RunJobs38 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw21_run_checked_39 : ∀i : Fin 3,raw21Word24Context3522.check (raw21RunJobs39 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_40 : ∀i : Fin 3,raw21Word24Context3585.check (raw21RunJobs40 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_41 : ∀i : Fin 1,raw21Word24Context3648.check (raw21RunJobs41 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw21_run_checked_42 : ∀i : Fin 3,raw21Word24Context3649.check (raw21RunJobs42 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_43 : ∀i : Fin 3,raw21Word24Context3705.check (raw21RunJobs43 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_44 : ∀i : Fin 6,raw21Word24Context4517.check (raw21RunJobs44 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_45 : ∀i : Fin 1,raw21Word24Context4518.check (raw21RunJobs45 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw21_run_checked_46 : ∀i : Fin 4,raw21Word24Context4519.check (raw21RunJobs46 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_47 : ∀i : Fin 41,raw21Word24Context4520.check (raw21RunJobs47 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_48 : ∀i : Fin 1,raw21Word24Context4520.check (raw21RunJobs48 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw21_run_checked_49 : ∀i : Fin 2,raw21Word24Context4523.check (raw21RunJobs49 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_50 : ∀i : Fin 3,raw21Word24Context4524.check (raw21RunJobs50 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_run_checked_51 : ∀i : Fin 3,raw21Word24Context5791.check (raw21RunJobs51 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_chunk_evidence_5791 : raw21Word24Context5791.E raw21ChunkNode5791 :=
  PatternContext.step (ctx:=raw21Word24Context5791) raw21_chunk_children_5791 (raw21Word24Context5791.runEvidence raw21_run_checked_51)
theorem raw21_chunk_evidence_5790 : raw21Word24Context5790.E raw21ChunkNode5790 :=
  PatternContext.step (ctx:=raw21Word24Context5790) raw21_chunk_children_5790 (refinementEvidence_singleton raw21_chunk_evidence_5791)
theorem raw21_chunk_evidence_5789 : raw21Word24Context5789.E raw21ChunkNode5789 :=
  PatternContext.step (ctx:=raw21Word24Context5789) raw21_chunk_children_5789 (refinementEvidence_singleton raw21_chunk_evidence_5790)
theorem raw21_chunk_evidence_4524 : raw21Word24Context4524.E raw21ChunkNode4524 :=
  PatternContext.step (ctx:=raw21Word24Context4524) raw21_chunk_children_4524 (raw21Word24Context4524.runEvidence raw21_run_checked_50)
theorem raw21_chunk_evidence_4523 : raw21Word24Context4523.E raw21ChunkNode4523 :=
  PatternContext.step (ctx:=raw21Word24Context4523) raw21_chunk_children_4523 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4524) (raw21Word24Context4523.runEvidence raw21_run_checked_49))
theorem raw21_chunk_evidence_4522 : raw21Word24Context4522.E raw21ChunkNode4522 :=
  PatternContext.step (ctx:=raw21Word24Context4522) raw21_chunk_children_4522 (refinementEvidence_singleton raw21_chunk_evidence_4523)
theorem raw21_chunk_evidence_4521 : raw21Word24Context4521.E raw21ChunkNode4521 :=
  PatternContext.step (ctx:=raw21Word24Context4521) raw21_chunk_children_4521 (refinementEvidence_singleton raw21_chunk_evidence_4522)
theorem raw21_chunk_evidence_4520 : raw21Word24Context4520.E raw21ChunkNode4520 :=
  PatternContext.step (ctx:=raw21Word24Context4520) raw21_chunk_children_4520 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4521) (raw21Word24Context4520.runEvidence raw21_run_checked_47)) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_5789) (raw21Word24Context4520.runEvidence raw21_run_checked_48)))
theorem raw21_chunk_evidence_4519 : raw21Word24Context4519.E raw21ChunkNode4519 :=
  PatternContext.step (ctx:=raw21Word24Context4519) raw21_chunk_children_4519 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4520) (raw21Word24Context4519.runEvidence raw21_run_checked_46))
theorem raw21_chunk_evidence_4518 : raw21Word24Context4518.E raw21ChunkNode4518 :=
  PatternContext.step (ctx:=raw21Word24Context4518) raw21_chunk_children_4518 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4519) (raw21Word24Context4518.runEvidence raw21_run_checked_45))
theorem raw21_chunk_evidence_4517 : raw21Word24Context4517.E raw21ChunkNode4517 :=
  PatternContext.step (ctx:=raw21Word24Context4517) raw21_chunk_children_4517 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4518) (raw21Word24Context4517.runEvidence raw21_run_checked_44))
theorem raw21_chunk_evidence_3705 : raw21Word24Context3705.E raw21ChunkNode3705 :=
  PatternContext.step (ctx:=raw21Word24Context3705) raw21_chunk_children_3705 (raw21Word24Context3705.runEvidence raw21_run_checked_43)
theorem raw21_chunk_evidence_3649 : raw21Word24Context3649.E raw21ChunkNode3649 :=
  PatternContext.step (ctx:=raw21Word24Context3649) raw21_chunk_children_3649 (raw21Word24Context3649.runEvidence raw21_run_checked_42)
theorem raw21_chunk_evidence_3648 : raw21Word24Context3648.E raw21ChunkNode3648 :=
  PatternContext.step (ctx:=raw21Word24Context3648) raw21_chunk_children_3648 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3649) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3705) (raw21Word24Context3648.runEvidence raw21_run_checked_41)))
theorem raw21_chunk_evidence_3647 : raw21Word24Context3647.E raw21ChunkNode3647 :=
  PatternContext.step (ctx:=raw21Word24Context3647) raw21_chunk_children_3647 (refinementEvidence_singleton raw21_chunk_evidence_3648)
theorem raw21_chunk_evidence_3646 : raw21Word24Context3646.E raw21ChunkNode3646 :=
  PatternContext.step (ctx:=raw21Word24Context3646) raw21_chunk_children_3646 (refinementEvidence_singleton raw21_chunk_evidence_3647)
theorem raw21_chunk_evidence_3585 : raw21Word24Context3585.E raw21ChunkNode3585 :=
  PatternContext.step (ctx:=raw21Word24Context3585) raw21_chunk_children_3585 (raw21Word24Context3585.runEvidence raw21_run_checked_40)
theorem raw21_chunk_evidence_3522 : raw21Word24Context3522.E raw21ChunkNode3522 :=
  PatternContext.step (ctx:=raw21Word24Context3522) raw21_chunk_children_3522 (raw21Word24Context3522.runEvidence raw21_run_checked_39)
theorem raw21_chunk_evidence_3521 : raw21Word24Context3521.E raw21ChunkNode3521 :=
  PatternContext.step (ctx:=raw21Word24Context3521) raw21_chunk_children_3521 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3522) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3585) (raw21Word24Context3521.runEvidence raw21_run_checked_38)))
theorem raw21_chunk_evidence_3520 : raw21Word24Context3520.E raw21ChunkNode3520 :=
  PatternContext.step (ctx:=raw21Word24Context3520) raw21_chunk_children_3520 (refinementEvidence_singleton raw21_chunk_evidence_3521)
theorem raw21_chunk_evidence_3519 : raw21Word24Context3519.E raw21ChunkNode3519 :=
  PatternContext.step (ctx:=raw21Word24Context3519) raw21_chunk_children_3519 (refinementEvidence_singleton raw21_chunk_evidence_3520)
theorem raw21_chunk_evidence_3360 : raw21Word24Context3360.E raw21ChunkNode3360 :=
  PatternContext.step (ctx:=raw21Word24Context3360) raw21_chunk_children_3360 (raw21Word24Context3360.runEvidence raw21_run_checked_37)
theorem raw21_chunk_evidence_3359 : raw21Word24Context3359.E raw21ChunkNode3359 :=
  PatternContext.step (ctx:=raw21Word24Context3359) raw21_chunk_children_3359 (refinementEvidence_singleton raw21_chunk_evidence_3360)
theorem raw21_chunk_evidence_3358 : raw21Word24Context3358.E raw21ChunkNode3358 :=
  PatternContext.step (ctx:=raw21Word24Context3358) raw21_chunk_children_3358 (refinementEvidence_singleton raw21_chunk_evidence_3359)
theorem raw21_chunk_evidence_3271 : raw21Word24Context3271.E raw21ChunkNode3271 :=
  PatternContext.step (ctx:=raw21Word24Context3271) raw21_chunk_children_3271 (raw21Word24Context3271.runEvidence raw21_run_checked_36)
theorem raw21_chunk_evidence_3270 : raw21Word24Context3270.E raw21ChunkNode3270 :=
  PatternContext.step (ctx:=raw21Word24Context3270) raw21_chunk_children_3270 (refinementEvidence_singleton raw21_chunk_evidence_3271)
theorem raw21_chunk_evidence_3269 : raw21Word24Context3269.E raw21ChunkNode3269 :=
  PatternContext.step (ctx:=raw21Word24Context3269) raw21_chunk_children_3269 (refinementEvidence_singleton raw21_chunk_evidence_3270)
theorem raw21_chunk_evidence_3182 : raw21Word24Context3182.E raw21ChunkNode3182 :=
  PatternContext.step (ctx:=raw21Word24Context3182) raw21_chunk_children_3182 (raw21Word24Context3182.runEvidence raw21_run_checked_35)
theorem raw21_chunk_evidence_3181 : raw21Word24Context3181.E raw21ChunkNode3181 :=
  PatternContext.step (ctx:=raw21Word24Context3181) raw21_chunk_children_3181 (refinementEvidence_singleton raw21_chunk_evidence_3182)
theorem raw21_chunk_evidence_3180 : raw21Word24Context3180.E raw21ChunkNode3180 :=
  PatternContext.step (ctx:=raw21Word24Context3180) raw21_chunk_children_3180 (refinementEvidence_singleton raw21_chunk_evidence_3181)
theorem raw21_chunk_evidence_3089 : raw21Word24Context3089.E raw21ChunkNode3089 :=
  PatternContext.step (ctx:=raw21Word24Context3089) raw21_chunk_children_3089 (raw21Word24Context3089.runEvidence raw21_run_checked_34)
theorem raw21_chunk_evidence_3088 : raw21Word24Context3088.E raw21ChunkNode3088 :=
  PatternContext.step (ctx:=raw21Word24Context3088) raw21_chunk_children_3088 (refinementEvidence_singleton raw21_chunk_evidence_3089)
theorem raw21_chunk_evidence_3087 : raw21Word24Context3087.E raw21ChunkNode3087 :=
  PatternContext.step (ctx:=raw21Word24Context3087) raw21_chunk_children_3087 (refinementEvidence_singleton raw21_chunk_evidence_3088)
theorem raw21_chunk_evidence_3000 : raw21Word24Context3000.E raw21ChunkNode3000 :=
  PatternContext.step (ctx:=raw21Word24Context3000) raw21_chunk_children_3000 (raw21Word24Context3000.runEvidence raw21_run_checked_33)
theorem raw21_chunk_evidence_2999 : raw21Word24Context2999.E raw21ChunkNode2999 :=
  PatternContext.step (ctx:=raw21Word24Context2999) raw21_chunk_children_2999 (refinementEvidence_singleton raw21_chunk_evidence_3000)
theorem raw21_chunk_evidence_2998 : raw21Word24Context2998.E raw21ChunkNode2998 :=
  PatternContext.step (ctx:=raw21Word24Context2998) raw21_chunk_children_2998 (refinementEvidence_singleton raw21_chunk_evidence_2999)
theorem raw21_chunk_evidence_2911 : raw21Word24Context2911.E raw21ChunkNode2911 :=
  PatternContext.step (ctx:=raw21Word24Context2911) raw21_chunk_children_2911 (raw21Word24Context2911.runEvidence raw21_run_checked_32)
theorem raw21_chunk_evidence_2910 : raw21Word24Context2910.E raw21ChunkNode2910 :=
  PatternContext.step (ctx:=raw21Word24Context2910) raw21_chunk_children_2910 (refinementEvidence_singleton raw21_chunk_evidence_2911)
theorem raw21_chunk_evidence_2909 : raw21Word24Context2909.E raw21ChunkNode2909 :=
  PatternContext.step (ctx:=raw21Word24Context2909) raw21_chunk_children_2909 (refinementEvidence_singleton raw21_chunk_evidence_2910)
theorem raw21_chunk_evidence_2585 : raw21Word24Context2585.E raw21ChunkNode2585 :=
  PatternContext.step (ctx:=raw21Word24Context2585) raw21_chunk_children_2585 (raw21Word24Context2585.runEvidence raw21_run_checked_31)
theorem raw21_chunk_evidence_2584 : raw21Word24Context2584.E raw21ChunkNode2584 :=
  PatternContext.step (ctx:=raw21Word24Context2584) raw21_chunk_children_2584 (refinementEvidence_singleton raw21_chunk_evidence_2585)
theorem raw21_chunk_evidence_2583 : raw21Word24Context2583.E raw21ChunkNode2583 :=
  PatternContext.step (ctx:=raw21Word24Context2583) raw21_chunk_children_2583 (refinementEvidence_singleton raw21_chunk_evidence_2584)
theorem raw21_chunk_evidence_2530 : raw21Word24Context2530.E raw21ChunkNode2530 :=
  PatternContext.step (ctx:=raw21Word24Context2530) raw21_chunk_children_2530 (raw21Word24Context2530.runEvidence raw21_run_checked_30)
theorem raw21_chunk_evidence_2529 : raw21Word24Context2529.E raw21ChunkNode2529 :=
  PatternContext.step (ctx:=raw21Word24Context2529) raw21_chunk_children_2529 (refinementEvidence_singleton raw21_chunk_evidence_2530)
theorem raw21_chunk_evidence_2528 : raw21Word24Context2528.E raw21ChunkNode2528 :=
  PatternContext.step (ctx:=raw21Word24Context2528) raw21_chunk_children_2528 (refinementEvidence_singleton raw21_chunk_evidence_2529)
theorem raw21_chunk_evidence_2471 : raw21Word24Context2471.E raw21ChunkNode2471 :=
  PatternContext.step (ctx:=raw21Word24Context2471) raw21_chunk_children_2471 (raw21Word24Context2471.runEvidence raw21_run_checked_29)
theorem raw21_chunk_evidence_2470 : raw21Word24Context2470.E raw21ChunkNode2470 :=
  PatternContext.step (ctx:=raw21Word24Context2470) raw21_chunk_children_2470 (refinementEvidence_singleton raw21_chunk_evidence_2471)
theorem raw21_chunk_evidence_2469 : raw21Word24Context2469.E raw21ChunkNode2469 :=
  PatternContext.step (ctx:=raw21Word24Context2469) raw21_chunk_children_2469 (refinementEvidence_singleton raw21_chunk_evidence_2470)
theorem raw21_chunk_evidence_1539 : raw21Word24Context1539.E raw21ChunkNode1539 :=
  PatternContext.step (ctx:=raw21Word24Context1539) raw21_chunk_children_1539 (raw21Word24Context1539.runEvidence raw21_run_checked_28)
theorem raw21_chunk_evidence_1538 : raw21Word24Context1538.E raw21ChunkNode1538 :=
  PatternContext.step (ctx:=raw21Word24Context1538) raw21_chunk_children_1538 (refinementEvidence_singleton raw21_chunk_evidence_1539)
theorem raw21_chunk_evidence_1537 : raw21Word24Context1537.E raw21ChunkNode1537 :=
  PatternContext.step (ctx:=raw21Word24Context1537) raw21_chunk_children_1537 (refinementEvidence_singleton raw21_chunk_evidence_1538)
theorem raw21_chunk_evidence_1214 : raw21Word24Context1214.E raw21ChunkNode1214 :=
  PatternContext.step (ctx:=raw21Word24Context1214) raw21_chunk_children_1214 (raw21Word24Context1214.runEvidence raw21_run_checked_27)
theorem raw21_chunk_evidence_1213 : raw21Word24Context1213.E raw21ChunkNode1213 :=
  PatternContext.step (ctx:=raw21Word24Context1213) raw21_chunk_children_1213 (refinementEvidence_singleton raw21_chunk_evidence_1214)
theorem raw21_chunk_evidence_1212 : raw21Word24Context1212.E raw21ChunkNode1212 :=
  PatternContext.step (ctx:=raw21Word24Context1212) raw21_chunk_children_1212 (refinementEvidence_singleton raw21_chunk_evidence_1213)
theorem raw21_chunk_evidence_959 : raw21Word24Context959.E raw21ChunkNode959 :=
  PatternContext.step (ctx:=raw21Word24Context959) raw21_chunk_children_959 (raw21Word24Context959.runEvidence raw21_run_checked_26)
theorem raw21_chunk_evidence_958 : raw21Word24Context958.E raw21ChunkNode958 :=
  PatternContext.step (ctx:=raw21Word24Context958) raw21_chunk_children_958 (refinementEvidence_singleton raw21_chunk_evidence_959)
theorem raw21_chunk_evidence_957 : raw21Word24Context957.E raw21ChunkNode957 :=
  PatternContext.step (ctx:=raw21Word24Context957) raw21_chunk_children_957 (refinementEvidence_singleton raw21_chunk_evidence_958)
theorem raw21_chunk_evidence_861 : raw21Word24Context861.E raw21ChunkNode861 :=
  PatternContext.step (ctx:=raw21Word24Context861) raw21_chunk_children_861 (raw21Word24Context861.runEvidence raw21_run_checked_25)
theorem raw21_chunk_evidence_860 : raw21Word24Context860.E raw21ChunkNode860 :=
  PatternContext.step (ctx:=raw21Word24Context860) raw21_chunk_children_860 (refinementEvidence_singleton raw21_chunk_evidence_861)
theorem raw21_chunk_evidence_859 : raw21Word24Context859.E raw21ChunkNode859 :=
  PatternContext.step (ctx:=raw21Word24Context859) raw21_chunk_children_859 (refinementEvidence_singleton raw21_chunk_evidence_860)
theorem raw21_chunk_evidence_739 : raw21Word24Context739.E raw21ChunkNode739 :=
  PatternContext.step (ctx:=raw21Word24Context739) raw21_chunk_children_739 (raw21Word24Context739.runEvidence raw21_run_checked_24)
theorem raw21_chunk_evidence_738 : raw21Word24Context738.E raw21ChunkNode738 :=
  PatternContext.step (ctx:=raw21Word24Context738) raw21_chunk_children_738 (refinementEvidence_singleton raw21_chunk_evidence_739)
theorem raw21_chunk_evidence_737 : raw21Word24Context737.E raw21ChunkNode737 :=
  PatternContext.step (ctx:=raw21Word24Context737) raw21_chunk_children_737 (refinementEvidence_singleton raw21_chunk_evidence_738)
theorem raw21_chunk_evidence_617 : raw21Word24Context617.E raw21ChunkNode617 :=
  PatternContext.step (ctx:=raw21Word24Context617) raw21_chunk_children_617 (raw21Word24Context617.runEvidence raw21_run_checked_23)
theorem raw21_chunk_evidence_616 : raw21Word24Context616.E raw21ChunkNode616 :=
  PatternContext.step (ctx:=raw21Word24Context616) raw21_chunk_children_616 (refinementEvidence_singleton raw21_chunk_evidence_617)
theorem raw21_chunk_evidence_615 : raw21Word24Context615.E raw21ChunkNode615 :=
  PatternContext.step (ctx:=raw21Word24Context615) raw21_chunk_children_615 (refinementEvidence_singleton raw21_chunk_evidence_616)
theorem raw21_chunk_evidence_519 : raw21Word24Context519.E raw21ChunkNode519 :=
  PatternContext.step (ctx:=raw21Word24Context519) raw21_chunk_children_519 (raw21Word24Context519.runEvidence raw21_run_checked_22)
theorem raw21_chunk_evidence_518 : raw21Word24Context518.E raw21ChunkNode518 :=
  PatternContext.step (ctx:=raw21Word24Context518) raw21_chunk_children_518 (refinementEvidence_singleton raw21_chunk_evidence_519)
theorem raw21_chunk_evidence_517 : raw21Word24Context517.E raw21ChunkNode517 :=
  PatternContext.step (ctx:=raw21Word24Context517) raw21_chunk_children_517 (refinementEvidence_singleton raw21_chunk_evidence_518)
theorem raw21_chunk_evidence_375 : raw21Word24Context375.E raw21ChunkNode375 :=
  PatternContext.step (ctx:=raw21Word24Context375) raw21_chunk_children_375 (raw21Word24Context375.runEvidence raw21_run_checked_21)
theorem raw21_chunk_evidence_374 : raw21Word24Context374.E raw21ChunkNode374 :=
  PatternContext.step (ctx:=raw21Word24Context374) raw21_chunk_children_374 (refinementEvidence_singleton raw21_chunk_evidence_375)
theorem raw21_chunk_evidence_373 : raw21Word24Context373.E raw21ChunkNode373 :=
  PatternContext.step (ctx:=raw21Word24Context373) raw21_chunk_children_373 (refinementEvidence_singleton raw21_chunk_evidence_374)
theorem raw21_chunk_evidence_274 : raw21Word24Context274.E raw21ChunkNode274 :=
  PatternContext.step (ctx:=raw21Word24Context274) raw21_chunk_children_274 (raw21Word24Context274.runEvidence raw21_run_checked_20)
theorem raw21_chunk_evidence_273 : raw21Word24Context273.E raw21ChunkNode273 :=
  PatternContext.step (ctx:=raw21Word24Context273) raw21_chunk_children_273 (refinementEvidence_singleton raw21_chunk_evidence_274)
theorem raw21_chunk_evidence_272 : raw21Word24Context272.E raw21ChunkNode272 :=
  PatternContext.step (ctx:=raw21Word24Context272) raw21_chunk_children_272 (refinementEvidence_singleton raw21_chunk_evidence_273)
theorem raw21_chunk_evidence_271 : raw21Word24Context271.E raw21ChunkNode271 :=
  PatternContext.step (ctx:=raw21Word24Context271) raw21_chunk_children_271 (refinementEvidence_singleton raw21_chunk_evidence_272)
theorem raw21_chunk_evidence_172 : raw21Word24Context172.E raw21ChunkNode172 :=
  PatternContext.step (ctx:=raw21Word24Context172) raw21_chunk_children_172 (raw21Word24Context172.runEvidence raw21_run_checked_19)
theorem raw21_chunk_evidence_171 : raw21Word24Context171.E raw21ChunkNode171 :=
  PatternContext.step (ctx:=raw21Word24Context171) raw21_chunk_children_171 (refinementEvidence_singleton raw21_chunk_evidence_172)
theorem raw21_chunk_evidence_170 : raw21Word24Context170.E raw21ChunkNode170 :=
  PatternContext.step (ctx:=raw21Word24Context170) raw21_chunk_children_170 (refinementEvidence_singleton raw21_chunk_evidence_171)
theorem raw21_chunk_evidence_169 : raw21Word24Context169.E raw21ChunkNode169 :=
  PatternContext.step (ctx:=raw21Word24Context169) raw21_chunk_children_169 (refinementEvidence_singleton raw21_chunk_evidence_170)
theorem raw21_chunk_evidence_86 : raw21Word24Context86.E raw21ChunkNode86 :=
  PatternContext.step (ctx:=raw21Word24Context86) raw21_chunk_children_86 (raw21Word24Context86.runEvidence raw21_run_checked_18)
theorem raw21_chunk_evidence_8 : raw21Word24Context8.E raw21ChunkNode8 :=
  PatternContext.step (ctx:=raw21Word24Context8) raw21_chunk_children_8 (raw21Word24Context8.runEvidence raw21_run_checked_17)
theorem raw21_chunk_evidence_7 : raw21Word24Context7.E raw21ChunkNode7 :=
  PatternContext.step (ctx:=raw21Word24Context7) raw21_chunk_children_7 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_8) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_86) (raw21Word24Context7.runEvidence raw21_run_checked_16)))
theorem raw21_chunk_evidence_6 : raw21Word24Context6.E raw21ChunkNode6 :=
  PatternContext.step (ctx:=raw21Word24Context6) raw21_chunk_children_6 (refinementEvidence_singleton raw21_chunk_evidence_7)
theorem raw21_chunk_evidence_5 : raw21Word24Context5.E raw21ChunkNode5 :=
  PatternContext.step (ctx:=raw21Word24Context5) raw21_chunk_children_5 (refinementEvidence_singleton raw21_chunk_evidence_6)
theorem raw21_chunk_evidence_4 : raw21Word24Context4.E raw21ChunkNode4 :=
  PatternContext.step (ctx:=raw21Word24Context4) raw21_chunk_children_4 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_5) (refinementEvidence_singleton raw21_chunk_evidence_169)) (refinementEvidence_append (raw21Word24Context4.runEvidence raw21_run_checked_4) (refinementEvidence_singleton raw21_chunk_evidence_271))) (refinementEvidence_append (refinementEvidence_append (raw21Word24Context4.runEvidence raw21_run_checked_5) (refinementEvidence_singleton raw21_chunk_evidence_373)) (refinementEvidence_append (raw21Word24Context4.runEvidence raw21_run_checked_6) (refinementEvidence_singleton raw21_chunk_evidence_517)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (raw21Word24Context4.runEvidence raw21_run_checked_7) (refinementEvidence_singleton raw21_chunk_evidence_615)) (refinementEvidence_append (raw21Word24Context4.runEvidence raw21_run_checked_8) (refinementEvidence_singleton raw21_chunk_evidence_737))) (refinementEvidence_append (refinementEvidence_append (raw21Word24Context4.runEvidence raw21_run_checked_9) (refinementEvidence_singleton raw21_chunk_evidence_859)) (refinementEvidence_append (raw21Word24Context4.runEvidence raw21_run_checked_10) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_957) (raw21Word24Context4.runEvidence raw21_run_checked_11)))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_1212) (raw21Word24Context4.runEvidence raw21_run_checked_12)) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_1537) (raw21Word24Context4.runEvidence raw21_run_checked_13))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2469) (refinementEvidence_singleton raw21_chunk_evidence_2528)) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2583) (raw21Word24Context4.runEvidence raw21_run_checked_14)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2909) (refinementEvidence_singleton raw21_chunk_evidence_2998)) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3087) (refinementEvidence_singleton raw21_chunk_evidence_3180))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3269) (refinementEvidence_singleton raw21_chunk_evidence_3358)) (refinementEvidence_append (raw21Word24Context4.runEvidence raw21_run_checked_15) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3519) (refinementEvidence_singleton raw21_chunk_evidence_3646)))))))
theorem raw21_chunk_evidence_3 : raw21Word24Context3.E raw21ChunkNode3 :=
  PatternContext.step (ctx:=raw21Word24Context3) raw21_chunk_children_3 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4) (raw21Word24Context3.runEvidence raw21_run_checked_3))
theorem raw21_chunk_evidence_2 : raw21Word24Context2.E raw21ChunkNode2 :=
  PatternContext.step (ctx:=raw21Word24Context2) raw21_chunk_children_2 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3) (raw21Word24Context2.runEvidence raw21_run_checked_2))
theorem raw21_chunk_evidence_1 : raw21Word24Context1.E raw21ChunkNode1 :=
  PatternContext.step (ctx:=raw21Word24Context1) raw21_chunk_children_1 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2) (raw21Word24Context1.runEvidence raw21_run_checked_1))
theorem raw21_chunk_evidence_0 : raw21Word24Context0.E raw21ChunkNode0 :=
  PatternContext.step (ctx:=raw21Word24Context0) raw21_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4517) (raw21Word24Context0.runEvidence raw21_run_checked_0)))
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
