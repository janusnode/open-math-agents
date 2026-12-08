import RankInputs18
import ParityPrune
import PackedHybridCandidateRunCore
import CandidateParity
import CachedWordCore
import PoolInputs18

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
abbrev raw18EdgeValues : List (ℕ×ℕ) := rawPatch18.target.edges
theorem raw18_edge_values : rawPatch18.target.edges=raw18EdgeValues := rfl

def raw18ChunkTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw18ChunkPrune : PartialState (Fin 44) → Bool :=
  parityArcPrune (patchParityAnchor rawPatch18 rawPatch18_positive) raw18CompactLengthOracle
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

end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open SimpleGraph
def raw18Word24Stage : HybridStage 44 := ⟨raw18EdgeValues,raw18ChunkTargets,cachedFoldLeaf (n:=44) raw18PooledWords raw18ChunkTargets raw18EdgeValues,(fun _ _ _ h => cachedFoldLeaf_sound raw18_pool_checked h),raw18ChunkPrune,7,(foldParityCandidates (cachedFoldLeaf raw18PooledWords raw18ChunkTargets raw18EdgeValues) (patchParityAnchor rawPatch18 rawPatch18_positive) raw18CompactLengthOracle),(foldParityCandidates_eq (cachedFoldLeaf raw18PooledWords raw18ChunkTargets raw18EdgeValues) (patchParityAnchor rawPatch18 rawPatch18_positive) raw18CompactLengthOracle)⟩
def raw18Word24Context0 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport0,raw18ChunkRefFace0,raw18ChunkPlan1,packedAssignment 0xfffffffffffffda556⟩
def raw18Word24Context1 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport1,raw18ChunkRefFace1,raw18ChunkPlan2,packedAssignment 0xfffffffffffffda556⟩
def raw18Word24Context2 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport2,raw18ChunkRefFace2,raw18ChunkPlan3,packedAssignment 0xfffffffffffffda556⟩
def raw18Word24Context3 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport3,raw18ChunkRefFace3,raw18ChunkPlan4,packedAssignment 0xfffffffffffffda556⟩
def raw18Word24Context4 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0xfffffffffffffda556⟩
def raw18Word24Context191 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0xffffffffffff6da556⟩
def raw18Word24Context378 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport3,raw18ChunkRefFace3,raw18ChunkPlan4,packedAssignment 0x5ffffffffffffda556⟩
def raw18Word24Context379 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0x5ffffffffffffda556⟩
def raw18Word24Context566 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0x5fffffffffff6da556⟩
def raw18RunJobs0 : Fin 1 → List ℕ := ![[0x21d,0x22c]]
def raw18RunJobs1 : Fin 1 → List ℕ := ![[0x1db,0x1de]]
def raw18RunJobs2 : Fin 5 → List ℕ := ![[0x10222245263a64cda42450c18288c921514c00],[0xe20142820428539258d,0x1c01a0d8e,0xf2218303062c5ba2590,0x2009b0d91],[0x104b20dcf,0x3105d0,0x2009b0dd2,0x1c01a0ddb,0x104b20dde,0x3405df,0x441f0e11,0x441f0e12,0x242310e1d],[0x2424a0e20,0x39e0e2c,0x39e0e2d,0x30c2c18b22187be265f],[0x20a2810a201473d266e]]
def raw18RunJobs3 : Fin 5 → List ℕ := ![[0xfe1a143323a54ad642450bd7a88c921524c00],[0xe20142820428539258d,0x1c01a0d8e,0xf2218303062c5ba2590,0x2009b0d91],[0x104ae0dcf,0x2e05d0,0x2009b0dd2,0x1c01a0ddb,0x104b20dde,0x3405df,0x441d0e11,0x441d0e12,0x242310e1d],[0x242340e20,0x39c0e2c,0x39c0e2d,0x30c2c18b22187bc265f],[0x20a2810a201473b266e]]
def raw18RunJobs4 : Fin 5 → List ℕ := ![[0x10222245254a64cd9b234ea58278a8e0d04c00],[0xe20142820428537258d,0x1c0180d8e,0xf2218303062c5b82590,0x200990d91],[0x104cf0dcf,0x2005d0,0x200990dd2,0x1c0180ddb,0x104cb0dde,0x3305df,0x441f0e11,0x441f0e12,0x242200e1d],[0x2424a0e20,0x39e0e2c,0x39e0e2d,0x30c2c18b22187be265f],[0x20a2810a201473d266e]]
def raw18RunJobs5 : Fin 5 → List ℕ := ![[0xfe1a143314a54ad5aa34ea57a78a8e0d34c00],[0xe20142820428537258d,0x1c0180d8e,0xf2218303062c5b82590,0x200990d91],[0x104ae0dcf,0x2005d0,0x200990dd2,0x1c0180ddb,0x104cb0dde,0x3305df,0x441d0e11,0x441d0e12,0x242200e1d],[0x242330e20,0x39c0e2c,0x39c0e2d,0x30c2c18b22187bc265f],[0x20a2810a201473b266e]]
def raw18ChunkNode566 : AssignmentTree 44 := raw18Word24Context566.node (raw18Word24Context566.runTrees raw18RunJobs5)
def raw18ChunkNode379 : AssignmentTree 44 := raw18Word24Context379.node (raw18Word24Context379.runTrees raw18RunJobs4)
def raw18ChunkNode378 : AssignmentTree 44 := raw18Word24Context378.node ([raw18ChunkNode379]++[raw18ChunkNode566])
def raw18ChunkNode191 : AssignmentTree 44 := raw18Word24Context191.node (raw18Word24Context191.runTrees raw18RunJobs3)
def raw18ChunkNode4 : AssignmentTree 44 := raw18Word24Context4.node (raw18Word24Context4.runTrees raw18RunJobs2)
def raw18ChunkNode3 : AssignmentTree 44 := raw18Word24Context3.node ([raw18ChunkNode4]++[raw18ChunkNode191])
def raw18ChunkNode2 : AssignmentTree 44 := raw18Word24Context2.node ([raw18ChunkNode3]++[raw18ChunkNode378])
def raw18ChunkNode1 : AssignmentTree 44 := raw18Word24Context1.node ([raw18ChunkNode2]++(raw18Word24Context1.runTrees raw18RunJobs1))
def raw18ChunkNode0 : AssignmentTree 44 := raw18Word24Context0.node ([raw18ChunkNode1]++(raw18Word24Context0.runTrees raw18RunJobs0))
theorem raw18_chunk_root_eq : raw18ChunkNode0.assignment=raw18ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel

theorem raw18_chunk_children_0 : raw18Word24Context0.c raw18ChunkNode0.children=true := by decide +kernel
theorem raw18_chunk_children_1 : raw18Word24Context1.c raw18ChunkNode1.children=true := by decide +kernel
theorem raw18_chunk_children_2 : raw18Word24Context2.c raw18ChunkNode2.children=true := by decide +kernel
theorem raw18_chunk_children_3 : raw18Word24Context3.c raw18ChunkNode3.children=true := by decide +kernel
theorem raw18_chunk_children_4 : raw18Word24Context4.c raw18ChunkNode4.children=true := by decide +kernel
theorem raw18_chunk_children_191 : raw18Word24Context191.c raw18ChunkNode191.children=true := by decide +kernel
theorem raw18_chunk_children_378 : raw18Word24Context378.c raw18ChunkNode378.children=true := by decide +kernel
theorem raw18_chunk_children_379 : raw18Word24Context379.c raw18ChunkNode379.children=true := by decide +kernel
theorem raw18_chunk_children_566 : raw18Word24Context566.c raw18ChunkNode566.children=true := by decide +kernel
theorem raw18_run_checked_0 : ∀i : Fin 1,raw18Word24Context0.check (raw18RunJobs0 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw18_run_checked_1 : ∀i : Fin 1,raw18Word24Context1.check (raw18RunJobs1 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw18_run_checked_2 : ∀i : Fin 5,raw18Word24Context4.check (raw18RunJobs2 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw18_run_checked_3 : ∀i : Fin 5,raw18Word24Context191.check (raw18RunJobs3 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw18_run_checked_4 : ∀i : Fin 5,raw18Word24Context379.check (raw18RunJobs4 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw18_run_checked_5 : ∀i : Fin 5,raw18Word24Context566.check (raw18RunJobs5 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw18_chunk_evidence_566 : raw18Word24Context566.E raw18ChunkNode566 :=
  PatternContext.step (ctx:=raw18Word24Context566) raw18_chunk_children_566 (raw18Word24Context566.runEvidence raw18_run_checked_5)
theorem raw18_chunk_evidence_379 : raw18Word24Context379.E raw18ChunkNode379 :=
  PatternContext.step (ctx:=raw18Word24Context379) raw18_chunk_children_379 (raw18Word24Context379.runEvidence raw18_run_checked_4)
theorem raw18_chunk_evidence_378 : raw18Word24Context378.E raw18ChunkNode378 :=
  PatternContext.step (ctx:=raw18Word24Context378) raw18_chunk_children_378 (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_379) (refinementEvidence_singleton raw18_chunk_evidence_566))
theorem raw18_chunk_evidence_191 : raw18Word24Context191.E raw18ChunkNode191 :=
  PatternContext.step (ctx:=raw18Word24Context191) raw18_chunk_children_191 (raw18Word24Context191.runEvidence raw18_run_checked_3)
theorem raw18_chunk_evidence_4 : raw18Word24Context4.E raw18ChunkNode4 :=
  PatternContext.step (ctx:=raw18Word24Context4) raw18_chunk_children_4 (raw18Word24Context4.runEvidence raw18_run_checked_2)
theorem raw18_chunk_evidence_3 : raw18Word24Context3.E raw18ChunkNode3 :=
  PatternContext.step (ctx:=raw18Word24Context3) raw18_chunk_children_3 (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_4) (refinementEvidence_singleton raw18_chunk_evidence_191))
theorem raw18_chunk_evidence_2 : raw18Word24Context2.E raw18ChunkNode2 :=
  PatternContext.step (ctx:=raw18Word24Context2) raw18_chunk_children_2 (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_3) (refinementEvidence_singleton raw18_chunk_evidence_378))
theorem raw18_chunk_evidence_1 : raw18Word24Context1.E raw18ChunkNode1 :=
  PatternContext.step (ctx:=raw18Word24Context1) raw18_chunk_children_1 (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_2) (raw18Word24Context1.runEvidence raw18_run_checked_1))
theorem raw18_chunk_evidence_0 : raw18Word24Context0.E raw18ChunkNode0 :=
  PatternContext.step (ctx:=raw18Word24Context0) raw18_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_1) (raw18Word24Context0.runEvidence raw18_run_checked_0))
theorem raw18_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch18.target.vertexCount rawPatch18.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw18ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune raw18ChunkSupport0 raw18ChunkPlan0 raw18ChunkNode0 := raw18_chunk_evidence_0
  rw [←raw18_edge_values] at hcert
  exact rawPatch_transition_of_parityArcEvidence avoid cover rawPatch18 rawPatch18_positive
    raw18FastOracle raw18CompactLengthOracle
    raw18_fast_oracle_valid raw18_compact_length_summary
    raw18ChunkTargets raw18ChunkSupport0 raw18ChunkPlan0 raw18ChunkNode0
    raw18_chunk_root_support raw18_chunk_root_eq raw18_chunk_plan_valid raw18_chunk_plan_faces hcert f

#print axioms raw18_chunked_transition
end FullTurnCertificate
