import RankInputs20
import ArcPruneLiteral
import PackedCachedHybrid

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
abbrev raw20EdgeValues : List (ℕ×ℕ) := rawPatch20.target.edges
theorem raw20_edge_values : rawPatch20.target.edges=raw20EdgeValues := rfl

def raw20ChunkTargets : List NextTarget := []
def raw20ChunkPrune : PartialState (Fin 48) → Bool :=
  literalArcPrune raw20CompactLengthOracle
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

def raw20PooledWords : List (List ℕ) := [[0x3f0e89e69648d91c824a2c004240c,0xfca2c004230d8628ef209358,0x3f0e89e69648e2bc824a2c004240c,0x3f30d8628e496ebc824a2c004240c,0x3f30d8628e4973bc824a2c004240c,0x3f0e89e69648eebc824a2c004240c,0x3f0e89e69648f3bc824a2c004240c,0x3f30d8628e4e991c824a2c004240c,0xfca2c004230d862cef209358,0xfd350004230d8628e46da358,0xfd350004230d8628dc6da358,0x3f0c4146e9b71d79f80a2c004240c,0x3f30d38f411e861c824a2c004240c,0x3f30d38f411e991c824a2c004240c,0xfc928b00108c3618a3933bc83d8,0xfd759504230d8628fa658358],[0xfca2c004230d862baf209358,0x3f30d8628e4d2ebc824a2c004240c,0x3f30d8628e4d33bc824a2c004240c,0x3f30d8628db71d79f80a2c004240c,0xfc928b00108c3618a392ebc83d8,0xfda4d400108c3618a392571b3d8,0x3f0e89e69648dd79f80a2c004240c,0x3f0e89e6979e991c824a2c004240c,0x3f0c4146eb971d79f80a2c004240c,0x3f0e89e695b71d79f80a2c004240c,0xfca2c004230d874baf209358,0xfca2c004230d874cef209358,0xfd867a40f38d302055597358,0xfc928b00108c3618a3d2ebc83d8,0xfc928b00108c3618a3d33bc83d8,0x3f30d8628f9e861c824a2c004240c],[0x3f30d8628f9e991c824a2c004240c,0x3f30d86eb6caeaa5f80a2c004240c,0x3f30d38f439e861c824a2c004240c,0x3f30d38f439e991c824a2c004240c,0x3f0c41461d9e8f41149350004240c,0x3f0c41461d9eb971b69350004240c,0x3f30d862d9b71d79f80a2c004240c,0x3f30d8628e4bc81d961759504240c,0xfd759504230d862e7a658358,0xfd350004230d8628f66da358,0x3fde134e11c,0x3f4b769311c,0x3f4936b711c,0x3f30d8628e471d79f80a2c004240c,0x3f0e89e69648e271b69350004240c,0xfd350004230d862d9c6da358],[0xfd350004230d8628e4d9a358,0xfd350004230d8628e4dda358,0xfda4d400108c3618a393671b3d8,0x3fd6134e11c,0x3fda134e11c,0x3f30d86271be861c824a2c004240c,0x3f30d38fe39e861c824a2c004240c,0x3f30d862e39e861c824a2c004240c,0x3f30d86271be991c824a2c004240c,0x3f30d38fe39e991c824a2c004240c,0x3f30d862e39e991c824a2c004240c,0x3f30d38f411d2ebc824a2c004240c,0x3f30d38f411d33bc824a2c004240c,0x3f30d8628e495d79f80a2c004240c,0x3f0c4146eb9e1d79f80a2c004240c,0x3f0c41461c8bcf41149350004240c],[0xfd759504230d878e7a658358,0xfd350004230d86275c6da358,0xfd350004230d8628f56da358,0xfd350004230d8628e4d5a358,0xfd85d654108c3618a3939e993d8,0x3f30d85d71be861c824a2c004240c,0x3f30d87771be861c824a2c004240c,0x3f30d85d739e861c824a2c004240c,0x3f30d3b7e39e861c824a2c004240c,0x3f30d877e39e861c824a2c004240c,0x3f30d85d71be991c824a2c004240c,0x3f30d87771be991c824a2c004240c,0x3f30d85d739e991c824a2c004240c,0x3f30d3b7e39e991c824a2c004240c,0x3f30d877e39e991c824a2c004240c,0x3f30d8628f5d2ebc824a2c004240c],[0x3f30d8628f5d33bc824a2c004240c,0x3f0c41461c8beed1b69350004240c,0x3f0c41461c8bf3d1b69350004240c,0x3f30d862d2ebc81d961759504240c,0x3f0e89e6d2ebc81d961759504240c,0x3f30d862d33bc81d961759504240c,0x3f0e89e6d33bc81d961759504240c,0xfd350004230d862ddc6da358,0xff749140f38d8628e4976358,0x3f5565d867a6dc75e7e028b00140c,0x3f0e89e6e114191c824a2c004240c,0x3f0e89e671be991c824a2c004240c,0x3f0e89e6e39e991c824a2c004240c,0x3f0e89e6975d2ebc824a2c004240c,0x3f0e89e6975d33bc824a2c004240c,0x3f30d8628f571d79f80a2c004240c],[0x3f0e89e697571d79f80a2c004240c,0x3f30d8628f771d79f80a2c004240c,0x3f0c41461c8bee41149350004240c,0x3f0c41461c8bf341149350004240c,0x3f0c41461d9eb9e1b69350004240c,0xffae5140f38d3020c4146358,0xfc922fb8f38d3020402ca358,0xfc922fccf38d3020402ca358,0xfd867ae4f38d302055597358,0xfd350004230d87675c6da358,0xfd350004230d862d5c6da358,0xfd350004230d8628f6dda358,0xfc61440c230d8628f8e7a358,0xfdb69350004230d8628e4966d9c458,0x3f4524dadf619c,0x3fda284d3b719c],[0x3f30d38f435d2ebc824a2c004240c,0x3f30d38f435d33bc824a2c004240c,0x3f30d3aeb6caeaa5f80a2c004240c,0x3f0c41461d9eb9e1149350004240c,0x3f30d8628e496671b69350004240c,0xfc8beed103ce34c08100b2893d8,0xfc8bf3d103ce34c08100b2893d8,0xfc824a2c004230d8628e4974baf458,0xfc824a2c004230d8628e4974cef458,0x3f0e89f7e114191c824a2c004240c,0x3f0e89dd71be991c824a2c004240c,0x3f0e89f771be991c824a2c004240c,0x3f0e89dd739e991c824a2c004240c,0x3f0e89f7e39e991c824a2c004240c,0x3f0e89e6d9b71d79f80a2c004240c,0x3f0c41461c8be497549350004240c],[0x3f0c41461c8beed3549350004240c,0x3f0c41461c8bf3d3549350004240c,0x3f30d38fd2ebc81d961759504240c,0x3f30d38fd33bc81d961759504240c,0x3f0e89e69648e2e9961759504240c,0x3f30d38f4114936b9e861440c240c,0x3f81f79d71b6934914191c824a40c,0x3fd2138c34d,0xfd44da6e48d9617595040358,0xffae7840f38d3020c4146358,0xfc922fbb438d3020402ca358,0xfc922fcf438d3020402ca358,0xfd867ae7838d302055597358,0xfd350004230d876ddc6da358,0xfd350004230d862d766da358,0xfd350004230d8628f5d9a358],[0xff9e861440c204051369b358,0xffa6585d65410144da6f9358,0xfc61440c230d86275c6fa358,0xfc61440c230d8628dc6fa358,0xfc61440c230d86271be7a358,0xfc61440c230d86275ce7a358,0xfc61440c230d862df8e7a358,0xfd85d654108c3618a3e39e993d8,0xfd85d654108c3618b7e39e993d8,0xfda4d400108c3618a391d71b3d8,0xfda4d400108c3618a3d9d71b3d8,0xfda4d400108c3618a3d7671b3d8,0xfda4d400108c3618a3925d5b3d8,0xfda4d400108c3618a3925d9b3d8,0x3f3b784d11c,0x3fdb584d38f19c],[0x3fe3784d38f19c,0x3feb9e280c414621c,0x3f3618af2076503ce29c,0x3f34e3ef2076638a129c,0x3f6dc767a031051ba29c,0x3fe5c767a031051ba29c,0x3f6dcde7a031051ba29c,0x3fe78de7a031051ba29c,0x3f51349140f38d873bc824a2c040c,0x3f30d862db771d79f80a2c004240c,0x3f0c4146eb9e3741149350004240c,0x3f30d873bc81d9e9b69350004240c,0x3f0c41461c8be48f569350004240c,0x3f0c41461c8be497569350004240c,0x3f0c41461c8beed3569350004240c,0x3f0c41461c8bf3d3569350004240c],[0xff6dd140f38d8628e4966358,0xff7e1140f38d8628e4966358,0xfc81d940f38d8628e4cef358,0xff649140f38d8628e4975358,0xfc61440c230d87675c6fa358,0xfc61440c230d862ddc6fa358,0xfc61440c230d87671be7a358,0xfc61440c230d87675ce7a358,0xfc61440c230d876df8e7a358,0xfda4d400108c3618a393771b3d8,0xfda4d400108c3618a3db771b3d8,0x3fdf684d38f19c,0x3fda284d3b519c,0x3f38d862e3719c,0x3fdf68a134e3f821c,0x3f5565d867ae7875e7e028b00140c],[0x3f5565d86471bae786da4d400140c,0x3f30d3aaaecb6ebc824a2c004240c,0x3f30d3b7db5d2ebc824a2c004240c,0x3f30d3b7db5d33bc824a2c004240c,0x3f0e89e697771d79f80a2c004240c,0x3f30d8628f5d9d79f80a2c004240c,0x3f0e89e6975d9d79f80a2c004240c,0x3f335d2eb6caeaa5f80a2c004240c,0x3f30d8628e4966d9149350004240c,0x3f30d8628e4975d9149350004240c,0x3f30d8628e4977e1149350004240c,0x3f0c4146eb9e3771b69350004240c,0x3f0e89e69648f5d9b69350004240c,0x3f30d8628e4975d9b69350004240c,0x3f0c41461d9ea28e469350004240c,0x3f30d3b5d2ebc81d961759504240c],[0x3f30d3b5d33bc81d961759504240c,0x3f30d38f4114b9e9961759504240c,0x3f81f79d71b6934b9e861c824a40c,0x3fe2138c34d,0xfd44dae248d9617595040358,0xfc31051bae5140f38d302358,0xffae78dcf38d3020c4146358,0xfd65d867ae51493500055358,0xfd350004230d875d9c6da358,0xfd350004230d862d76dda358,0xfdf80a2481d98e495c75e358,0xfdf80a2481d98e2e1c75e358,0xfdf80a2481d98e4e1c75e358,0xff749140f38d8628e4d76358,0xff9e861440c20405136b8358,0xffa6585d65410144dae39358],[0xfc61440c230d876ddc6fa358,0xfc928b00108c3618b5d2ebc83d8,0xfc928b00108c3618b5d33bc83d8,0xfc8beed353ce34c08100b2893d8,0xfc8bf3d353ce34c08100b2893d8,0xfd9eb94503ce34c0815565d83d8,0xfd9eb9e103ce34c0815565d83d8,0xffa18510308c3618a391d71b3d8,0xffa18510308c3618a3d9d71b3d8,0xff8e7a1851030810144da6dc3d8,0xfda4d400108c3618a3925d763d8,0xfda4d400108c3618a3925db73d8,0xffa18510308c3618a391a6f93d8,0xffa18510308c3618a3d9a6f93d8,0xffa18510308c3618a391c6f93d8,0xffa18510308c3618a3d9c6f93d8],[0xffa18510308c3618a391d7393d8,0xffa18510308c3618a3d9d7393d8,0xffa18510308c3618a36dae393d8,0xffa18510308c3618a36dce393d8,0xffa18510308c3618a3937e393d8,0xffa18510308c3618a3db7e393d8,0xff9e124503ce34c0831051ba3d8,0xfdb69350004230d8628e4975d9c458,0xfd961759504230d8628e469be7a458,0xfd961759504230d8628e471be7a458,0xfd961759504230d8628e4978e7a458,0xfd961759504230d8628e4df8e7a458,0x3f3f6de134e19c,0x3fdb784d38f19c,0x3f478dda4d219c,0x3fd6284d3b619c],[0x3fde284d3b619c,0x3f4524dadf819c,0x3fdf6d6134e3d021c,0x3f4114936b7db521c,0x3fd638a134edf621c,0x3f3ce3618b8df621c,0x3f1bae78dcc08310529c,0x3fe78dcc0831051ba29c,0x3f513491e37db5d2ebc824a2c040c,0x3f513491e37db5d33bc824a2c040c,0x3f5565d86503f8aa97e028b00140c,0x3f5565d867ae78aa97e028b00140c,0x3f5565d867ae4e3d04524d400140c,0x3f30d86aaecb6ebc824a2c004240c,0x3f30d85d71bd2ebc824a2c004240c,0x3f30d86271bd2ebc824a2c004240c],[0x3f30d87771bd2ebc824a2c004240c,0x3f30d85d735d2ebc824a2c004240c,0x3f30d38fdb5d2ebc824a2c004240c,0x3f30d862db5d2ebc824a2c004240c,0x3f30d877db5d2ebc824a2c004240c,0x3f30d85d71bd33bc824a2c004240c,0x3f30d86271bd33bc824a2c004240c,0x3f30d87771bd33bc824a2c004240c,0x3f30d85d735d33bc824a2c004240c,0x3f30d38fdb5d33bc824a2c004240c,0x3f30d862db5d33bc824a2c004240c,0x3f30d877db5d33bc824a2c004240c,0x3f0e89e6db771d79f80a2c004240c,0x3f30d3b5db771d79f80a2c004240c,0x3f0e89e69648eaa5f80a2c004240c,0x3f30d38f411e2aa5f80a2c004240c],[0x3f0c4146eb9e2aa5f80a2c004240c,0x3f0e89e6db7e0f41149350004240c,0x3f30d8628f5db7e1149350004240c,0x3f0e89e6975db7e1149350004240c,0x3f30d8628e4966db749350004240c,0x3f0e89e69648f5db749350004240c,0x3f30d8628e4975db749350004240c,0x3f30d8628f5db771b69350004240c,0x3f0e89e6975db771b69350004240c,0x3f0e89e69648e2db769350004240c,0x3f30d8628e4966db769350004240c,0x3f0e89e69648f5db769350004240c,0x3f30d8628e4975db769350004240c,0x3f30d875d2ebc81d961759504240c,0x3f30d875d33bc81d961759504240c,0x3f30d38f437e39e9961759504240c],[0x3f30d8628f7e39e9961759504240c,0x3f30d38fdb7e39e9961759504240c,0x3f30d862db7e39e9961759504240c,0x3f67ae618a39259a7a0310518740c,0x3fdb5d33beeb6caeaa5f79d71b40c,0x3f30d8628e49669e80c41461d9eb969b735d2ebc824a2c004280c,0x3f30d8628e49669e80c41461d9eb969bdb5d2ebc824a2c004280c,0x3f30d8628e49669e80c41461d9eb9e37db5d2ebc824a2c004280c,0x3f30d8628e49669e80c41461d9eb969b735d33bc824a2c004280c,0x3f30d8628e49669e80c41461d9eb9e37db5d33bc824a2c004280c,0x3f0e89e69648e284d337e39e991c8beeb6caeaa5f80a2c004280c,0x3f30d3b3beeb6caeaa5f80a2481c6eb9e37d8f41149350004280c,0x3f0c4146eb9e37db5d33beeb6caeaa5f80a2481d961759504280c,0x3f30d8628e49669e80c4146eb9e37db5d2ebc81d961759504280c,0xfe07e9a8f38d3020402ca358,0xfd504051349143a6585d6358],[0xfca2c004230d862aa97e0358,0xff4d5b6935002ca248bee358,0xff4d5b6935002ca248bf3358,0xff6dd140f38d8628e4975358,0xff7e1140f38d8628e4976358,0xffa18510308c3618a393771b3d8,0xffa18510308c3618a3db771b3d8,0xfefbb4d5140f38d3020402ca248458,0xfefcf4d5140f38d3020402ca248458,0xfc824a2c004230d8628e4d74baf458,0xfc824a2c004230d8628e4d74cef458,0x3fdd24da11c,0x3f3b7e2284d19c,0x3fe114936b719c,0x3fde38a134ed7621c,0x3fdb58a134e3f721c],[0x3fdb58e284d38fe3729c]]
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw20_pool_checked : checkCachedPool raw20PooledWords=true := by decide +kernel
def raw20Word24Stage : HybridStage 48 := ⟨raw20EdgeValues,raw20ChunkTargets,raw20PooledWords,raw20_pool_checked,raw20ChunkPrune,9⟩
def raw20Word24Context0 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport0,raw20ChunkRefFace0,raw20ChunkPlan1,packedAssignment 0xfffffffffffffef207⟩
def raw20Word24Context1 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport1,raw20ChunkRefFace1,raw20ChunkPlan2,packedAssignment 0xfffffffffffffef207⟩
def raw20Word24Context2 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport2,raw20ChunkRefFace2,raw20ChunkPlan3,packedAssignment 0xfffffffffffffef207⟩
def raw20Word24Context23 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport3,raw20ChunkRefFace3,raw20ChunkPlan4,packedAssignment 0x67fffffffffffef207⟩
def raw20Word24Context24 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67fffffffffffef207⟩
def raw20Word24Context25 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67fffffffffffef207⟩
def raw20Word24Context342 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67fffffdc6fffef207⟩
def raw20Word24Context343 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67fffffdc6fffef207⟩
def raw20Word24Context832 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffdc77fffffef207⟩
def raw20Word24Context833 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffdc77fffffef207⟩
def raw20Word24Context949 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67f6dc77fffffef207⟩
def raw20Word24Context950 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67f6dc77fffffef207⟩
def raw20Word24Context1060 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffdb73fffffef207⟩
def raw20Word24Context1061 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffdb73fffffef207⟩
def raw20Word24Context1162 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffda6ffffffef207⟩
def raw20Word24Context1163 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffda6ffffffef207⟩
def raw20Word24Context1244 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffdc6ffffffef207⟩
def raw20Word24Context1245 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffdc6ffffffef207⟩
def raw20Word24Context1375 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67f6dcfffffffef207⟩
def raw20Word24Context1376 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67f6dcfffffffef207⟩
def raw20Word24Context1537 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67f6dafffffffef207⟩
def raw20Word24Context1538 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67f6dafffffffef207⟩
def raw20Word24Context2966 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport1,raw20ChunkRefFace1,raw20ChunkPlan2,packedAssignment 0x1bfffffffffffef207⟩
def raw20Word24Context2967 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport2,raw20ChunkRefFace2,raw20ChunkPlan3,packedAssignment 0x1bfffffffffffef207⟩
def raw20Word24Context2968 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport3,raw20ChunkRefFace3,raw20ChunkPlan4,packedAssignment 0x1bfffffffffffef207⟩
def raw20Word24Context2969 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bfffffffffffef207⟩
def raw20Word24Context2970 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bfffffffffffef207⟩
def raw20Word24Context3431 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bffdc77fffffef207⟩
def raw20Word24Context3432 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bffdc77fffffef207⟩
def raw20Word24Context3536 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bf6dc77fffffef207⟩
def raw20Word24Context3537 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bf6dc77fffffef207⟩
def raw20Word24Context3641 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bffdb73fffffef207⟩
def raw20Word24Context3642 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bffdb73fffffef207⟩
def raw20Word24Context3935 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bf6dcfffffffef207⟩
def raw20Word24Context3936 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bf6dcfffffffef207⟩
def raw20Word24Context4073 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bf6dafffffffef207⟩
def raw20Word24Context4074 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bf6dafffffffef207⟩
def raw20Word24Jobs0 : List ℕ := [0x207]
def raw20Word24Jobs1 : List ℕ := [0x40d46a30381c2e3f1cb0,0x1b946a30381c2e3f1cfe,0x671d1f8fe9cbc5e0cc663f28bf]
def raw20Word24Jobs2 : List ℕ := [0x704b25130744e1901,0xe531093f,0xe52f0940,0x1c0e0964b25128984c1d0e89c4e3142,0xe53a0943]
def raw20Word24Jobs3 : List ℕ := [0xcc670945,0xcc670946,0x8040068341a0d0cc672148,0x140a080401149]
def raw20Word24Jobs4 : List ℕ := [0xdc6e0000000000381c0e070b85cc463394b,0x562c0000000000381cc463294c]
def raw20Word24Jobs5 : List ℕ := [0x82c15f8fc7ebf4c463214e,0xa62f53c9e150a89a4d214f,0x1349a4d0d81,0xe472390d82]
def raw20Word24Jobs6 : List ℕ := [0x10aa10e871184,0x1148b0987,0x1148b0988,0x140a08040118a,0x10483098d,0xe673098e,0x5eaf53c9e150a89a4d2190]
def raw20Word24Jobs7 : List ℕ := [0x4120d04831191,0xea760993,0xea760994,0xea760996,0x1188c0997,0x582c0000000000381c763c2999]
def raw20Word24Jobs8 : List ℕ := [0x763c00000763c199a,0x763c099c,0x7239099d,0x63ccda6d311c3,0x18f0c09c4,0x8020341b11c9,0x8020341b11ca]
def raw20Word24Jobs9 : List ℕ := [0xcc72390dcf,0xcc46230dd0,0x67b419ed011d2,0x1c6e409d5,0x1c6e409d6,0x1188c09d8,0xe07109db,0xe07109dc,0x723909de,0xe07109df]
def raw20Word24Jobs10 : List ℕ := [0x28f4809e1,0x1cce609e4,0xd06809e5,0x3fa010200001fd008121e7,0x1cce6730dea,0x8c46230deb,0x299565b2e1211]
def raw20Word24Jobs11 : List ℕ := [0x1209048241212,0x68341a3fcd0681a17,0x68341a3fc381c1a18,0x27c46230e1d,0x27c1a0d0e1e,0x225190a20]
def raw20Word24Jobs12 : List ℕ := [0x1cad70a23,0xd0680a26,0x60464325a2d11a29,0x46231188c46231a2c,0x6041209048241a2d]
def raw20Word24Jobs13 : List ℕ := [0x501c0100acdcad71e32,0x70380100acc381c1e33]
def raw20Word24Jobs14 : List ℕ := [0x2048642651290140c0302008044356ab15caf4638]
def raw20Word24Jobs15 : List ℕ := [0xd048341a0d068341a0d068341a43068341a0d4639]
def raw20Word24Jobs16 : List ℕ := [0xa8542a151bcde6f8230584c32e5f,0xa8542a151bcde6f8230584c32e60]
def raw20Word24Jobs17 : List ℕ := [0x2ed76bba7cf8381c1e65,0x6836040d068341a0d226b,0xc08241209048241e6e]
def raw20Word24Jobs18 : List ℕ := [0x381c0e070381c582c002015850c393f3a74]
def raw20Word24Jobs19 : List ℕ := [0x2b158ac562c160341a0d068341a0d06960b00d068341a0d06961ba0d068341a0d767a]
def raw20Word24Jobs20 : List ℕ := [0x2962b158b0581109150ac05030140c585900c0803022894524934950c866a7b]
def raw20Word24Jobs21 : List ℕ := [0x28140a0502f97c03024844ebea84290c863ead]
def raw20Word24Jobs22 : List ℕ := [0x14d7f3fa03012d168b45a2d168221258ac4f279653280a060281962b2a22c8f279018100604512884f239147e1109a6bc]
def raw20Word24Jobs23 : List ℕ := [0x0]
def raw20Word24Jobs24 : List ℕ := [0x207]
def raw20Word24Jobs25 : List ℕ := [0xe07289481e0f000000e070b85d9cce1008004090c84ca2526999]
def raw20Word24Jobs26 : List ℕ := [0x874541e0f0381c2c160783c00000381c04090c84ca252699d]
def raw20Word24Jobs27 : List ℕ := [0xe070984c1e0f000000e07108b81408028180a060a838140a018100604010080401009a8e8601717cc864a9db]
def raw20Word24Jobs28 : List ℕ := [0x108b81408028180a060a838140a018100604010080401009a8e8601717e6b3879dc]
def raw20Word24Jobs29 : List ℕ := [0x223180783c0e070b0581e0f000000e07108b81408028180a060a838140a018100604010080401009a8e8601717d7ebfc1de]
def raw20Word24Jobs30 : List ℕ := [0x351a80f078401009048501c140702412092100402014e109bedf5de1]
def raw20Word24Jobs31 : List ℕ := [0x36db6dc6e03c1e0a05028140f07b69b4150a8401009048501c140702412092100402014e10a83428de4]
def raw20Word24Jobs32 : List ℕ := [0x70384c260f078000007038140c0302008044332190c86465ea]
def raw20Word24Jobs33 : List ℕ := [0x140c03020080443128944a253deb]
def raw20Word24Jobs34 : List ℕ := [0x221101d0f3e1f010040401030180501c14070c060304780402017523d22916e32]
def raw20Word24Jobs35 : List ℕ := [0x42e6f390c00,0x2704b0,0x2704fe,0x2704bf,0x270501,0x104b6,0x10504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xfa7d0943,0x280e0945]
def raw20Word24Jobs36 : List ℕ := [0x130980946,0x280e0948,0x280e0949,0xa06094b,0x9c4e094c,0xa06094e,0xa06094f,0x20080951,0x20080954,0x20080955,0x4332095a,0x4330095b]
def raw20Word24Jobs37 : List ℕ := [0xa8560981,0xa8560982,0xfa7d0984,0x1f6fb0987,0x12e970988,0xee78098a,0x2212098d,0x743a098e,0x22120990,0xb85c0991,0x130980993,0x80400994]
def raw20Word24Jobs38 : List ℕ := [0x3a1e0996,0x3a1e0997,0x9c4e0999,0xa655099c,0xa655099d,0x341b09a2,0x341b09a3,0xb85c09c3,0x2e1709c4,0x1f4fa09c9,0x884409ca,0xba5e09cf]
def raw20Word24Jobs39 : List ℕ := [0x402009d0,0xb85c09d2,0x12e9709d5,0x502809d6,0x2934a09d8,0x743a09db,0x9e5009dc,0x9e5009de,0x2e1709df,0x804009e1,0x1c2e209e4,0x1c2e209e5]
def raw20Word24Jobs40 : List ℕ := [0x743a09ea,0x402009eb,0x2e170a11,0xe070a12,0x88440a17,0x1e0f0a18,0x40200a1d,0x108840a1e,0x2e170a20,0x50280a23,0x88440a26,0x2271a0a29]
def raw20Word24Jobs41 : List ℕ := [0x40200a2c,0xe070a2d,0x50280a32,0x1e0f0a33,0x1c0e070e5f,0xe60,0x3c1e0f0e65,0x47908840e6b,0x1c0e070e6e]
def raw20Word24Jobs42 : List ℕ := [0x5001e0f0e74,0x436291b0e7a,0xe7b,0xead,0xebc]
def raw20Word24Jobs43 : List ℕ := [0xa2520800,0x130415,0x19043c,0x90442,0x20448,0x2e1709c4,0xe070a12,0x884409ca,0x1e0f0a18,0x402009d0,0x5a2d0a1e,0x2e1709df,0x502809d6,0x140a09e5]
def raw20Word24Jobs44 : List ℕ := [0x21f1609dc,0x402009eb,0xe070a2d,0xe070a5f,0xa60,0x1e0f0a65,0xc2610a6b,0xe070a6e,0xae570a74,0x221170a7a,0xa7b,0xaad]
def raw20Word24Jobs45 : List ℕ := [0xabc]
def raw20Word24Jobs46 : List ℕ := [0x4a250800,0xc504b0,0x2504fe,0xc604bf,0x250501,0x104b6,0x690504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xf87c0943,0x1349a0945]
def raw20Word24Jobs47 : List ℕ := [0x82410946,0x280e0948,0x280e0949,0xa06094b,0x984c094c,0xa06094e,0xa06094f,0xd2690951,0x20080954,0x20080955,0x4225095a,0x2c16095b]
def raw20Word24Jobs48 : List ℕ := [0x7a3d0981,0xf87c0984,0x132990987,0xee78098a,0x2212098d,0x22120990,0x82410993,0x3a1e0996,0x984c0999,0x2c16099c,0x341b09a2,0xa13]
def raw20Word24Jobs49 : List ℕ := [0xa3a]
def raw20Word24Jobs50 : List ℕ := [0xb2590800,0xc504b0,0x2704fe,0xc604bf,0x270501,0x104b6,0x690504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xf47a0943,0x1349a0945]
def raw20Word24Jobs51 : List ℕ := [0x82410946,0x280e0948,0x280e0949,0xa06094b,0x944a094c,0xa06094e,0xa06094f,0xd2690951,0x20080954,0x20080955,0x42ab095a,0x2c16095b]
def raw20Word24Jobs52 : List ℕ := [0x7a3d0981,0xf47a0984,0x132990987,0xee78098a,0x2212098d,0x22120990,0x82410993,0x3a1e0996,0x944a0999,0x2c16099c,0x341b09a2]
def raw20Word24Jobs53 : List ℕ := [0x122910800,0x9b04b0,0x2f04fe,0xf704bf,0x6d0501,0x104b6,0x10504,0x104c5,0x10507,0xd804bc,0x9b04cb,0x32050d,0x6432093f,0x140a0940,0xda6d0942,0x280e0945,0x280e0946]
def raw20Word24Jobs54 : List ℕ := [0x280e0948,0x280e0949,0x5e2f094b,0x6432094e,0x2a15094f,0x20080951,0x20080954,0x20080955,0x5e2f095a,0x140a095b,0x2a150981,0x1f2f90987]
def raw20Word24Jobs55 : List ℕ := [0xee78098a,0x140a098d,0x2a150990,0x3a1e0993,0x3a1e0996,0x140a099c,0x341b09a2,0x110880a13]
def raw20Word24Jobs56 : List ℕ := [0x26d340800,0xcc04b0,0x2604fe,0xcd04bf,0x7e0501,0x8e04b6,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x52290945,0x13a0e0948,0xa06094b]
def raw20Word24Jobs57 : List ℕ := [0xa06094e,0xa06094f,0x52080954,0x12080955,0x4c26095a,0x2613095b,0x32190981,0x12090987,0x2212098d,0x22120990,0x12090996,0x2613099c]
def raw20Word24Jobs58 : List ℕ := [0xa13]
def raw20Word24Jobs59 : List ℕ := [0x4a250800,0x2504b0,0x2604fe,0x2504bf,0x7e0501,0x8e04b6,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x52290945,0x13a0e0948,0xa06094b]
def raw20Word24Jobs60 : List ℕ := [0xa06094e,0xa06094f,0x52080954,0x12080955,0x4c26095a,0x2613095b,0x32190981,0x12090987,0x2212098d,0x22120990,0x12090996,0x2613099c]
def raw20Word24Jobs61 : List ℕ := [0xa13,0xa3a]
def raw20Word24Jobs62 : List ℕ := [0xb2590800,0x12704b0,0xa904fe,0x12804bf,0x11c0501,0x104b6,0x8d0504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xf67b0943,0x174ba0945]
def raw20Word24Jobs63 : List ℕ := [0xae570946,0x280e0948,0x280e0949,0xa06094b,0x964b094c,0xa06094e,0xa06094f,0x11a8d0951,0x20080954,0x20080955,0x152a9095a,0xc261095b]
def raw20Word24Jobs64 : List ℕ := [0x188c40981,0x5a2d0982,0xf67b0984,0x172b90987,0x140a0988,0xee78098a,0x2212098d,0x7038098e,0x22120990,0xb65b0991,0xae570993,0x3a1e0996]
def raw20Word24Jobs65 : List ℕ := [0x3a1e0997,0x964b0999,0xc261099c,0x5a2d099d,0x341b09a2,0x341b09a3,0xb65b09c3,0x2a1509c9,0xba5e09cf,0xb65b09d2,0x140a09d5,0x2a1509d8]
def raw20Word24Jobs66 : List ℕ := [0x703809db,0x9e5009de,0x140a09e4,0x703809ea]
def raw20Word24Jobs67 : List ℕ := [0xb2590800,0x12b04b0,0x12904fe,0x12c04bf,0x12a0501,0xd904b6,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xd66b0945,0x1d60e0948,0xa06094b]
def raw20Word24Jobs68 : List ℕ := [0xa06094e,0xa06094f,0xd6080954,0x62080955,0x42ab095a,0x42ab095b,0xa8560981,0xa8560982,0x62310987,0x2212098d,0x22120990,0x62310996]
def raw20Word24Jobs69 : List ℕ := [0xa655099c,0xa655099d,0xba5e09cf,0x9e5009de]
def raw20Word24Jobs70 : List ℕ := [0x2063f08b0,0xdc3f08fe,0x1982c16185e0cc663f20bf,0x6a462291c6e491901,0xe53b093f,0xe4aa0940]
def raw20Word24Jobs71 : List ℕ := [0x1a8d48c46229148e471b8dc92493142,0x20d060943,0xcc670945,0xcc670946,0xcc670948,0x371b8c463114b]
def raw20Word24Jobs72 : List ℕ := [0x158b0c463114c,0xc463094e,0x9048094f,0x12090480d81,0xd86c360d82,0x83c1d0e871184,0x1148b0987,0x1148b0988,0x154aa098d]
def raw20Word24Jobs73 : List ℕ := [0x10483098e,0x90480990,0xea760993,0xea760994,0x1acd60996,0x160b0763c1199,0x1d8f0763c119a,0x763c099c,0x6c36099d]
def raw20Word24Jobs74 : List ℕ := [0xcc6c360dcf,0xcc44220dd0,0x1128909d5,0xca6509d6,0xe07109db,0xe07109dc,0x6c3609de,0x1ecf609e1,0x1128909e4]
def raw20Word24Jobs75 : List ℕ := [0x160b059fd008119e7,0x1fd00810dea,0x8844220deb,0x27c44220e1d,0x27c180c0e1e,0xcad50a23]
def raw20Word24Jobs76 : List ℕ := [0x60464325a4d21a29,0x44221108844221a2c,0x194ca0100acccad51e32]
def raw20Word24Jobs77 : List ℕ := [0x2048642651290140c0302008044356ab15caf4638]
def raw20Word24Jobs78 : List ℕ := [0xc04830180c06030180c06030184306030180c4639]
def raw20Word24Jobs79 : List ℕ := [0x6032040c06030180c226b]
def raw20Word24Jobs80 : List ℕ := [0x2b158ac562c16030180c06030180c06160b00c06030180c06161ba0c06030180c767a]
def raw20Word24Jobs81 : List ℕ := [0xf87c04090c84ca2522199,0x3e1f0f87c04090c84d96cb299c,0x4090c84c7c3e199d]
def raw20Word24Jobs82 : List ℕ := [0x108b81408028180a060a838140a018100604010080401009a8e8601717d80c071db]
def raw20Word24Jobs83 : List ℕ := [0x108b81408028180a060a838140a018100604010080401009a8e8601717d0a8571dc]
def raw20Word24Jobs84 : List ℕ := [0x1f0f81408028180a060a838140a018100604010080401009a87c601f17c7c3e71de]
def raw20Word24Jobs85 : List ℕ := [0x401009048501cf27902412092100402014e109bcde4de1]
def raw20Word24Jobs86 : List ℕ := [0x401009048501cf37982412092100402014e109d2e94de4]
def raw20Word24Jobs87 : List ℕ := [0x140c0302008044356ab15caf2dea,0x140c030200804430c06030182deb]
def raw20Word24Jobs88 : List ℕ := [0x984c12090884822120482432190984c4c26048205208028180a06028193a0e148a4060401810060401008040100a38fccd133310a85c229]
def raw20Word24Jobs89 : List ℕ := [0x984c12090884822120482432190984c4c26048205208028180a06028193a0e148a4060401810060401008040100a38fc18130603018c22c]
def raw20Word24Jobs90 : List ℕ := [0x1d0f3b1d810040401030180501ced768c060304780402017523d20906632]
def raw20Word24Jobs91 : List ℕ := [0x4827b3c0c00,0x2704b0,0x2704fe,0x2704bf,0x270501,0x104b6,0xb80504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x14ea70943,0x1eaf50945]
def raw20Word24Jobs92 : List ℕ := [0x12c960946,0x280e0948,0xa06094b,0x9249094c,0xa06094e,0xa06094f,0x170b80951,0x20080954,0x20080955,0x42a8095a,0x42a8095b,0xa8560981]
def raw20Word24Jobs93 : List ℕ := [0xa8560982,0x14ea70984,0x142a10985,0x1e8f40987,0xd86c0988,0x2212098d,0x6e37098e,0x22120990,0x12c960993,0x3a1e0996,0x92490999,0xa655099c]
def raw20Word24Jobs94 : List ℕ := [0xa655099d,0x341b09a2,0x341b09a3,0x142a109c6,0xba5e09cf,0x3e1f09d0,0xd86c09d5,0x6e3709db,0x9e5009de,0xd86c09e4,0x6e3709ea,0x3e1f09eb]
def raw20Word24Jobs95 : List ℕ := [0x3e1f0a1d,0x3e1f0a2c]
def raw20Word24Jobs96 : List ℕ := [0x30180800,0x1804b0,0x1804fe,0x1804bf,0x180501,0x104b6,0xb70504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x14aa50943,0x1e2f10945]
def raw20Word24Jobs97 : List ℕ := [0x12a950946,0x280e0948,0xa06094b,0x8e47094c,0xa06094e,0xa06094f,0x16eb70951,0x20080954,0x20080955,0x3018095a,0x2c16095b,0x7a3d0981]
def raw20Word24Jobs98 : List ℕ := [0x14aa50984,0x1e0f00987,0x2212098d,0x22120990,0x12a950993,0x3a1e0996,0x8e470999,0x2c16099c,0x341b09a2]
def raw20Word24Jobs99 : List ℕ := [0x160b0800,0xb04b0,0xb04fe,0xb04bf,0xb0501,0x104b6,0xb40504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x148a40943,0x1d0e80945]
def raw20Word24Jobs100 : List ℕ := [0x124920946,0x280e0948,0xa06094b,0x8a45094c,0xa06094e,0xa06094f,0x168b40951,0x20080954,0x20080955,0x160b095a,0x2c16095b,0x7a3d0981]
def raw20Word24Jobs101 : List ℕ := [0x148a40984,0x1cee70987,0x2212098d,0x22120990,0x124920993,0x3a1e0996,0x8a450999,0x2c16099c,0x341b09a2]
def raw20Word24Jobs102 : List ℕ := [0x120900800,0x9b04b0,0x2f04fe,0xf704bf,0x6d0501,0x104b6,0xb60504,0x104c5,0x10507,0xd804bc,0x9b04cb,0x32050d,0x6432093f,0x140a0940,0xda6d0942,0x1deef0945,0x128940946]
def raw20Word24Jobs103 : List ℕ := [0x280e0948,0x5e2f094b,0x6432094e,0x2a15094f,0x16cb60951,0x20080954,0x20080955,0x5e2f095a,0x140a095b,0x2a150981,0x1dcee0987,0x140a098d]
def raw20Word24Jobs104 : List ℕ := [0x2a150990,0x128940993,0x3a1e0996,0x140a099c,0x341b09a2]
def raw20Word24Jobs105 : List ℕ := [0x160b0800,0xb04b0,0xb04fe,0xb04bf,0xb0501,0x104b6,0xe00504,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x14ca60943,0x28cba0945]
def raw20Word24Jobs106 : List ℕ := [0x16ab50946,0x280e0948,0xa06094b,0x8c46094c,0xa06094e,0xa06094f,0x1c08d0951,0x20080954,0x20080955,0x160b095a,0x160b095b,0x160b0981]
def raw20Word24Jobs107 : List ℕ := [0x5a2d0982,0x14ca60984,0x28ab90987,0x126930988,0x2212098d,0x6a35098e,0x22120990,0x16a570993,0x3a1e0996,0x8c460999,0x160b099c,0x5a2d099d]
def raw20Word24Jobs108 : List ℕ := [0x341b09a2,0x341b09a3,0xba5e09cf,0x1260a09d5,0x6a3509db,0x9e5009de,0x1260a09e4,0x6a3509ea]
def raw20Word24Jobs109 : List ℕ := [0x160b0800,0xb04b0,0xb04fe,0xb04bf,0xb0501,0xd904b6,0x104c5,0x10507,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xd66b0945,0x1d60e0948,0xa06094b]
def raw20Word24Jobs110 : List ℕ := [0xa06094e,0xa06094f,0xd6080954,0x62080955,0x160b095a,0x160b095b,0x160b0981,0x160b0982,0x62310987,0x2212098d,0x22120990,0x62310996]
def raw20Word24Jobs111 : List ℕ := [0x160b099c,0x160b099d,0xba5e09cf,0x9e5009de]
def raw20ChunkNode4074 : AssignmentTree 48 := raw20Word24Context4074.node ((raw20Word24Jobs109.map raw20Word24Context4074.tree)++((raw20Word24Jobs110.map raw20Word24Context4074.tree)++(raw20Word24Jobs111.map raw20Word24Context4074.tree)))
def raw20ChunkNode4073 : AssignmentTree 48 := raw20Word24Context4073.node [raw20ChunkNode4074]
def raw20ChunkNode3936 : AssignmentTree 48 := raw20Word24Context3936.node (((raw20Word24Jobs105.map raw20Word24Context3936.tree)++(raw20Word24Jobs106.map raw20Word24Context3936.tree))++((raw20Word24Jobs107.map raw20Word24Context3936.tree)++(raw20Word24Jobs108.map raw20Word24Context3936.tree)))
def raw20ChunkNode3935 : AssignmentTree 48 := raw20Word24Context3935.node [raw20ChunkNode3936]
def raw20ChunkNode3642 : AssignmentTree 48 := raw20Word24Context3642.node ((raw20Word24Jobs102.map raw20Word24Context3642.tree)++((raw20Word24Jobs103.map raw20Word24Context3642.tree)++(raw20Word24Jobs104.map raw20Word24Context3642.tree)))
def raw20ChunkNode3641 : AssignmentTree 48 := raw20Word24Context3641.node [raw20ChunkNode3642]
def raw20ChunkNode3537 : AssignmentTree 48 := raw20Word24Context3537.node ((raw20Word24Jobs99.map raw20Word24Context3537.tree)++((raw20Word24Jobs100.map raw20Word24Context3537.tree)++(raw20Word24Jobs101.map raw20Word24Context3537.tree)))
def raw20ChunkNode3536 : AssignmentTree 48 := raw20Word24Context3536.node [raw20ChunkNode3537]
def raw20ChunkNode3432 : AssignmentTree 48 := raw20Word24Context3432.node ((raw20Word24Jobs96.map raw20Word24Context3432.tree)++((raw20Word24Jobs97.map raw20Word24Context3432.tree)++(raw20Word24Jobs98.map raw20Word24Context3432.tree)))
def raw20ChunkNode3431 : AssignmentTree 48 := raw20Word24Context3431.node [raw20ChunkNode3432]
def raw20ChunkNode2970 : AssignmentTree 48 := raw20Word24Context2970.node (((raw20Word24Jobs91.map raw20Word24Context2970.tree)++(raw20Word24Jobs92.map raw20Word24Context2970.tree))++((raw20Word24Jobs93.map raw20Word24Context2970.tree)++((raw20Word24Jobs94.map raw20Word24Context2970.tree)++(raw20Word24Jobs95.map raw20Word24Context2970.tree))))
def raw20ChunkNode2969 : AssignmentTree 48 := raw20Word24Context2969.node [raw20ChunkNode2970]
def raw20ChunkNode2968 : AssignmentTree 48 := raw20Word24Context2968.node (((([raw20ChunkNode2969]++(raw20Word24Jobs81.map raw20Word24Context2968.tree))++((raw20Word24Jobs82.map raw20Word24Context2968.tree)++(raw20Word24Jobs83.map raw20Word24Context2968.tree)))++(((raw20Word24Jobs84.map raw20Word24Context2968.tree)++(raw20Word24Jobs85.map raw20Word24Context2968.tree))++((raw20Word24Jobs86.map raw20Word24Context2968.tree)++(raw20Word24Jobs87.map raw20Word24Context2968.tree))))++((([raw20ChunkNode3431]++[raw20ChunkNode3536])++([raw20ChunkNode3641]++(raw20Word24Jobs88.map raw20Word24Context2968.tree)))++(((raw20Word24Jobs89.map raw20Word24Context2968.tree)++(raw20Word24Jobs90.map raw20Word24Context2968.tree))++([raw20ChunkNode3935]++[raw20ChunkNode4073]))))
def raw20ChunkNode2967 : AssignmentTree 48 := raw20Word24Context2967.node [raw20ChunkNode2968]
def raw20ChunkNode2966 : AssignmentTree 48 := raw20Word24Context2966.node ((([raw20ChunkNode2967]++((raw20Word24Jobs70.map raw20Word24Context2966.tree)++(raw20Word24Jobs71.map raw20Word24Context2966.tree)))++((raw20Word24Jobs72.map raw20Word24Context2966.tree)++((raw20Word24Jobs73.map raw20Word24Context2966.tree)++(raw20Word24Jobs74.map raw20Word24Context2966.tree))))++(((raw20Word24Jobs75.map raw20Word24Context2966.tree)++((raw20Word24Jobs76.map raw20Word24Context2966.tree)++(raw20Word24Jobs77.map raw20Word24Context2966.tree)))++((raw20Word24Jobs78.map raw20Word24Context2966.tree)++((raw20Word24Jobs79.map raw20Word24Context2966.tree)++(raw20Word24Jobs80.map raw20Word24Context2966.tree)))))
def raw20ChunkNode1538 : AssignmentTree 48 := raw20Word24Context1538.node ((raw20Word24Jobs67.map raw20Word24Context1538.tree)++((raw20Word24Jobs68.map raw20Word24Context1538.tree)++(raw20Word24Jobs69.map raw20Word24Context1538.tree)))
def raw20ChunkNode1537 : AssignmentTree 48 := raw20Word24Context1537.node [raw20ChunkNode1538]
def raw20ChunkNode1376 : AssignmentTree 48 := raw20Word24Context1376.node (((raw20Word24Jobs62.map raw20Word24Context1376.tree)++(raw20Word24Jobs63.map raw20Word24Context1376.tree))++((raw20Word24Jobs64.map raw20Word24Context1376.tree)++((raw20Word24Jobs65.map raw20Word24Context1376.tree)++(raw20Word24Jobs66.map raw20Word24Context1376.tree))))
def raw20ChunkNode1375 : AssignmentTree 48 := raw20Word24Context1375.node [raw20ChunkNode1376]
def raw20ChunkNode1245 : AssignmentTree 48 := raw20Word24Context1245.node ((raw20Word24Jobs59.map raw20Word24Context1245.tree)++((raw20Word24Jobs60.map raw20Word24Context1245.tree)++(raw20Word24Jobs61.map raw20Word24Context1245.tree)))
def raw20ChunkNode1244 : AssignmentTree 48 := raw20Word24Context1244.node [raw20ChunkNode1245]
def raw20ChunkNode1163 : AssignmentTree 48 := raw20Word24Context1163.node ((raw20Word24Jobs56.map raw20Word24Context1163.tree)++((raw20Word24Jobs57.map raw20Word24Context1163.tree)++(raw20Word24Jobs58.map raw20Word24Context1163.tree)))
def raw20ChunkNode1162 : AssignmentTree 48 := raw20Word24Context1162.node [raw20ChunkNode1163]
def raw20ChunkNode1061 : AssignmentTree 48 := raw20Word24Context1061.node ((raw20Word24Jobs53.map raw20Word24Context1061.tree)++((raw20Word24Jobs54.map raw20Word24Context1061.tree)++(raw20Word24Jobs55.map raw20Word24Context1061.tree)))
def raw20ChunkNode1060 : AssignmentTree 48 := raw20Word24Context1060.node [raw20ChunkNode1061]
def raw20ChunkNode950 : AssignmentTree 48 := raw20Word24Context950.node ((raw20Word24Jobs50.map raw20Word24Context950.tree)++((raw20Word24Jobs51.map raw20Word24Context950.tree)++(raw20Word24Jobs52.map raw20Word24Context950.tree)))
def raw20ChunkNode949 : AssignmentTree 48 := raw20Word24Context949.node [raw20ChunkNode950]
def raw20ChunkNode833 : AssignmentTree 48 := raw20Word24Context833.node (((raw20Word24Jobs46.map raw20Word24Context833.tree)++(raw20Word24Jobs47.map raw20Word24Context833.tree))++((raw20Word24Jobs48.map raw20Word24Context833.tree)++(raw20Word24Jobs49.map raw20Word24Context833.tree)))
def raw20ChunkNode832 : AssignmentTree 48 := raw20Word24Context832.node [raw20ChunkNode833]
def raw20ChunkNode343 : AssignmentTree 48 := raw20Word24Context343.node ((raw20Word24Jobs43.map raw20Word24Context343.tree)++((raw20Word24Jobs44.map raw20Word24Context343.tree)++(raw20Word24Jobs45.map raw20Word24Context343.tree)))
def raw20ChunkNode342 : AssignmentTree 48 := raw20Word24Context342.node [raw20ChunkNode343]
def raw20ChunkNode25 : AssignmentTree 48 := raw20Word24Context25.node ((((raw20Word24Jobs35.map raw20Word24Context25.tree)++(raw20Word24Jobs36.map raw20Word24Context25.tree))++((raw20Word24Jobs37.map raw20Word24Context25.tree)++(raw20Word24Jobs38.map raw20Word24Context25.tree)))++(((raw20Word24Jobs39.map raw20Word24Context25.tree)++(raw20Word24Jobs40.map raw20Word24Context25.tree))++((raw20Word24Jobs41.map raw20Word24Context25.tree)++(raw20Word24Jobs42.map raw20Word24Context25.tree))))
def raw20ChunkNode24 : AssignmentTree 48 := raw20Word24Context24.node [raw20ChunkNode25]
def raw20ChunkNode23 : AssignmentTree 48 := raw20Word24Context23.node (((([raw20ChunkNode24]++(raw20Word24Jobs25.map raw20Word24Context23.tree))++([raw20ChunkNode342]++(raw20Word24Jobs26.map raw20Word24Context23.tree)))++(((raw20Word24Jobs27.map raw20Word24Context23.tree)++(raw20Word24Jobs28.map raw20Word24Context23.tree))++((raw20Word24Jobs29.map raw20Word24Context23.tree)++((raw20Word24Jobs30.map raw20Word24Context23.tree)++(raw20Word24Jobs31.map raw20Word24Context23.tree)))))++((((raw20Word24Jobs32.map raw20Word24Context23.tree)++(raw20Word24Jobs33.map raw20Word24Context23.tree))++([raw20ChunkNode832]++([raw20ChunkNode949]++[raw20ChunkNode1060])))++(([raw20ChunkNode1162]++[raw20ChunkNode1244])++((raw20Word24Jobs34.map raw20Word24Context23.tree)++([raw20ChunkNode1375]++[raw20ChunkNode1537])))))
def raw20ChunkNode2 : AssignmentTree 48 := raw20Word24Context2.node ((raw20Word24Jobs23.map raw20Word24Context2.tree)++([raw20ChunkNode23]++(raw20Word24Jobs24.map raw20Word24Context2.tree)))
def raw20ChunkNode1 : AssignmentTree 48 := raw20Word24Context1.node (((([raw20ChunkNode2]++(raw20Word24Jobs1.map raw20Word24Context1.tree))++((raw20Word24Jobs2.map raw20Word24Context1.tree)++((raw20Word24Jobs3.map raw20Word24Context1.tree)++(raw20Word24Jobs4.map raw20Word24Context1.tree))))++(((raw20Word24Jobs5.map raw20Word24Context1.tree)++((raw20Word24Jobs6.map raw20Word24Context1.tree)++(raw20Word24Jobs7.map raw20Word24Context1.tree)))++((raw20Word24Jobs8.map raw20Word24Context1.tree)++((raw20Word24Jobs9.map raw20Word24Context1.tree)++(raw20Word24Jobs10.map raw20Word24Context1.tree)))))++((((raw20Word24Jobs11.map raw20Word24Context1.tree)++((raw20Word24Jobs12.map raw20Word24Context1.tree)++(raw20Word24Jobs13.map raw20Word24Context1.tree)))++((raw20Word24Jobs14.map raw20Word24Context1.tree)++((raw20Word24Jobs15.map raw20Word24Context1.tree)++(raw20Word24Jobs16.map raw20Word24Context1.tree))))++(((raw20Word24Jobs17.map raw20Word24Context1.tree)++((raw20Word24Jobs18.map raw20Word24Context1.tree)++(raw20Word24Jobs19.map raw20Word24Context1.tree)))++((raw20Word24Jobs20.map raw20Word24Context1.tree)++((raw20Word24Jobs21.map raw20Word24Context1.tree)++(raw20Word24Jobs22.map raw20Word24Context1.tree))))))
def raw20ChunkNode0 : AssignmentTree 48 := raw20Word24Context0.node ([raw20ChunkNode1]++([raw20ChunkNode2966]++(raw20Word24Jobs0.map raw20Word24Context0.tree)))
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
theorem raw20_chunk_children_0 : raw20Word24Context0.c raw20ChunkNode0.children=true := by decide +kernel
theorem raw20_chunk_children_1 : raw20Word24Context1.c raw20ChunkNode1.children=true := by decide +kernel
theorem raw20_chunk_children_2 : raw20Word24Context2.c raw20ChunkNode2.children=true := by decide +kernel
theorem raw20_chunk_children_23 : raw20Word24Context23.c raw20ChunkNode23.children=true := by decide +kernel
theorem raw20_chunk_children_24 : raw20Word24Context24.c raw20ChunkNode24.children=true := by decide +kernel
theorem raw20_chunk_children_25 : raw20Word24Context25.c raw20ChunkNode25.children=true := by decide +kernel
theorem raw20_chunk_children_342 : raw20Word24Context342.c raw20ChunkNode342.children=true := by decide +kernel
theorem raw20_chunk_children_343 : raw20Word24Context343.c raw20ChunkNode343.children=true := by decide +kernel
theorem raw20_chunk_children_832 : raw20Word24Context832.c raw20ChunkNode832.children=true := by decide +kernel
theorem raw20_chunk_children_833 : raw20Word24Context833.c raw20ChunkNode833.children=true := by decide +kernel
theorem raw20_chunk_children_949 : raw20Word24Context949.c raw20ChunkNode949.children=true := by decide +kernel
theorem raw20_chunk_children_950 : raw20Word24Context950.c raw20ChunkNode950.children=true := by decide +kernel
theorem raw20_chunk_children_1060 : raw20Word24Context1060.c raw20ChunkNode1060.children=true := by decide +kernel
theorem raw20_chunk_children_1061 : raw20Word24Context1061.c raw20ChunkNode1061.children=true := by decide +kernel
theorem raw20_chunk_children_1162 : raw20Word24Context1162.c raw20ChunkNode1162.children=true := by decide +kernel
theorem raw20_chunk_children_1163 : raw20Word24Context1163.c raw20ChunkNode1163.children=true := by decide +kernel
theorem raw20_chunk_children_1244 : raw20Word24Context1244.c raw20ChunkNode1244.children=true := by decide +kernel
theorem raw20_chunk_children_1245 : raw20Word24Context1245.c raw20ChunkNode1245.children=true := by decide +kernel
theorem raw20_chunk_children_1375 : raw20Word24Context1375.c raw20ChunkNode1375.children=true := by decide +kernel
theorem raw20_chunk_children_1376 : raw20Word24Context1376.c raw20ChunkNode1376.children=true := by decide +kernel
theorem raw20_chunk_children_1537 : raw20Word24Context1537.c raw20ChunkNode1537.children=true := by decide +kernel
theorem raw20_chunk_children_1538 : raw20Word24Context1538.c raw20ChunkNode1538.children=true := by decide +kernel
theorem raw20_chunk_children_2966 : raw20Word24Context2966.c raw20ChunkNode2966.children=true := by decide +kernel
theorem raw20_chunk_children_2967 : raw20Word24Context2967.c raw20ChunkNode2967.children=true := by decide +kernel
theorem raw20_chunk_children_2968 : raw20Word24Context2968.c raw20ChunkNode2968.children=true := by decide +kernel
theorem raw20_chunk_children_2969 : raw20Word24Context2969.c raw20ChunkNode2969.children=true := by decide +kernel
theorem raw20_chunk_children_2970 : raw20Word24Context2970.c raw20ChunkNode2970.children=true := by decide +kernel
theorem raw20_chunk_children_3431 : raw20Word24Context3431.c raw20ChunkNode3431.children=true := by decide +kernel
theorem raw20_chunk_children_3432 : raw20Word24Context3432.c raw20ChunkNode3432.children=true := by decide +kernel
theorem raw20_chunk_children_3536 : raw20Word24Context3536.c raw20ChunkNode3536.children=true := by decide +kernel
theorem raw20_chunk_children_3537 : raw20Word24Context3537.c raw20ChunkNode3537.children=true := by decide +kernel
theorem raw20_chunk_children_3641 : raw20Word24Context3641.c raw20ChunkNode3641.children=true := by decide +kernel
theorem raw20_chunk_children_3642 : raw20Word24Context3642.c raw20ChunkNode3642.children=true := by decide +kernel
theorem raw20_chunk_children_3935 : raw20Word24Context3935.c raw20ChunkNode3935.children=true := by decide +kernel
theorem raw20_chunk_children_3936 : raw20Word24Context3936.c raw20ChunkNode3936.children=true := by decide +kernel
theorem raw20_chunk_children_4073 : raw20Word24Context4073.c raw20ChunkNode4073.children=true := by decide +kernel
theorem raw20_chunk_children_4074 : raw20Word24Context4074.c raw20ChunkNode4074.children=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw20_word_checked_0 : raw20Word24Context0.check raw20Word24Jobs0=true := by decide +kernel
theorem raw20_word_checked_1 : raw20Word24Context1.check raw20Word24Jobs1=true := by decide +kernel
theorem raw20_word_checked_2 : raw20Word24Context1.check raw20Word24Jobs2=true := by decide +kernel
theorem raw20_word_checked_3 : raw20Word24Context1.check raw20Word24Jobs3=true := by decide +kernel
theorem raw20_word_checked_4 : raw20Word24Context1.check raw20Word24Jobs4=true := by decide +kernel
theorem raw20_word_checked_5 : raw20Word24Context1.check raw20Word24Jobs5=true := by decide +kernel
theorem raw20_word_checked_6 : raw20Word24Context1.check raw20Word24Jobs6=true := by decide +kernel
theorem raw20_word_checked_7 : raw20Word24Context1.check raw20Word24Jobs7=true := by decide +kernel
theorem raw20_word_checked_8 : raw20Word24Context1.check raw20Word24Jobs8=true := by decide +kernel
theorem raw20_word_checked_9 : raw20Word24Context1.check raw20Word24Jobs9=true := by decide +kernel
theorem raw20_word_checked_10 : raw20Word24Context1.check raw20Word24Jobs10=true := by decide +kernel
theorem raw20_word_checked_11 : raw20Word24Context1.check raw20Word24Jobs11=true := by decide +kernel
theorem raw20_word_checked_12 : raw20Word24Context1.check raw20Word24Jobs12=true := by decide +kernel
theorem raw20_word_checked_13 : raw20Word24Context1.check raw20Word24Jobs13=true := by decide +kernel
theorem raw20_word_checked_14 : raw20Word24Context1.check raw20Word24Jobs14=true := by decide +kernel
theorem raw20_word_checked_15 : raw20Word24Context1.check raw20Word24Jobs15=true := by decide +kernel
theorem raw20_word_checked_16 : raw20Word24Context1.check raw20Word24Jobs16=true := by decide +kernel
theorem raw20_word_checked_17 : raw20Word24Context1.check raw20Word24Jobs17=true := by decide +kernel
theorem raw20_word_checked_18 : raw20Word24Context1.check raw20Word24Jobs18=true := by decide +kernel
theorem raw20_word_checked_19 : raw20Word24Context1.check raw20Word24Jobs19=true := by decide +kernel
theorem raw20_word_checked_20 : raw20Word24Context1.check raw20Word24Jobs20=true := by decide +kernel
theorem raw20_word_checked_21 : raw20Word24Context1.check raw20Word24Jobs21=true := by decide +kernel
theorem raw20_word_checked_22 : raw20Word24Context1.check raw20Word24Jobs22=true := by decide +kernel
theorem raw20_word_checked_23 : raw20Word24Context2.check raw20Word24Jobs23=true := by decide +kernel
theorem raw20_word_checked_24 : raw20Word24Context2.check raw20Word24Jobs24=true := by decide +kernel
theorem raw20_word_checked_25 : raw20Word24Context23.check raw20Word24Jobs25=true := by decide +kernel
theorem raw20_word_checked_26 : raw20Word24Context23.check raw20Word24Jobs26=true := by decide +kernel
theorem raw20_word_checked_27 : raw20Word24Context23.check raw20Word24Jobs27=true := by decide +kernel
theorem raw20_word_checked_28 : raw20Word24Context23.check raw20Word24Jobs28=true := by decide +kernel
theorem raw20_word_checked_29 : raw20Word24Context23.check raw20Word24Jobs29=true := by decide +kernel
theorem raw20_word_checked_30 : raw20Word24Context23.check raw20Word24Jobs30=true := by decide +kernel
theorem raw20_word_checked_31 : raw20Word24Context23.check raw20Word24Jobs31=true := by decide +kernel
theorem raw20_word_checked_32 : raw20Word24Context23.check raw20Word24Jobs32=true := by decide +kernel
theorem raw20_word_checked_33 : raw20Word24Context23.check raw20Word24Jobs33=true := by decide +kernel
theorem raw20_word_checked_34 : raw20Word24Context23.check raw20Word24Jobs34=true := by decide +kernel
theorem raw20_word_checked_35 : raw20Word24Context25.check raw20Word24Jobs35=true := by decide +kernel
theorem raw20_word_checked_36 : raw20Word24Context25.check raw20Word24Jobs36=true := by decide +kernel
theorem raw20_word_checked_37 : raw20Word24Context25.check raw20Word24Jobs37=true := by decide +kernel
theorem raw20_word_checked_38 : raw20Word24Context25.check raw20Word24Jobs38=true := by decide +kernel
theorem raw20_word_checked_39 : raw20Word24Context25.check raw20Word24Jobs39=true := by decide +kernel
theorem raw20_word_checked_40 : raw20Word24Context25.check raw20Word24Jobs40=true := by decide +kernel
theorem raw20_word_checked_41 : raw20Word24Context25.check raw20Word24Jobs41=true := by decide +kernel
theorem raw20_word_checked_42 : raw20Word24Context25.check raw20Word24Jobs42=true := by decide +kernel
theorem raw20_word_checked_43 : raw20Word24Context343.check raw20Word24Jobs43=true := by decide +kernel
theorem raw20_word_checked_44 : raw20Word24Context343.check raw20Word24Jobs44=true := by decide +kernel
theorem raw20_word_checked_45 : raw20Word24Context343.check raw20Word24Jobs45=true := by decide +kernel
theorem raw20_word_checked_46 : raw20Word24Context833.check raw20Word24Jobs46=true := by decide +kernel
theorem raw20_word_checked_47 : raw20Word24Context833.check raw20Word24Jobs47=true := by decide +kernel
theorem raw20_word_checked_48 : raw20Word24Context833.check raw20Word24Jobs48=true := by decide +kernel
theorem raw20_word_checked_49 : raw20Word24Context833.check raw20Word24Jobs49=true := by decide +kernel
theorem raw20_word_checked_50 : raw20Word24Context950.check raw20Word24Jobs50=true := by decide +kernel
theorem raw20_word_checked_51 : raw20Word24Context950.check raw20Word24Jobs51=true := by decide +kernel
theorem raw20_word_checked_52 : raw20Word24Context950.check raw20Word24Jobs52=true := by decide +kernel
theorem raw20_word_checked_53 : raw20Word24Context1061.check raw20Word24Jobs53=true := by decide +kernel
theorem raw20_word_checked_54 : raw20Word24Context1061.check raw20Word24Jobs54=true := by decide +kernel
theorem raw20_word_checked_55 : raw20Word24Context1061.check raw20Word24Jobs55=true := by decide +kernel
theorem raw20_word_checked_56 : raw20Word24Context1163.check raw20Word24Jobs56=true := by decide +kernel
theorem raw20_word_checked_57 : raw20Word24Context1163.check raw20Word24Jobs57=true := by decide +kernel
theorem raw20_word_checked_58 : raw20Word24Context1163.check raw20Word24Jobs58=true := by decide +kernel
theorem raw20_word_checked_59 : raw20Word24Context1245.check raw20Word24Jobs59=true := by decide +kernel
theorem raw20_word_checked_60 : raw20Word24Context1245.check raw20Word24Jobs60=true := by decide +kernel
theorem raw20_word_checked_61 : raw20Word24Context1245.check raw20Word24Jobs61=true := by decide +kernel
theorem raw20_word_checked_62 : raw20Word24Context1376.check raw20Word24Jobs62=true := by decide +kernel
theorem raw20_word_checked_63 : raw20Word24Context1376.check raw20Word24Jobs63=true := by decide +kernel
theorem raw20_word_checked_64 : raw20Word24Context1376.check raw20Word24Jobs64=true := by decide +kernel
theorem raw20_word_checked_65 : raw20Word24Context1376.check raw20Word24Jobs65=true := by decide +kernel
theorem raw20_word_checked_66 : raw20Word24Context1376.check raw20Word24Jobs66=true := by decide +kernel
theorem raw20_word_checked_67 : raw20Word24Context1538.check raw20Word24Jobs67=true := by decide +kernel
theorem raw20_word_checked_68 : raw20Word24Context1538.check raw20Word24Jobs68=true := by decide +kernel
theorem raw20_word_checked_69 : raw20Word24Context1538.check raw20Word24Jobs69=true := by decide +kernel
theorem raw20_word_checked_70 : raw20Word24Context2966.check raw20Word24Jobs70=true := by decide +kernel
theorem raw20_word_checked_71 : raw20Word24Context2966.check raw20Word24Jobs71=true := by decide +kernel
theorem raw20_word_checked_72 : raw20Word24Context2966.check raw20Word24Jobs72=true := by decide +kernel
theorem raw20_word_checked_73 : raw20Word24Context2966.check raw20Word24Jobs73=true := by decide +kernel
theorem raw20_word_checked_74 : raw20Word24Context2966.check raw20Word24Jobs74=true := by decide +kernel
theorem raw20_word_checked_75 : raw20Word24Context2966.check raw20Word24Jobs75=true := by decide +kernel
theorem raw20_word_checked_76 : raw20Word24Context2966.check raw20Word24Jobs76=true := by decide +kernel
theorem raw20_word_checked_77 : raw20Word24Context2966.check raw20Word24Jobs77=true := by decide +kernel
theorem raw20_word_checked_78 : raw20Word24Context2966.check raw20Word24Jobs78=true := by decide +kernel
theorem raw20_word_checked_79 : raw20Word24Context2966.check raw20Word24Jobs79=true := by decide +kernel
theorem raw20_word_checked_80 : raw20Word24Context2966.check raw20Word24Jobs80=true := by decide +kernel
theorem raw20_word_checked_81 : raw20Word24Context2968.check raw20Word24Jobs81=true := by decide +kernel
theorem raw20_word_checked_82 : raw20Word24Context2968.check raw20Word24Jobs82=true := by decide +kernel
theorem raw20_word_checked_83 : raw20Word24Context2968.check raw20Word24Jobs83=true := by decide +kernel
theorem raw20_word_checked_84 : raw20Word24Context2968.check raw20Word24Jobs84=true := by decide +kernel
theorem raw20_word_checked_85 : raw20Word24Context2968.check raw20Word24Jobs85=true := by decide +kernel
theorem raw20_word_checked_86 : raw20Word24Context2968.check raw20Word24Jobs86=true := by decide +kernel
theorem raw20_word_checked_87 : raw20Word24Context2968.check raw20Word24Jobs87=true := by decide +kernel
theorem raw20_word_checked_88 : raw20Word24Context2968.check raw20Word24Jobs88=true := by decide +kernel
theorem raw20_word_checked_89 : raw20Word24Context2968.check raw20Word24Jobs89=true := by decide +kernel
theorem raw20_word_checked_90 : raw20Word24Context2968.check raw20Word24Jobs90=true := by decide +kernel
theorem raw20_word_checked_91 : raw20Word24Context2970.check raw20Word24Jobs91=true := by decide +kernel
theorem raw20_word_checked_92 : raw20Word24Context2970.check raw20Word24Jobs92=true := by decide +kernel
theorem raw20_word_checked_93 : raw20Word24Context2970.check raw20Word24Jobs93=true := by decide +kernel
theorem raw20_word_checked_94 : raw20Word24Context2970.check raw20Word24Jobs94=true := by decide +kernel
theorem raw20_word_checked_95 : raw20Word24Context2970.check raw20Word24Jobs95=true := by decide +kernel
theorem raw20_word_checked_96 : raw20Word24Context3432.check raw20Word24Jobs96=true := by decide +kernel
theorem raw20_word_checked_97 : raw20Word24Context3432.check raw20Word24Jobs97=true := by decide +kernel
theorem raw20_word_checked_98 : raw20Word24Context3432.check raw20Word24Jobs98=true := by decide +kernel
theorem raw20_word_checked_99 : raw20Word24Context3537.check raw20Word24Jobs99=true := by decide +kernel
theorem raw20_word_checked_100 : raw20Word24Context3537.check raw20Word24Jobs100=true := by decide +kernel
theorem raw20_word_checked_101 : raw20Word24Context3537.check raw20Word24Jobs101=true := by decide +kernel
theorem raw20_word_checked_102 : raw20Word24Context3642.check raw20Word24Jobs102=true := by decide +kernel
theorem raw20_word_checked_103 : raw20Word24Context3642.check raw20Word24Jobs103=true := by decide +kernel
theorem raw20_word_checked_104 : raw20Word24Context3642.check raw20Word24Jobs104=true := by decide +kernel
theorem raw20_word_checked_105 : raw20Word24Context3936.check raw20Word24Jobs105=true := by decide +kernel
theorem raw20_word_checked_106 : raw20Word24Context3936.check raw20Word24Jobs106=true := by decide +kernel
theorem raw20_word_checked_107 : raw20Word24Context3936.check raw20Word24Jobs107=true := by decide +kernel
theorem raw20_word_checked_108 : raw20Word24Context3936.check raw20Word24Jobs108=true := by decide +kernel
theorem raw20_word_checked_109 : raw20Word24Context4074.check raw20Word24Jobs109=true := by decide +kernel
theorem raw20_word_checked_110 : raw20Word24Context4074.check raw20Word24Jobs110=true := by decide +kernel
theorem raw20_word_checked_111 : raw20Word24Context4074.check raw20Word24Jobs111=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw20_chunk_evidence_4074 : raw20Word24Context4074.E raw20ChunkNode4074 :=
  PatternContext.step (ctx:=raw20Word24Context4074) raw20_chunk_children_4074 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_109) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_110) (PatternContext.evidence raw20_word_checked_111)))
theorem raw20_chunk_evidence_4073 : raw20Word24Context4073.E raw20ChunkNode4073 :=
  PatternContext.step (ctx:=raw20Word24Context4073) raw20_chunk_children_4073 (refinementEvidence_singleton raw20_chunk_evidence_4074)
theorem raw20_chunk_evidence_3936 : raw20Word24Context3936.E raw20ChunkNode3936 :=
  PatternContext.step (ctx:=raw20Word24Context3936) raw20_chunk_children_3936 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_105) (PatternContext.evidence raw20_word_checked_106)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_107) (PatternContext.evidence raw20_word_checked_108)))
theorem raw20_chunk_evidence_3935 : raw20Word24Context3935.E raw20ChunkNode3935 :=
  PatternContext.step (ctx:=raw20Word24Context3935) raw20_chunk_children_3935 (refinementEvidence_singleton raw20_chunk_evidence_3936)
theorem raw20_chunk_evidence_3642 : raw20Word24Context3642.E raw20ChunkNode3642 :=
  PatternContext.step (ctx:=raw20Word24Context3642) raw20_chunk_children_3642 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_102) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_103) (PatternContext.evidence raw20_word_checked_104)))
theorem raw20_chunk_evidence_3641 : raw20Word24Context3641.E raw20ChunkNode3641 :=
  PatternContext.step (ctx:=raw20Word24Context3641) raw20_chunk_children_3641 (refinementEvidence_singleton raw20_chunk_evidence_3642)
theorem raw20_chunk_evidence_3537 : raw20Word24Context3537.E raw20ChunkNode3537 :=
  PatternContext.step (ctx:=raw20Word24Context3537) raw20_chunk_children_3537 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_99) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_100) (PatternContext.evidence raw20_word_checked_101)))
theorem raw20_chunk_evidence_3536 : raw20Word24Context3536.E raw20ChunkNode3536 :=
  PatternContext.step (ctx:=raw20Word24Context3536) raw20_chunk_children_3536 (refinementEvidence_singleton raw20_chunk_evidence_3537)
theorem raw20_chunk_evidence_3432 : raw20Word24Context3432.E raw20ChunkNode3432 :=
  PatternContext.step (ctx:=raw20Word24Context3432) raw20_chunk_children_3432 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_96) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_97) (PatternContext.evidence raw20_word_checked_98)))
theorem raw20_chunk_evidence_3431 : raw20Word24Context3431.E raw20ChunkNode3431 :=
  PatternContext.step (ctx:=raw20Word24Context3431) raw20_chunk_children_3431 (refinementEvidence_singleton raw20_chunk_evidence_3432)
theorem raw20_chunk_evidence_2970 : raw20Word24Context2970.E raw20ChunkNode2970 :=
  PatternContext.step (ctx:=raw20Word24Context2970) raw20_chunk_children_2970 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_91) (PatternContext.evidence raw20_word_checked_92)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_93) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_94) (PatternContext.evidence raw20_word_checked_95))))
theorem raw20_chunk_evidence_2969 : raw20Word24Context2969.E raw20ChunkNode2969 :=
  PatternContext.step (ctx:=raw20Word24Context2969) raw20_chunk_children_2969 (refinementEvidence_singleton raw20_chunk_evidence_2970)
theorem raw20_chunk_evidence_2968 : raw20Word24Context2968.E raw20ChunkNode2968 :=
  PatternContext.step (ctx:=raw20Word24Context2968) raw20_chunk_children_2968 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2969) (PatternContext.evidence raw20_word_checked_81)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_82) (PatternContext.evidence raw20_word_checked_83))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_84) (PatternContext.evidence raw20_word_checked_85)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_86) (PatternContext.evidence raw20_word_checked_87)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3431) (refinementEvidence_singleton raw20_chunk_evidence_3536)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3641) (PatternContext.evidence raw20_word_checked_88))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_89) (PatternContext.evidence raw20_word_checked_90)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3935) (refinementEvidence_singleton raw20_chunk_evidence_4073)))))
theorem raw20_chunk_evidence_2967 : raw20Word24Context2967.E raw20ChunkNode2967 :=
  PatternContext.step (ctx:=raw20Word24Context2967) raw20_chunk_children_2967 (refinementEvidence_singleton raw20_chunk_evidence_2968)
theorem raw20_chunk_evidence_2966 : raw20Word24Context2966.E raw20ChunkNode2966 :=
  PatternContext.step (ctx:=raw20Word24Context2966) raw20_chunk_children_2966 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2967) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_70) (PatternContext.evidence raw20_word_checked_71))) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_72) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_73) (PatternContext.evidence raw20_word_checked_74)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_75) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_76) (PatternContext.evidence raw20_word_checked_77))) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_78) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_79) (PatternContext.evidence raw20_word_checked_80)))))
theorem raw20_chunk_evidence_1538 : raw20Word24Context1538.E raw20ChunkNode1538 :=
  PatternContext.step (ctx:=raw20Word24Context1538) raw20_chunk_children_1538 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_67) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_68) (PatternContext.evidence raw20_word_checked_69)))
theorem raw20_chunk_evidence_1537 : raw20Word24Context1537.E raw20ChunkNode1537 :=
  PatternContext.step (ctx:=raw20Word24Context1537) raw20_chunk_children_1537 (refinementEvidence_singleton raw20_chunk_evidence_1538)
theorem raw20_chunk_evidence_1376 : raw20Word24Context1376.E raw20ChunkNode1376 :=
  PatternContext.step (ctx:=raw20Word24Context1376) raw20_chunk_children_1376 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_62) (PatternContext.evidence raw20_word_checked_63)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_64) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_65) (PatternContext.evidence raw20_word_checked_66))))
theorem raw20_chunk_evidence_1375 : raw20Word24Context1375.E raw20ChunkNode1375 :=
  PatternContext.step (ctx:=raw20Word24Context1375) raw20_chunk_children_1375 (refinementEvidence_singleton raw20_chunk_evidence_1376)
theorem raw20_chunk_evidence_1245 : raw20Word24Context1245.E raw20ChunkNode1245 :=
  PatternContext.step (ctx:=raw20Word24Context1245) raw20_chunk_children_1245 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_59) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_60) (PatternContext.evidence raw20_word_checked_61)))
theorem raw20_chunk_evidence_1244 : raw20Word24Context1244.E raw20ChunkNode1244 :=
  PatternContext.step (ctx:=raw20Word24Context1244) raw20_chunk_children_1244 (refinementEvidence_singleton raw20_chunk_evidence_1245)
theorem raw20_chunk_evidence_1163 : raw20Word24Context1163.E raw20ChunkNode1163 :=
  PatternContext.step (ctx:=raw20Word24Context1163) raw20_chunk_children_1163 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_56) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_57) (PatternContext.evidence raw20_word_checked_58)))
theorem raw20_chunk_evidence_1162 : raw20Word24Context1162.E raw20ChunkNode1162 :=
  PatternContext.step (ctx:=raw20Word24Context1162) raw20_chunk_children_1162 (refinementEvidence_singleton raw20_chunk_evidence_1163)
theorem raw20_chunk_evidence_1061 : raw20Word24Context1061.E raw20ChunkNode1061 :=
  PatternContext.step (ctx:=raw20Word24Context1061) raw20_chunk_children_1061 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_53) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_54) (PatternContext.evidence raw20_word_checked_55)))
theorem raw20_chunk_evidence_1060 : raw20Word24Context1060.E raw20ChunkNode1060 :=
  PatternContext.step (ctx:=raw20Word24Context1060) raw20_chunk_children_1060 (refinementEvidence_singleton raw20_chunk_evidence_1061)
theorem raw20_chunk_evidence_950 : raw20Word24Context950.E raw20ChunkNode950 :=
  PatternContext.step (ctx:=raw20Word24Context950) raw20_chunk_children_950 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_50) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_51) (PatternContext.evidence raw20_word_checked_52)))
theorem raw20_chunk_evidence_949 : raw20Word24Context949.E raw20ChunkNode949 :=
  PatternContext.step (ctx:=raw20Word24Context949) raw20_chunk_children_949 (refinementEvidence_singleton raw20_chunk_evidence_950)
theorem raw20_chunk_evidence_833 : raw20Word24Context833.E raw20ChunkNode833 :=
  PatternContext.step (ctx:=raw20Word24Context833) raw20_chunk_children_833 (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_46) (PatternContext.evidence raw20_word_checked_47)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_48) (PatternContext.evidence raw20_word_checked_49)))
theorem raw20_chunk_evidence_832 : raw20Word24Context832.E raw20ChunkNode832 :=
  PatternContext.step (ctx:=raw20Word24Context832) raw20_chunk_children_832 (refinementEvidence_singleton raw20_chunk_evidence_833)
theorem raw20_chunk_evidence_343 : raw20Word24Context343.E raw20ChunkNode343 :=
  PatternContext.step (ctx:=raw20Word24Context343) raw20_chunk_children_343 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_43) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_44) (PatternContext.evidence raw20_word_checked_45)))
theorem raw20_chunk_evidence_342 : raw20Word24Context342.E raw20ChunkNode342 :=
  PatternContext.step (ctx:=raw20Word24Context342) raw20_chunk_children_342 (refinementEvidence_singleton raw20_chunk_evidence_343)
theorem raw20_chunk_evidence_25 : raw20Word24Context25.E raw20ChunkNode25 :=
  PatternContext.step (ctx:=raw20Word24Context25) raw20_chunk_children_25 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_35) (PatternContext.evidence raw20_word_checked_36)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_37) (PatternContext.evidence raw20_word_checked_38))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_39) (PatternContext.evidence raw20_word_checked_40)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_41) (PatternContext.evidence raw20_word_checked_42))))
theorem raw20_chunk_evidence_24 : raw20Word24Context24.E raw20ChunkNode24 :=
  PatternContext.step (ctx:=raw20Word24Context24) raw20_chunk_children_24 (refinementEvidence_singleton raw20_chunk_evidence_25)
theorem raw20_chunk_evidence_23 : raw20Word24Context23.E raw20ChunkNode23 :=
  PatternContext.step (ctx:=raw20Word24Context23) raw20_chunk_children_23 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_24) (PatternContext.evidence raw20_word_checked_25)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_342) (PatternContext.evidence raw20_word_checked_26))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_27) (PatternContext.evidence raw20_word_checked_28)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_29) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_30) (PatternContext.evidence raw20_word_checked_31))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_32) (PatternContext.evidence raw20_word_checked_33)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_832) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_949) (refinementEvidence_singleton raw20_chunk_evidence_1060)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1162) (refinementEvidence_singleton raw20_chunk_evidence_1244)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_34) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1375) (refinementEvidence_singleton raw20_chunk_evidence_1537))))))
theorem raw20_chunk_evidence_2 : raw20Word24Context2.E raw20ChunkNode2 :=
  PatternContext.step (ctx:=raw20Word24Context2) raw20_chunk_children_2 (refinementEvidence_append (PatternContext.evidence raw20_word_checked_23) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_23) (PatternContext.evidence raw20_word_checked_24)))
theorem raw20_chunk_evidence_1 : raw20Word24Context1.E raw20ChunkNode1 :=
  PatternContext.step (ctx:=raw20Word24Context1) raw20_chunk_children_1 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2) (PatternContext.evidence raw20_word_checked_1)) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_2) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_3) (PatternContext.evidence raw20_word_checked_4)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_5) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_6) (PatternContext.evidence raw20_word_checked_7))) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_8) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_9) (PatternContext.evidence raw20_word_checked_10))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_11) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_12) (PatternContext.evidence raw20_word_checked_13))) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_14) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_15) (PatternContext.evidence raw20_word_checked_16)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw20_word_checked_17) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_18) (PatternContext.evidence raw20_word_checked_19))) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_20) (refinementEvidence_append (PatternContext.evidence raw20_word_checked_21) (PatternContext.evidence raw20_word_checked_22))))))
theorem raw20_chunk_evidence_0 : raw20Word24Context0.E raw20ChunkNode0 :=
  PatternContext.step (ctx:=raw20Word24Context0) raw20_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2966) (PatternContext.evidence raw20_word_checked_0)))
theorem raw20_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch20.target.vertexCount rawPatch20.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw20ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune raw20ChunkSupport0 raw20ChunkPlan0 raw20ChunkNode0 := raw20_chunk_evidence_0
  rw [←raw20_edge_values] at hcert
  exact rawPatch_transition_of_literalArcEvidence avoid cover rawPatch20 rawPatch20_positive
    raw20FastOracle raw20CompactLengthOracle
    raw20_fast_oracle_valid raw20_compact_length_summary
    raw20ChunkTargets raw20ChunkSupport0 raw20ChunkPlan0 raw20ChunkNode0
    raw20_chunk_root_support raw20_chunk_root_eq raw20_chunk_plan_valid raw20_chunk_plan_faces hcert f

#print axioms raw20_chunked_transition
end FullTurnCertificate
