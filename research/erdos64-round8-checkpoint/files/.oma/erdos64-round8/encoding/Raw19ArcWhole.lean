import RankInputs19
import ArcPrune
import PackedSixHybrid

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
abbrev raw19EdgeValues : List (ℕ×ℕ) := rawPatch19.target.edges
theorem raw19_edge_values : rawPatch19.target.edges=raw19EdgeValues := rfl

def raw19ChunkTargets : List NextTarget := []
def raw19ChunkPrune : PartialState (Fin 48) → Bool :=
  arcPrune raw19CompactLengthOracle
def raw19ChunkRoot : Fin 12 → Option (Fin 48) := patchRootAssignment rawPatch19 rawPatch19_positive

def raw19ChunkSupport0 : Finset (Fin 48) := {6,7,47}
def raw19ChunkSupport1 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,47}
def raw19ChunkSupport2 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,47}
def raw19ChunkSupport3 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,47}
def raw19ChunkSupport4 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,47}
def raw19ChunkSupport5 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,47}
def raw19ChunkSupport6 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,47}
def raw19ChunkSupport7 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47}

def raw19ChunkFace0 : Fin 12 → Fin 48 := ![0,1,2,3,4,5,6,7,8,9,10,11]
theorem raw19_chunk_face0_eq :
    patchFaceFunction rawPatch19 rawPatch19_positive [0,1,2,3,4,5,6,7,8,9,10,11]=raw19ChunkFace0 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch19 rawPatch19_positive [0,1,2,3,4,5,6,7,8,9,10,11] i).val=(raw19ChunkFace0 i).val) i
def raw19ChunkRefFace0 : RefinementFace 48 :=
  ⟨{0,1,2,3,4,5,6,7,8,9,10,11},raw19ChunkSupport1,raw19ChunkFace0⟩

def raw19ChunkFace1 : Fin 12 → Fin 48 := ![0,1,2,12,13,14,15,16,17,18,19,20]
theorem raw19_chunk_face1_eq :
    patchFaceFunction rawPatch19 rawPatch19_positive [0,1,2,12,13,14,15,16,17,18,19,20]=raw19ChunkFace1 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch19 rawPatch19_positive [0,1,2,12,13,14,15,16,17,18,19,20] i).val=(raw19ChunkFace1 i).val) i
def raw19ChunkRefFace1 : RefinementFace 48 :=
  ⟨{0,1,2,12,13,14,15,16,17,18,19,20},raw19ChunkSupport2,raw19ChunkFace1⟩

def raw19ChunkFace2 : Fin 12 → Fin 48 := ![0,1,21,22,23,24,25,7,8,9,10,11]
theorem raw19_chunk_face2_eq :
    patchFaceFunction rawPatch19 rawPatch19_positive [0,1,21,22,23,24,25,7,8,9,10,11]=raw19ChunkFace2 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch19 rawPatch19_positive [0,1,21,22,23,24,25,7,8,9,10,11] i).val=(raw19ChunkFace2 i).val) i
def raw19ChunkRefFace2 : RefinementFace 48 :=
  ⟨{0,1,7,8,9,10,11,21,22,23,24,25},raw19ChunkSupport3,raw19ChunkFace2⟩

def raw19ChunkFace3 : Fin 12 → Fin 48 := ![0,11,33,32,31,30,29,28,27,26,19,20]
theorem raw19_chunk_face3_eq :
    patchFaceFunction rawPatch19 rawPatch19_positive [0,11,33,32,31,30,29,28,27,26,19,20]=raw19ChunkFace3 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch19 rawPatch19_positive [0,11,33,32,31,30,29,28,27,26,19,20] i).val=(raw19ChunkFace3 i).val) i
def raw19ChunkRefFace3 : RefinementFace 48 :=
  ⟨{0,11,19,20,26,27,28,29,30,31,32,33},raw19ChunkSupport4,raw19ChunkFace3⟩

def raw19ChunkFace4 : Fin 12 → Fin 48 := ![1,2,3,4,5,6,7,25,24,23,22,21]
theorem raw19_chunk_face4_eq :
    patchFaceFunction rawPatch19 rawPatch19_positive [1,2,3,4,5,6,7,25,24,23,22,21]=raw19ChunkFace4 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch19 rawPatch19_positive [1,2,3,4,5,6,7,25,24,23,22,21] i).val=(raw19ChunkFace4 i).val) i
def raw19ChunkRefFace4 : RefinementFace 48 :=
  ⟨{1,2,3,4,5,6,7,21,22,23,24,25},raw19ChunkSupport5,raw19ChunkFace4⟩

def raw19ChunkFace5 : Fin 12 → Fin 48 := ![2,3,4,40,39,38,37,36,35,34,13,12]
theorem raw19_chunk_face5_eq :
    patchFaceFunction rawPatch19 rawPatch19_positive [2,3,4,40,39,38,37,36,35,34,13,12]=raw19ChunkFace5 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch19 rawPatch19_positive [2,3,4,40,39,38,37,36,35,34,13,12] i).val=(raw19ChunkFace5 i).val) i
def raw19ChunkRefFace5 : RefinementFace 48 :=
  ⟨{2,3,4,12,13,34,35,36,37,38,39,40},raw19ChunkSupport6,raw19ChunkFace5⟩

def raw19ChunkFace6 : Fin 12 → Fin 48 := ![4,5,6,47,46,45,44,43,42,41,39,40]
theorem raw19_chunk_face6_eq :
    patchFaceFunction rawPatch19 rawPatch19_positive [4,5,6,47,46,45,44,43,42,41,39,40]=raw19ChunkFace6 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch19 rawPatch19_positive [4,5,6,47,46,45,44,43,42,41,39,40] i).val=(raw19ChunkFace6 i).val) i
def raw19ChunkRefFace6 : RefinementFace 48 :=
  ⟨{4,5,6,39,40,41,42,43,44,45,46,47},raw19ChunkSupport7,raw19ChunkFace6⟩

def raw19ChunkPlan7 : List (RefinementFace 48) := []
def raw19ChunkPlan6 : List (RefinementFace 48) := raw19ChunkRefFace6::raw19ChunkPlan7
def raw19ChunkPlan5 : List (RefinementFace 48) := raw19ChunkRefFace5::raw19ChunkPlan6
def raw19ChunkPlan4 : List (RefinementFace 48) := raw19ChunkRefFace4::raw19ChunkPlan5
def raw19ChunkPlan3 : List (RefinementFace 48) := raw19ChunkRefFace3::raw19ChunkPlan4
def raw19ChunkPlan2 : List (RefinementFace 48) := raw19ChunkRefFace2::raw19ChunkPlan3
def raw19ChunkPlan1 : List (RefinementFace 48) := raw19ChunkRefFace1::raw19ChunkPlan2
def raw19ChunkPlan0 : List (RefinementFace 48) := raw19ChunkRefFace0::raw19ChunkPlan1

theorem raw19_chunk_root_support :
    raw19ChunkSupport0=assignmentSupport raw19ChunkRoot := by decide +kernel
theorem raw19_chunk_plan_valid : SupportPlanValid raw19ChunkSupport0 raw19ChunkPlan0 := by
  decide +kernel
theorem raw19_chunk_plan_faces :
    raw19ChunkPlan0.map RefinementFace.face=patchFaceFunctions rawPatch19 rawPatch19_positive := by
  change [raw19ChunkFace0,raw19ChunkFace1,raw19ChunkFace2,raw19ChunkFace3,raw19ChunkFace4,raw19ChunkFace5,raw19ChunkFace6] = [patchFaceFunction rawPatch19 rawPatch19_positive [0,1,2,3,4,5,6,7,8,9,10,11],patchFaceFunction rawPatch19 rawPatch19_positive [0,1,2,12,13,14,15,16,17,18,19,20],patchFaceFunction rawPatch19 rawPatch19_positive [0,1,21,22,23,24,25,7,8,9,10,11],patchFaceFunction rawPatch19 rawPatch19_positive [0,11,33,32,31,30,29,28,27,26,19,20],patchFaceFunction rawPatch19 rawPatch19_positive [1,2,3,4,5,6,7,25,24,23,22,21],patchFaceFunction rawPatch19 rawPatch19_positive [2,3,4,40,39,38,37,36,35,34,13,12],patchFaceFunction rawPatch19 rawPatch19_positive [4,5,6,47,46,45,44,43,42,41,39,40]]
  simp only [raw19_chunk_face0_eq,raw19_chunk_face1_eq,raw19_chunk_face2_eq,raw19_chunk_face3_eq,raw19_chunk_face4_eq,raw19_chunk_face5_eq,raw19_chunk_face6_eq]
  rfl

def raw19PooledWords : List (List ℕ) := [[0xfd835a4d40010831051af71b,0x3f31000108310518765c75e7e084b,0x3f3100010831051af6dc75e7e084b,0x3f3100010831051afb9e75c6da4d4,0x3f3100010831051afcde75c6da4d4,0x3f3100010831051afb9c75e7e084b,0x3f3100010831051afcdc75e7e084b,0xfd835a4d40010831051afcdb,0x3f31000108310518767a75c6da4d4,0x3f3100010831289e69648fa20928b,0xfd835a4d40010831051afb9b,0xfd83798e234c08310518767a,0x3f31000108310518723a3d04524d4,0x3f31000108310518767a3d04524d4,0xfd83798e234c08310518723a,0x3f3100010831051afbb475c6da4d4],[0x3f3100010831051afcf475c6da4d4,0xfd83481c6bf3d1e7e084b289,0x3f3100010831289e69648dc6da4d4,0xfd83df8212c00420c4146bee75e,0xfd83df8212c00420c4146bf375e,0x3f3100010831289e695c75e7e084b,0xfd835f8212c004230d8a391e,0x3f70438d8b7,0x3f31000108310518767ae5e7e084b,0x3f3100010831289e6964e7a20928b,0xfd835a4d40010831289e695b,0x3f3100010831289e69648de7e084b,0xfd835f8212c004230d8a375e,0x3f31000108310518723ae5c6da4d4,0x3f31000108310518767ae5c6da4d4,0x3f3100010831289e9aabb2db9a4d4],[0xfd835a4d40010831051afbb4,0xfd83758e234c0831051afcf4,0xfd83df8212c00420c4a279a575e,0x3f31000108310518723ae504524d4,0x3f31000108310518767ae504524d4,0x3f31000108c34e3d047a64720928b,0x3f31000108c3628e4e7a64720928b,0xfd83503ce34c08310518767a,0x3f3100010831289e69648f66da4d4,0x3f3100015565d86471af75c6da4d4,0xfd835a4d40010831051afcf4,0x3f704dda4d2,0x3f3100010831289e696475c6da4d4,0x3f31000108c3628e46dc75e7e084b,0xfd835a4d40010831289e6976,0xfd8379e2234c08310518723a],[0xfd8379e2234c08310518767a,0x3f7044dad52,0x3f31000108310518723a8e46da4d4,0x3f31000108310518723ae784524d4,0x3f31000108310518723ae786da4d4,0x3f31000108310518767a8e46da4d4,0x3f31000108310518767ae784524d4,0x3f31000108310518767ae786da4d4,0xfd83758e234c0831051afbb4,0x3f3100010831051afbb43d04524d4,0x3f3100010831051afcf43d04524d4,0x3f3100010831289e695e75c6da4d4,0x3f3100010831289e6978e7a20928b,0x3f31000108c34e3d046f18720928b,0xfd834230d38f411baf185103,0xfd83524d40010831051afcd1],[0xfd835f8212c004230d8b775e,0xfd83df8212c00420c4146beed1e,0x3f31000108310518723a8e495a4d4,0x3f31000108310518723a8e4dda4d4,0x3f31000108310518723ae6495a4d4,0x3f31000108310518723ae78dd24d4,0x3f31000108310518723ae78dda4d4,0x3f31000108310518767a8e495a4d4,0x3f31000108310518767a8e4dda4d4,0x3f31000108310518767ae6495a4d4,0x3f31000108310518767ae78dd24d4,0x3f31000108310518767ae78dda4d4,0x3f3100010831051afbb4d5c6da4d4,0x3f3100010831051afcf4d5c6da4d4,0x3f31000108c3628f4baf18720928b,0x3f31000108c3628f4cef18720928b],[0x3f3100015565d86471afbb46da4d4,0x3f3100015565d86471afbb47e084b,0x3f3100015565d86471afcf46da4d4,0x3f3100015565d86471afcf47e084b,0x3f3100010831051876503f87e084b,0x3f31000108310518767a8e47e084b,0x3f31000108310518767ae787e084b,0x3f3100010831051afbb4d5e7e084b,0x3f3100010831051afcf4d5e7e084b,0x3f3100010831289e6964d5c6da4d4,0x3f3100010831289e6964d5e7e084b,0x3f3100010831289e6964ddc6da4d4,0x3f31000108c34e3d0baf18720928b,0x3f31000108c34e3d0cef18720928b,0x3f31000108c3628f8e7a64720928b,0x3f3100420c4a279a5923e99617595],[0xfd83524d40010831051afbb4,0xfd835b69350004230d8a391c,0xfd836084b0010831289e695f,0xfd83db6935000420c4146beed1c,0x3f7063ce362df6,0x3f3100010831051afbb4d504524d4,0x3f3100010831051afcf4d504524d4,0x3f3100010831289e9aabb2db924d4,0x3f31000108c34e3f8e7a64720928b,0x3f31000108c3628e47de75c6da4d4,0xfd83481c6bf375e7e084b289,0xfd834c3628e4ddb693500042,0xfd834c3628f9e8824a2c0042,0xfd83503ce34c0831051afbb4,0xfd83503ce34c0831051afcf4,0xfd83524d40010831051afcf4],[0xfd83db6935000420c41461d9e9c,0xfd83db6935000420c4146beed35,0xfd83db6935000420c4146bf3d1c,0x3f7063ce362df8,0x3f3100010831051876503f8de084b,0x3f31000108310518767a8e496084b,0x3f31000108310518767a8e4de084b,0x3f31000108310518767ae6496084b,0x3f31000108310518767ae78de084b,0x3f3100010831289e69648f67e084b,0x3f31000108c34ed5e76f18720928b,0x3f31000108c34ed74baf18720928b,0x3f31000108c34ed74cef18720928b,0x3f3100015565d86471afbb44524d4,0x3f3100015565d86471afcf44524d4,0x3f3100015565d867a6dc75e7e084b],[0x3f31000b28923ae6234e3d04524d4,0x3f3101051876503ce3628e49669e8,0x3f3534946b4,0xfd83410144da6dce99617595,0xfd834f41149369b71d8e234e,0xfd834f41149369b7358e234e,0xfd83504524da6dc76388d38f,0xfd835f8212c004230d8a3d9e,0xfd83793ce34c08310518723a,0xfd83793ce34c08310518767a,0xfd8379e0e34c08310518723a,0xfd8379e0e34c08310518767a,0xfd83db6935000420c41461d9eb9,0x3f7044dad92,0x3f7044dadd2,0x3f704d9a4d2],[0x3f7064936b5d91,0x3f706d9b6934b7,0x3f706db7693491,0x3f70a4506471af6da4d2,0x3f70a6dc6471af4524da,0x3f70adf8e7a20928b014,0x3f70ae8824a2e1825923,0x3f70ae8824a2e1825939,0x3f70ae8824a2e1837923,0x3f3100010831289e6964df66da4d4,0x3f31000108c34e3d0df8e7a20928b,0x3f31000108c3628fa6471afcda4d4,0x3f31000108c362d5c76f18720928b,0x3f31000108c362d5e76f18720928b,0x3f31000108c362d74baf18720928b,0x3f31000108c362d74cef18720928b],[0x3f3100831051afcda4d24503ce34c,0xfd834230d3b7d9e7e084b001,0xfd834230d8a3d9e7e084b001,0xfd834308c34ed9e773bc6144,0xfd83565d867ae5b693500055,0xfd835a6e5923e8824a2c0513,0xfd835b69350004230d8a3937,0xfd835d8e234c08310518765c,0xfd835e765923e8824a2e181f,0xfd835ed8e34c0831051afb9d,0xfd835f8212c004230d38fe37,0xfd835f8212c004230d3b7d9e,0xfd835f8212c004230d8a3937,0xfd83753ce34c0831051afbb4,0xfd83753ce34c0831051afcf4,0xfd8375d8e34c0831051af75e],[0xfd8375d8e34c0831051afbb4,0xfd8375d8e34c0831051afcf4,0xfd8375da234c0831051afbb4,0xfd83c81c6bf3d356da4d400b289,0xfd83d14935000420c4146beed35,0xfd83d14935000420c4146bf3d35,0xfd83df8212c00420c4146beed35,0xfd83df8212c00420c4146bf3d35,0xfd83df8212c00420c4a279a5d9e,0xfd83f86935000420c41461d9eb9,0x3f70434ede2,0x3f704362dce,0x3f706d9b6934b5,0x3f706e37693491,0x3f3100010831051afbadb2ba924d4,0x3f3100010831051afbb4d76dd24d4],[0x3f3100010831051afcf4d76dd24d4,0x3f3100010831289e6964dde7e084b,0x3f3100010831289e6976d5c6da4d4,0x3f3100010831289e6976d5e7e084b,0x3f3100010831289e9aabb2dbb4d54,0x3f31000108c34e3f67de75c6da4d4,0x3f31000108c34e3f6d5e75c6da4d4,0x3f31000108c34e3f8dde75c6da4d4,0x3f31000108c36275c6fa64720928b,0x3f31000108c3628e4df8e7a20928b,0x3f31000108c3628f6d5c75e7e084b,0x3f31000108c3628f6d5e75c6da4d4,0x3f3100015565d86471afbb4d524d4,0x3f3100015565d86471afcf4d524d4,0x3f3100015565d867ae4e3d04524d4,0x3f3100420c4a279a5e39e99617595],[0x3f31004230d8a3e39e881d9617595,0x3f31010518723ae4e3628e49669e8,0x3f3534946b8,0xfd834923ae78ddb6935002ca,0xfd834f41149369b71dda234e,0xfd834f41149369b7248e234e,0xfd834f41149369b735da234e,0xfd83504524da6dc77688d38f,0xfd83535002ca2481c6bee6da,0xfd8355040513491e7a6585d6,0xfd835a6dc923e8824a2c0513,0xfd835ada5923e8824a2c0513,0xfd835c8e234c0831051afb9d,0xfd835c8e234c0831051afcdd,0xfd835cda234c0831051afb9d,0xfd835cda234c0831051afcdd],[0xfd835d8e234c0831051afb9e,0xfd835d8e234c0831051afcdc,0xfd835d8e234c0831051afcde,0xfd835dda234c0831051afb9e,0xfd835dda234c0831051afcdc,0xfd835dda234c0831051afcde,0xfd835e8e234c0831051afb9d,0xfd835e8e234c0831051afcdd,0xfd835e9238b9e8824a2e181f,0xfd835eda234c0831051afb9d,0xfd835eda5923e8824a2e181f,0xfd835f8212c004230d8b7d9e,0xfd835f8212ca2481c6bee75e,0xfd8366964d9d71bbc6144a27,0xfd8366964db569bbc6144a27,0xfd8366964db571bbc6144a27],[0xfd83679a591e75cbaf185128,0xfd83679a59366dcbaf185128,0xfd83679a593675cbaf185128,0xfd83758e234c0831051af75c,0xfd83758e234c0831051af75e,0xfd8375da234c0831051af75c,0xfd8375da234c0831051af75e,0xfd83d14935000420c41461d9eb9,0xfd83d7619eb9e376da4d4001556,0xfd83f66935000420c4146beed35,0xfd845e7e084b00108310518767ae5d,0xfd845e7e084b00108310518767ae78,0xfd845e7e084b0010831051afbb4d5d,0xfd845e7e084b0010831051afcf4d5d,0x3f7044d2d9a,0x3f7064936b6dd1],[0x3f7064da6f6dd2,0x3f7064da6f8dd2,0x3f706d5b6934b6,0x3f706e1b6934b7,0x3f7083ce362df6d50,0x3f7084524dad76dd0,0x3f708d5c6da4d2df6,0x3f708df66da4d2478,0x3f708e39e8824a2e1,0x3f70adf8e7a20928b860,0x3f3100010831051afbadb2ba9a4d4,0x3f3100010831051afbb48e46da4d4,0x3f3100010831051afbb48e495a4d4,0x3f3100010831051afbb48e4dda4d4,0x3f3100010831051afbb4d6495a4d4,0x3f3100010831051afbb4d764524d4],[0x3f3100010831051afbb4d766da4d4,0x3f3100010831051afbb4d76dda4d4,0x3f3100010831051afcf48e46da4d4,0x3f3100010831051afcf48e495a4d4,0x3f3100010831051afcf48e4dda4d4,0x3f3100010831051afcf4d6495a4d4,0x3f3100010831051afcf4d764524d4,0x3f3100010831051afcf4d766da4d4,0x3f3100010831051afcf4d76dda4d4,0x3f3100010831289e6964df67e084b,0x3f3100010831289e6964df6d524d4,0x3f3100010831289e9a9c75e7e084b,0x3f3100010831289e9ab83d04524d4,0x3f3100010831289e9ab8e7a20928b,0x3f31000108c34e3d0478df67e084b,0x3f31000108c34e3f8df6d5c6da4d4],[0x3f31000108c34e3f8df6d5e7e084b,0x3f31000108c34edf67de75c6da4d4,0x3f31000108c34edf6d5c75e7e084b,0x3f31000108c34edf6d5e75c6da4d4,0x3f31000108c3628e4df6d5c6da4d4,0x3f31000108c3628e4df6d5e7e084b,0x3f31000108c362df66dc75e7e084b,0x3f31000108c362df67de75c6da4d4,0x3f31000108c362df6d5c75e7e084b,0x3f31000108c362df6d5e75c6da4d4,0x3f3100015565d86471afbb4d5a4d4,0x3f3100015565d86471afcf4d5a4d4,0x3f3100015565d867ae78dd04524d4,0x3f3100015565d867ae78ddc6da4d4,0x3f3100015565d867ae78df64524d4,0x3f3100015565d867ae78df66da4d4],[0x3f3100420c4a27a6ae11419617595,0x3f3100420c4a27a6ae39e99617595,0x3f31004230d38f4114b9e99617595,0x3f3100831051afbb4d76df83ce34c,0x3f3100831051afcf4d76df83ce34c,0x3f3101c824a2e181f79d71b6b9e99,0x3f3108e49669e9aabb2dbafcf4d76,0x3f3200010831051afbb4d648e2e7a64720928b8607de75c6da4d4,0x3f3200010831051afbb4d768e2e7a64720928b8607de75c6da4d4,0x3f3200010831051afbb4d76df8e7a64720928b8607de75c6da4d4,0x3f3200010831051afcf4d648e2e7a64720928b8607de75c6da4d4,0x3f3200010831051afcf4d76df8e7a64720928b8607de75c6da4d4,0x3f3200010831289e9aabb2dbaf18767ae78dd44da6dc75e7e084b,0x3f32000108c34e3d0476df8e7a2071851289e9aabb2dbafcd24d4,0x3f3200015565d86471851289e9aabb2dbafcf4d76df8e7a20928b,0x3f3200015565d86471afbb4d76df8e7a20928b8607de75c6da4d4],[0xfd834230d8b7d9e7e084b001,0xfd834308c362d9e773bc6144,0xfd83441461d9e9b7249669e8,0xfd83481d9eb9e1e7e084b289,0xfd8348ea38b7d9e7e084b289,0xfd8348ea3925d9e7e084b289,0xfd8348ea3937d9e7e084b289,0xfd8348eb98a3d9e7e084b289,0xfd8348eb98e2d9e7e084b289,0xfd8348eb98e4d9e7e084b289,0xfd8348eb9925d9e7e084b289,0xfd8348eb9e37d9e7e084b289,0xfd834a2c051369b738e7a209,0xfd834c3628e4e1b693500042,0xfd835140fe37d9e75c6da4d2,0xfd83524d40010831289e9a91],[0xfd835349140fe881c6bdc6da,0xfd83535002ca2481c6bdc6da,0xfd83565d867a411493500055,0xfd835a4d40010831289e9a9b,0xfd835a6e5939e8824a2c0513,0xfd835a6f7923e8824a2c0513,0xfd835de2234c08310518765c,0xfd835e7638b9e8824a2e181f,0xfd835e763939e8824a2e181f,0xfd835e765939e8824a2e181f,0xfd835e7778a3e8824a2e181f,0xfd835e777923e8824a2e181f,0xfd83689e6964d9e773bc6144,0xfd83df8212c00420c4a27a6a75e,0xfd83f66935000420c4146bf3d35,0xfd845e7e084b0010831051afbb4d76],[0xfd845e7e084b0010831051afcf4d76,0x3f7064936b7e11,0x3f7064da6f7d92,0x3f7066934b6ddb,0x3f706df6693491,0x3f70824a2e1e39e88,0x3f70849369bdb7e11,0x3f70849369be37d91,0x3f708db56da4d2477,0x3f708ddc6da4d2d76,0x3f708df86da4d2476,0x3f708eb9e212ca248,0x3f70a24a2e1837e39e88,0x3f70adb571b693491e37,0x3f70aeb9e378212ca248]]
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19SixStage : HybridStage 48 := ⟨raw19EdgeValues,raw19ChunkTargets,raw19PooledWords,raw19ChunkPrune,9⟩
def raw19SixContext0 : PatternContext 48 := ⟨raw19SixStage,raw19ChunkSupport0,raw19ChunkRefFace0,raw19ChunkPlan1,packedAssignment 0xfffffffffffffef187⟩
def raw19SixContext1 : PatternContext 48 := ⟨raw19SixStage,raw19ChunkSupport1,raw19ChunkRefFace1,raw19ChunkPlan2,packedAssignment 0xfffffffffffffef187⟩
def raw19SixContext2 : PatternContext 48 := ⟨raw19SixStage,raw19ChunkSupport2,raw19ChunkRefFace2,raw19ChunkPlan3,packedAssignment 0xfffffffffffffef187⟩
def raw19SixContext3 : PatternContext 48 := ⟨raw19SixStage,raw19ChunkSupport3,raw19ChunkRefFace3,raw19ChunkPlan4,packedAssignment 0x67fffffffffffef187⟩
def raw19SixContext3397 : PatternContext 48 := ⟨raw19SixStage,raw19ChunkSupport1,raw19ChunkRefFace1,raw19ChunkPlan2,packedAssignment 0x23fffffffffffef187⟩
def raw19SixContext3398 : PatternContext 48 := ⟨raw19SixStage,raw19ChunkSupport2,raw19ChunkRefFace2,raw19ChunkPlan3,packedAssignment 0x23fffffffffffef187⟩
def raw19SixContext3399 : PatternContext 48 := ⟨raw19SixStage,raw19ChunkSupport3,raw19ChunkRefFace3,raw19ChunkPlan4,packedAssignment 0x23fffffffffffef187⟩
def raw19SixJobs0 : List ℕ := [0x1fe]
def raw19SixJobs1 : List ℕ := [0x2d2bc5e0c462318d0f47a3d28bc,0x6a372411c924b190a,0x251280804062083d1ccb,0x251280804060c83d1d0d,0xb3da9249249248b85d214b,0x81c051c2b470ac944a214c,0x20100804100804020301832190b85d394e,0x2010080410080b85cb85d294f,0xb1d89fc8f7f23c7c3f2151,0x1f0fc7c3f1152,0x7c3f0954,0x7c3f0955]
def raw19SixJobs2 : List ℕ := [0x1a8d46e37241208e4724924964b3157,0xcf3c0958,0xcf2e095a,0xcf2c095b,0x723a098d,0x6c36098e,0x2010080410080b85c723a2990,0x2011c8e8723a1991,0xda6e0993,0xda6e0994,0xda6e0996,0x1168b0997,0x80c0c562b158ac944a2199,0x3e9f8fa7e119a,0xfa7e099c,0xd068099d,0x30290c06f119f,0xc06f09a2,0xc06f09a3,0xfa81048211a5,0x128944a0da8,0xd86c360da9,0x1a0d0680dcf,0x9048240dd0,0x804f47a3d9f0f67c21d2,0x15aae09d5]
def raw19SixJobs3 : List ℕ := [0x15aae09d6,0x1168b09d8,0x6c3609db,0xca6609dc,0xca6609de,0xca6609df,0x168b509e1,0x168b509e4,0x1128909e5,0x6633598cd11e7,0xc46c360dea,0xc448240deb,0x501c402a11f0,0x501c402a11f1,0x624d5a4d211f6,0x1893209f7,0x50300c08020100800000da74249c2713d3c9f4611,0xd068341a0d068340000068341a0d068341a0d4612,0x2a54600002bd60b11e17,0x2a54600002bd60b11e18,0x48241209048241a1d]
def raw19SixJobs4 : List ℕ := [0x604128944a251a1e,0x60462b199cce1a20,0x1eed90a23,0x112890a26,0x21f160a29,0x24048240e2c,0x2401a0d0e2d,0x11a8f46c09eed91a32,0x11a8f46c084e271a33,0x2814a552b1238,0x128944a251239,0xd068341a0d068341aab508341a0d06835760d0005c000d0b8342e0d0b85c1a0d765f]
def raw19SixJobs5 : List ℕ := [0x1e102894c0a060281956a10181006044985d27210bc8c2f220b85d02816a60,0x4e111389c4e6a1389c00001389c4e273a65,0xc0825128944a251e6b,0x68360a0d068341a0d226e,0x3fec8ffb453c4f521e74,0xac568e15c012291832f97ec02e7a,0xac568e15c012291832f97ec02e7b]
def raw19SixJobs6 : List ℕ := [0x542a150a8542a03c20aa089d0e8c7638140c05032a95413a71d0e8030200c089339a4c5273901ce3e7339c726734a6ad,0x2f57b615ed9a0e03024785307b6cc102813ebc]
def raw19SixJobs7 : List ℕ := [0x2ef]
def raw19SixJobs8 : List ℕ := [0x17cbe5f2fac81626134e26c0b0597cbe26130984c5e2f0e0423010b3d9f379d178bc4e279389e4e27cc6733b9c00,0x4a248f51332816c261098bcf318164b2590904824294cb0,0x49932281402c5226168b45a292cfe,0x4a64af61332c16c361898bcf418168b45a0d86c36294cbf]
def raw19SixJobs9 : List ℕ := [0x49e32793c82c5226349a4d2292d01,0x38b6,0xb85c001504,0x4cc5,0x3907,0x80402013b804020100804022cbc,0x804d601009de020100804854280804020100804024ccb]
def raw19SixJobs10 : List ℕ := [0x1009a802013b40402010090884010080402410d,0x1810060471b94060401810160b018100604018100604703886030018100604018100604813f,0x181006040181006040582c06040181006044140,0x60401810060401810160b0181006040181006040181006045942,0x3b1d8ea753b9dcf0782143]
def raw19SixJobs11 : List ℕ := [0x985026146f37c261409850160b0985026146e37460300985026140985026147145,0x26140582c341a0d06826142946,0x75d00266a74d050ea243a88175c5c1a9706a7339c60300b0582c160b058266a7148,0x158ac0582cc4623118826142949]
def raw19SixJobs12 : List ℕ := [0xa06028180a0602819e20b028180a06028180a06028180a06594b,0x241208e4724924964b214c,0x28180a066bb900a0602819e40b028180a06028180a06433850c30028180a06028180a06814e,0x28180a06028180a067802c0a06028180a06414f,0x14070501c5c2e170b814072951]
def raw19SixJobs13 : List ℕ := [0x501c14070501c14070501c14070501c14070501c14070501c14070501c14077154,0x14070501c14070501c14070501c14070501c14074955,0x3e9b4ca645028140a0160b0fa6c3e260f8b43e2d0f8b43f2f595a,0xfa6cb65b0904824120582c2a150a8543f2d415b]
def raw19SixJobs14 : List ℕ := [0x2894d82c10d86c361b0582c763b1d8eca2534181,0xa253160b0a2531982,0x3b1d8ea753b9dcf0782184,0x80112084416110e04438110584444111104482114987,0x2084482111188,0x1581105844c411310448211298a,0x78401e10078401e100582c1e10078401e10418d,0x1a8d46e37118e]
def raw19SixJobs15 : List ℕ := [0x78401e10078401e100582c1e10078401e104190,0x2a954ac561191,0x14c6b0582c341a0d068c6f82993,0x172b90994,0x8040319c8160b0e070381c0582c442211088c6724996,0xb05a86721197,0x241208e4724924964b2199,0x28148b65b0904824120582c2a150a854a052419c,0xa052160b0a052199d,0x406b100a8402a100a840f829a2]
def raw19SixJobs16 : List ℕ := [0x100a8402a11a3,0x2a954ac5611c3,0x301809c4,0x5b2dd6cb711c9,0x16cb709ca,0xae582b960ae5819cf,0x3c1e09d0,0x2a954ac5611d2,0x30985f8fd11d5,0x1488c09d6,0xb059f6fb11d8,0x1a8d46e3711db,0x984d09dc,0x984d26134984d19de,0x301809df,0x172b309e1,0x38b54e2b311e4,0xe2b309e5,0x1a8d46e3711ea,0x3c1e09eb,0xc06030181211,0x402010081212,0xb05abf601217,0xb058e0831218,0x3c1e0f0783c1e1a1d,0x582c64320fe7f1a1e]
def raw19SixJobs17 : List ℕ := [0x30180c06030181a20,0x46291188c1223,0x30985f4fa1226,0x85c4a21171229,0xf0783c1e122c,0x40201008122d,0x1f35e0a32,0x1f2830a33,0x8040e04208040201008040201008040201008465f,0x1008e042010080402010080402010080402014660,0x703838108e04222110703822111c0e0402057506704e65]
def raw19SixJobs18 : List ℕ := [0x120950842150a84824150a96cb64e27c6cfe7f466b,0x8040e04208040201008040201008040201008466e,0xe0421a0d06834a635d4d06702e74,0x10e8ac32270d8a42a2318267a,0x1008040201008040201267b,0xb253804020100a9d4e01008040201008e0435610804020100804020100804020100804020186ad]
def raw19SixJobs19 : List ℕ := [0x4020100804020100d3442010080402010080402010080402015ebc]
def raw19SixJobs20 : List ℕ := [0x5e0c4623104824323d20bc,0x6434219088846190a,0x2083d08cb,0xc83d090d,0xb85d094b,0x8a45094c,0x32190b85d114e,0x5d85cb85d114f,0x7c3f0951,0x7c3f0954,0x7c3f0955,0x190c868342190c8442221108c463157,0x12a950958,0xcf3d095a,0xce9a095b,0x723a098d,0x6633098e,0xb85c723a1190,0x1c8e8723a1191,0xda6e0993,0xda6e0996,0x1148a0997,0x8a450999,0x1349a099c,0xfa7e099d,0xc06f09a2,0xc06f09a3,0x4aa55048211a5,0x1148a450da8,0xcc66330da9,0x1e8f67c0dcf]
def raw19SixJobs21 : List ℕ := [0x8c46230dd0,0x127a04824f67c19d2,0x15aae09d5,0x1148a09d8,0x663309db,0xca6609de,0xca6609df,0x168b509e4,0x1108809e5,0xc466330dea,0xc446230deb,0x50300c08020100aa2000da74249c2713d3c9f4611,0xc06030180c06030015006030180c06030180c4612,0x2a54600002bd60b11e17,0x46231188c46231a1d,0x60462b19a2d11a20,0x110880a26,0x24046230e2c,0x240180c0e2d]
def raw19SixJobs22 : List ℕ := [0xc06030180c0603018ab50830180c06031760c002e8000c5d031740c0b85c180c765f,0x60320a0c06030180c226e]
def raw19SixJobs23 : List ℕ := [0x24120904ac81c190ca01000e0702412190c864329e4f8e0422f108f0788040341a03c1e325924e27c767f3e9c00,0x2412f50cb281c090c86538f317964b2590904824294cb0,0x2412281403812191e0b45a292cfe,0x2412f60cb2c1c090c8653af417968b45a0d86c36294cbf]
def raw19SixJobs24 : List ℕ := [0x2412793c83812191e1a4d2292d01,0x38b6,0x36c5c001504,0x4cc5,0x750000000003a000003907,0x80402013b804020100804022cbc,0x804d601009de020100804854280804020100804024ccb]
def raw19SixJobs25 : List ℕ := [0x1009a802013b40402010090884010080402410d,0x1810060471b940604018101c0e018100604018100604703885e2f018100604018100604813f,0x181006040181006043603806040181006044140,0x604018100604018101c0e0181006040181006040181006045942,0x4c2612c964ba5ed9092143]
def raw19SixJobs26 : List ℕ := [0x985026146f37c2614098501c0e7605026146e3745e2f09851d8140985026147145,0x2aa143603834a5aa06826142946,0x75d10274674d210ea243d1c1d4975515714a7339c5e2f0b059d0160b058274b7148,0xa06028180a0602819e20e028180a06028180a06028180a06594b,0x2190c8442221108c46214c]
def raw19SixJobs27 : List ℕ := [0x28180a066bb900a0602819e40e028180a06028180a06433850c2f028180a06028180a06814e,0x28180a06028180a06780380a06028180a06414f,0x14070501db62e170b814072951,0x501c14070501c14070501c14076c01c14070501c14070501db0070501c14077154]
def raw19SixJobs28 : List ℕ := [0x2b407ad81cd807ac01eae073601c14a8ac81c14074955,0x1209048245028140a01c0e0482432191e0f03e2d0f8b43ea0595a,0x48241209090482412360382a150a8543ea0415b,0x482412090d86c361b07038763b1d8eca2534181,0x1209160b0a2531982,0x4c2612c964ba5e136e2184,0x2cb080985]
def raw19SixJobs29 : List ℕ := [0x8011208441c110e04438110704550111104482114987,0x6d04482111188,0x78401e10078401e10070381e10078401e10418d,0x190c86834118e,0x78401e10078401e10070381e10078401e104190,0x14c6b070394a1a0d068c6d32993,0x8040319c81c0e0e070381c07039502211088c6724996,0x2190c8442221108c462199]
def raw19SixJobs30 : List ℕ := [0x48241209090482412070382a150a854a052419c,0x1209160b0a052199d,0x406b100a94a2a100a840d329a2,0x6d0a8402a11a3,0x2116b09c6,0xae582b960ae5819cf,0x3a1d09d0,0x30985f8fd11d5,0x190c8683411db,0x984d26134984d19de,0x38b54e34c11e4,0x190c8683411ea,0x3a1d09eb,0x3a1d0e8743a1d1a1d,0xe8743a1d122c]
def raw19ChunkNode3399 : AssignmentTree 48 := raw19SixContext3399.node ((((raw19SixJobs23.map raw19SixContext3399.tree)++(raw19SixJobs24.map raw19SixContext3399.tree))++((raw19SixJobs25.map raw19SixContext3399.tree)++(raw19SixJobs26.map raw19SixContext3399.tree)))++(((raw19SixJobs27.map raw19SixContext3399.tree)++(raw19SixJobs28.map raw19SixContext3399.tree))++((raw19SixJobs29.map raw19SixContext3399.tree)++(raw19SixJobs30.map raw19SixContext3399.tree))))
def raw19ChunkNode3398 : AssignmentTree 48 := raw19SixContext3398.node [raw19ChunkNode3399]
def raw19ChunkNode3397 : AssignmentTree 48 := raw19SixContext3397.node (([raw19ChunkNode3398]++(raw19SixJobs20.map raw19SixContext3397.tree))++((raw19SixJobs21.map raw19SixContext3397.tree)++(raw19SixJobs22.map raw19SixContext3397.tree)))
def raw19ChunkNode3 : AssignmentTree 48 := raw19SixContext3.node ((((raw19SixJobs8.map raw19SixContext3.tree)++((raw19SixJobs9.map raw19SixContext3.tree)++(raw19SixJobs10.map raw19SixContext3.tree)))++((raw19SixJobs11.map raw19SixContext3.tree)++((raw19SixJobs12.map raw19SixContext3.tree)++(raw19SixJobs13.map raw19SixContext3.tree))))++(((raw19SixJobs14.map raw19SixContext3.tree)++((raw19SixJobs15.map raw19SixContext3.tree)++(raw19SixJobs16.map raw19SixContext3.tree)))++((raw19SixJobs17.map raw19SixContext3.tree)++((raw19SixJobs18.map raw19SixContext3.tree)++(raw19SixJobs19.map raw19SixContext3.tree)))))
def raw19ChunkNode2 : AssignmentTree 48 := raw19SixContext2.node ([raw19ChunkNode3]++(raw19SixJobs7.map raw19SixContext2.tree))
def raw19ChunkNode1 : AssignmentTree 48 := raw19SixContext1.node (([raw19ChunkNode2]++((raw19SixJobs1.map raw19SixContext1.tree)++(raw19SixJobs2.map raw19SixContext1.tree)))++(((raw19SixJobs3.map raw19SixContext1.tree)++(raw19SixJobs4.map raw19SixContext1.tree))++((raw19SixJobs5.map raw19SixContext1.tree)++(raw19SixJobs6.map raw19SixContext1.tree))))
def raw19ChunkNode0 : AssignmentTree 48 := raw19SixContext0.node ([raw19ChunkNode1]++([raw19ChunkNode3397]++(raw19SixJobs0.map raw19SixContext0.tree)))
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw19_chunk_root_eq : raw19ChunkNode0.assignment=raw19ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw19_chunk_children_0 : raw19SixContext0.c raw19ChunkNode0.children=true := by decide +kernel
theorem raw19_chunk_children_1 : raw19SixContext1.c raw19ChunkNode1.children=true := by decide +kernel
theorem raw19_chunk_children_2 : raw19SixContext2.c raw19ChunkNode2.children=true := by decide +kernel
theorem raw19_chunk_children_3 : raw19SixContext3.c raw19ChunkNode3.children=true := by decide +kernel
theorem raw19_chunk_children_3397 : raw19SixContext3397.c raw19ChunkNode3397.children=true := by decide +kernel
theorem raw19_chunk_children_3398 : raw19SixContext3398.c raw19ChunkNode3398.children=true := by decide +kernel
theorem raw19_chunk_children_3399 : raw19SixContext3399.c raw19ChunkNode3399.children=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw19_six_checked_0 : raw19SixContext0.check raw19SixJobs0=true := by decide +kernel
theorem raw19_six_checked_1 : raw19SixContext1.check raw19SixJobs1=true := by decide +kernel
theorem raw19_six_checked_2 : raw19SixContext1.check raw19SixJobs2=true := by decide +kernel
theorem raw19_six_checked_3 : raw19SixContext1.check raw19SixJobs3=true := by decide +kernel
theorem raw19_six_checked_4 : raw19SixContext1.check raw19SixJobs4=true := by decide +kernel
theorem raw19_six_checked_5 : raw19SixContext1.check raw19SixJobs5=true := by decide +kernel
theorem raw19_six_checked_6 : raw19SixContext1.check raw19SixJobs6=true := by decide +kernel
theorem raw19_six_checked_7 : raw19SixContext2.check raw19SixJobs7=true := by decide +kernel
theorem raw19_six_checked_8 : raw19SixContext3.check raw19SixJobs8=true := by decide +kernel
theorem raw19_six_checked_9 : raw19SixContext3.check raw19SixJobs9=true := by decide +kernel
theorem raw19_six_checked_10 : raw19SixContext3.check raw19SixJobs10=true := by decide +kernel
theorem raw19_six_checked_11 : raw19SixContext3.check raw19SixJobs11=true := by decide +kernel
theorem raw19_six_checked_12 : raw19SixContext3.check raw19SixJobs12=true := by decide +kernel
theorem raw19_six_checked_13 : raw19SixContext3.check raw19SixJobs13=true := by decide +kernel
theorem raw19_six_checked_14 : raw19SixContext3.check raw19SixJobs14=true := by decide +kernel
theorem raw19_six_checked_15 : raw19SixContext3.check raw19SixJobs15=true := by decide +kernel
theorem raw19_six_checked_16 : raw19SixContext3.check raw19SixJobs16=true := by decide +kernel
theorem raw19_six_checked_17 : raw19SixContext3.check raw19SixJobs17=true := by decide +kernel
theorem raw19_six_checked_18 : raw19SixContext3.check raw19SixJobs18=true := by decide +kernel
theorem raw19_six_checked_19 : raw19SixContext3.check raw19SixJobs19=true := by decide +kernel
theorem raw19_six_checked_20 : raw19SixContext3397.check raw19SixJobs20=true := by decide +kernel
theorem raw19_six_checked_21 : raw19SixContext3397.check raw19SixJobs21=true := by decide +kernel
theorem raw19_six_checked_22 : raw19SixContext3397.check raw19SixJobs22=true := by decide +kernel
theorem raw19_six_checked_23 : raw19SixContext3399.check raw19SixJobs23=true := by decide +kernel
theorem raw19_six_checked_24 : raw19SixContext3399.check raw19SixJobs24=true := by decide +kernel
theorem raw19_six_checked_25 : raw19SixContext3399.check raw19SixJobs25=true := by decide +kernel
theorem raw19_six_checked_26 : raw19SixContext3399.check raw19SixJobs26=true := by decide +kernel
theorem raw19_six_checked_27 : raw19SixContext3399.check raw19SixJobs27=true := by decide +kernel
theorem raw19_six_checked_28 : raw19SixContext3399.check raw19SixJobs28=true := by decide +kernel
theorem raw19_six_checked_29 : raw19SixContext3399.check raw19SixJobs29=true := by decide +kernel
theorem raw19_six_checked_30 : raw19SixContext3399.check raw19SixJobs30=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw19_chunk_evidence_3399 : raw19SixContext3399.E raw19ChunkNode3399 :=
  PatternContext.step (ctx:=raw19SixContext3399) raw19_chunk_children_3399 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_23) (PatternContext.evidence raw19_six_checked_24)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_25) (PatternContext.evidence raw19_six_checked_26))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_27) (PatternContext.evidence raw19_six_checked_28)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_29) (PatternContext.evidence raw19_six_checked_30))))
theorem raw19_chunk_evidence_3398 : raw19SixContext3398.E raw19ChunkNode3398 :=
  PatternContext.step (ctx:=raw19SixContext3398) raw19_chunk_children_3398 (refinementEvidence_singleton raw19_chunk_evidence_3399)
theorem raw19_chunk_evidence_3397 : raw19SixContext3397.E raw19ChunkNode3397 :=
  PatternContext.step (ctx:=raw19SixContext3397) raw19_chunk_children_3397 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3398) (PatternContext.evidence raw19_six_checked_20)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_21) (PatternContext.evidence raw19_six_checked_22)))
theorem raw19_chunk_evidence_3 : raw19SixContext3.E raw19ChunkNode3 :=
  PatternContext.step (ctx:=raw19SixContext3) raw19_chunk_children_3 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_8) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_9) (PatternContext.evidence raw19_six_checked_10))) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_11) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_12) (PatternContext.evidence raw19_six_checked_13)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_14) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_15) (PatternContext.evidence raw19_six_checked_16))) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_17) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_18) (PatternContext.evidence raw19_six_checked_19)))))
theorem raw19_chunk_evidence_2 : raw19SixContext2.E raw19ChunkNode2 :=
  PatternContext.step (ctx:=raw19SixContext2) raw19_chunk_children_2 (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3) (PatternContext.evidence raw19_six_checked_7))
theorem raw19_chunk_evidence_1 : raw19SixContext1.E raw19ChunkNode1 :=
  PatternContext.step (ctx:=raw19SixContext1) raw19_chunk_children_1 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_2) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_1) (PatternContext.evidence raw19_six_checked_2))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_3) (PatternContext.evidence raw19_six_checked_4)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_5) (PatternContext.evidence raw19_six_checked_6))))
theorem raw19_chunk_evidence_0 : raw19SixContext0.E raw19ChunkNode0 :=
  PatternContext.step (ctx:=raw19SixContext0) raw19_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3397) (PatternContext.evidence raw19_six_checked_0)))
theorem raw19_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch19.target.vertexCount rawPatch19.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw19ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune raw19ChunkSupport0 raw19ChunkPlan0 raw19ChunkNode0 := raw19_chunk_evidence_0
  rw [←raw19_edge_values] at hcert
  exact rawPatch_transition_of_arcEvidence avoid cover rawPatch19 rawPatch19_positive
    raw19FastOracle raw19CompactLengthOracle
    raw19_fast_oracle_valid raw19_compact_length_summary
    raw19ChunkTargets raw19ChunkSupport0 raw19ChunkPlan0 raw19ChunkNode0
    raw19_chunk_root_support raw19_chunk_root_eq raw19_chunk_plan_valid raw19_chunk_plan_faces hcert f

#print axioms raw19_chunked_transition
end FullTurnCertificate
