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
def raw19UniformArc24Stage : HybridStage 48 := ⟨raw19EdgeValues,raw19ChunkTargets,raw19PooledWords,raw19ChunkPrune,9⟩
def raw19UniformArc24Context0 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport0,raw19ChunkRefFace0,raw19ChunkPlan1,packedAssignment 0xfffffffffffffef187⟩
def raw19UniformArc24Context1 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport1,raw19ChunkRefFace1,raw19ChunkPlan2,packedAssignment 0xfffffffffffffef187⟩
def raw19UniformArc24Context2 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport2,raw19ChunkRefFace2,raw19ChunkPlan3,packedAssignment 0xfffffffffffffef187⟩
def raw19UniformArc24Context3 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport3,raw19ChunkRefFace3,raw19ChunkPlan4,packedAssignment 0x67fffffffffffef187⟩
def raw19UniformArc24Context4 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport4,raw19ChunkRefFace4,raw19ChunkPlan5,packedAssignment 0x67fffffffffffef187⟩
def raw19UniformArc24Context5 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport5,raw19ChunkRefFace5,raw19ChunkPlan6,packedAssignment 0x67fffffffffffef187⟩
def raw19UniformArc24Context402 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport4,raw19ChunkRefFace4,raw19ChunkPlan5,packedAssignment 0x67fffffff75efef187⟩
def raw19UniformArc24Context403 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport5,raw19ChunkRefFace5,raw19ChunkPlan6,packedAssignment 0x67fffffff75efef187⟩
def raw19UniformArc24Context527 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport4,raw19ChunkRefFace4,raw19ChunkPlan5,packedAssignment 0x67fffffff71dfef187⟩
def raw19UniformArc24Context528 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport5,raw19ChunkRefFace5,raw19ChunkPlan6,packedAssignment 0x67fffffff71dfef187⟩
def raw19UniformArc24Context588 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport4,raw19ChunkRefFace4,raw19ChunkPlan5,packedAssignment 0x67fffffff79dfef187⟩
def raw19UniformArc24Context589 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport5,raw19ChunkRefFace5,raw19ChunkPlan6,packedAssignment 0x67fffffff79dfef187⟩
def raw19UniformArc24Context698 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport4,raw19ChunkRefFace4,raw19ChunkPlan5,packedAssignment 0x67fffffff75cfef187⟩
def raw19UniformArc24Context699 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport5,raw19ChunkRefFace5,raw19ChunkPlan6,packedAssignment 0x67fffffff75cfef187⟩
def raw19UniformArc24Context791 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport4,raw19ChunkRefFace4,raw19ChunkPlan5,packedAssignment 0x67fffffff71bfef187⟩
def raw19UniformArc24Context792 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport5,raw19ChunkRefFace5,raw19ChunkPlan6,packedAssignment 0x67fffffff71bfef187⟩
def raw19UniformArc24Context1665 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport4,raw19ChunkRefFace4,raw19ChunkPlan5,packedAssignment 0x65c77ffffffffef187⟩
def raw19UniformArc24Context1666 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport5,raw19ChunkRefFace5,raw19ChunkPlan6,packedAssignment 0x65c77ffffffffef187⟩
def raw19UniformArc24Context2922 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport2,raw19ChunkRefFace2,raw19ChunkPlan3,packedAssignment 0xfff3cefffffffef187⟩
def raw19UniformArc24Context2923 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport3,raw19ChunkRefFace3,raw19ChunkPlan4,packedAssignment 0x67f3cefffffffef187⟩
def raw19UniformArc24Context3003 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport2,raw19ChunkRefFace2,raw19ChunkPlan3,packedAssignment 0xfd03cefffffffef187⟩
def raw19UniformArc24Context3004 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport3,raw19ChunkRefFace3,raw19ChunkPlan4,packedAssignment 0x6503cefffffffef187⟩
def raw19UniformArc24Context3246 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport2,raw19ChunkRefFace2,raw19ChunkPlan3,packedAssignment 0xfd03fffffffffef187⟩
def raw19UniformArc24Context3247 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport3,raw19ChunkRefFace3,raw19ChunkPlan4,packedAssignment 0x6503fffffffffef187⟩
def raw19UniformArc24Context3397 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport1,raw19ChunkRefFace1,raw19ChunkPlan2,packedAssignment 0x23fffffffffffef187⟩
def raw19UniformArc24Context3398 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport2,raw19ChunkRefFace2,raw19ChunkPlan3,packedAssignment 0x23fffffffffffef187⟩
def raw19UniformArc24Context3399 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport3,raw19ChunkRefFace3,raw19ChunkPlan4,packedAssignment 0x23fffffffffffef187⟩
def raw19UniformArc24Context3400 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport4,raw19ChunkRefFace4,raw19ChunkPlan5,packedAssignment 0x23fffffffffffef187⟩
def raw19UniformArc24Context3401 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport5,raw19ChunkRefFace5,raw19ChunkPlan6,packedAssignment 0x23fffffffffffef187⟩
def raw19UniformArc24Context3798 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport4,raw19ChunkRefFace4,raw19ChunkPlan5,packedAssignment 0x23fffffff75efef187⟩
def raw19UniformArc24Context3799 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport5,raw19ChunkRefFace5,raw19ChunkPlan6,packedAssignment 0x23fffffff75efef187⟩
def raw19UniformArc24Context3923 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport4,raw19ChunkRefFace4,raw19ChunkPlan5,packedAssignment 0x23fffffff71dfef187⟩
def raw19UniformArc24Context3924 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport5,raw19ChunkRefFace5,raw19ChunkPlan6,packedAssignment 0x23fffffff71dfef187⟩
def raw19UniformArc24Context3984 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport4,raw19ChunkRefFace4,raw19ChunkPlan5,packedAssignment 0x23fffffff79dfef187⟩
def raw19UniformArc24Context3985 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport5,raw19ChunkRefFace5,raw19ChunkPlan6,packedAssignment 0x23fffffff79dfef187⟩
def raw19UniformArc24Context4077 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport4,raw19ChunkRefFace4,raw19ChunkPlan5,packedAssignment 0x23fffffff75cfef187⟩
def raw19UniformArc24Context4078 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport5,raw19ChunkRefFace5,raw19ChunkPlan6,packedAssignment 0x23fffffff75cfef187⟩
def raw19UniformArc24Context4170 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport4,raw19ChunkRefFace4,raw19ChunkPlan5,packedAssignment 0x23fffffff71bfef187⟩
def raw19UniformArc24Context4171 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport5,raw19ChunkRefFace5,raw19ChunkPlan6,packedAssignment 0x23fffffff71bfef187⟩
def raw19UniformArc24Context5249 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport2,raw19ChunkRefFace2,raw19ChunkPlan3,packedAssignment 0x23f3cefffffffef187⟩
def raw19UniformArc24Context5250 : PatternContext 48 := ⟨raw19UniformArc24Stage,raw19ChunkSupport3,raw19ChunkRefFace3,raw19ChunkPlan4,packedAssignment 0x23f3cefffffffef187⟩
def raw19UniformArc24Jobs0 : List ℕ := [0x1fe]
def raw19UniformArc24Jobs1 : List ℕ := [0x2d2bc5e0c462318d0f47a3d28bc,0x6a372411c924b190a,0x251280804062083d1ccb]
def raw19UniformArc24Jobs2 : List ℕ := [0x251280804060c83d1d0d,0xb3da9249249248b85d214b,0x81c051c2b470ac944a214c]
def raw19UniformArc24Jobs3 : List ℕ := [0x20100804100804020301832190b85d394e,0x2010080410080b85cb85d294f]
def raw19UniformArc24Jobs4 : List ℕ := [0xb1d89fc8f7f23c7c3f2151,0x1f0fc7c3f1152,0x7c3f0954,0x7c3f0955]
def raw19UniformArc24Jobs5 : List ℕ := [0x1a8d46e37241208e4724924964b3157,0xcf3c0958,0xcf2e095a,0xcf2c095b,0x723a098d,0x6c36098e]
def raw19UniformArc24Jobs6 : List ℕ := [0x2010080410080b85c723a2990,0x2011c8e8723a1991,0xda6e0993,0xda6e0994,0xda6e0996,0x1168b0997]
def raw19UniformArc24Jobs7 : List ℕ := [0x80c0c562b158ac944a2199,0x3e9f8fa7e119a,0xfa7e099c,0xd068099d,0x30290c06f119f,0xc06f09a2,0xc06f09a3]
def raw19UniformArc24Jobs8 : List ℕ := [0xfa81048211a5,0x128944a0da8,0xd86c360da9,0x1a0d0680dcf,0x9048240dd0,0x804f47a3d9f0f67c21d2]
def raw19UniformArc24Jobs9 : List ℕ := [0x15aae09d5,0x15aae09d6,0x1168b09d8,0x6c3609db,0xca6609dc,0xca6609de,0xca6609df,0x168b509e1,0x168b509e4,0x1128909e5,0x6633598cd11e7]
def raw19UniformArc24Jobs10 : List ℕ := [0xc46c360dea,0xc448240deb,0x501c402a11f0,0x501c402a11f1,0x624d5a4d211f6,0x1893209f7]
def raw19UniformArc24Jobs11 : List ℕ := [0x50300c08020100800000da74249c2713d3c9f4611]
def raw19UniformArc24Jobs12 : List ℕ := [0xd068341a0d068340000068341a0d068341a0d4612,0x2a54600002bd60b11e17]
def raw19UniformArc24Jobs13 : List ℕ := [0x2a54600002bd60b11e18,0x48241209048241a1d,0x604128944a251a1e]
def raw19UniformArc24Jobs14 : List ℕ := [0x60462b199cce1a20,0x1eed90a23,0x112890a26,0x21f160a29,0x24048240e2c,0x2401a0d0e2d,0x11a8f46c09eed91a32]
def raw19UniformArc24Jobs15 : List ℕ := [0x11a8f46c084e271a33,0x2814a552b1238,0x128944a251239]
def raw19UniformArc24Jobs16 : List ℕ := [0x4e111389c4e6a1389c00001389c4e273a65,0xc0825128944a251e6b]
def raw19UniformArc24Jobs17 : List ℕ := [0x68360a0d068341a0d226e,0x3fec8ffb453c4f521e74]
def raw19UniformArc24Jobs18 : List ℕ := [0xac568e15c012291832f97ec02e7a,0xac568e15c012291832f97ec02e7b]
def raw19UniformArc24Jobs19 : List ℕ := [0x2f57b615ed9a0e03024785307b6cc102813ebc]
def raw19UniformArc24Jobs20 : List ℕ := [0x2ef]
def raw19UniformArc24Jobs21 : List ℕ := [0x4a248f51332816c261098bcf318164b2590904824294cb0]
def raw19UniformArc24Jobs22 : List ℕ := [0x49932281402c5226168b45a292cfe]
def raw19UniformArc24Jobs23 : List ℕ := [0x4a64af61332c16c361898bcf418168b45a0d86c36294cbf]
def raw19UniformArc24Jobs24 : List ℕ := [0x49e32793c82c5226349a4d2292d01]
def raw19UniformArc24Jobs25 : List ℕ := [0x38b6,0xb85c001504]
def raw19UniformArc24Jobs26 : List ℕ := [0x4cc5]
def raw19UniformArc24Jobs27 : List ℕ := [0x3907]
def raw19UniformArc24Jobs28 : List ℕ := [0x80402013b804020100804022cbc]
def raw19UniformArc24Jobs29 : List ℕ := [0x804d601009de020100804854280804020100804024ccb]
def raw19UniformArc24Jobs30 : List ℕ := [0x1009a802013b40402010090884010080402410d]
def raw19UniformArc24Jobs31 : List ℕ := [0x181006040181006040582c06040181006044140]
def raw19UniformArc24Jobs32 : List ℕ := [0x60401810060401810160b0181006040181006040181006045942]
def raw19UniformArc24Jobs33 : List ℕ := [0x3b1d8ea753b9dcf0782143]
def raw19UniformArc24Jobs34 : List ℕ := [0x26140582c341a0d06826142946]
def raw19UniformArc24Jobs35 : List ℕ := [0x158ac0582cc4623118826142949]
def raw19UniformArc24Jobs36 : List ℕ := [0xa06028180a0602819e20b028180a06028180a06028180a06594b]
def raw19UniformArc24Jobs37 : List ℕ := [0x241208e4724924964b214c]
def raw19UniformArc24Jobs38 : List ℕ := [0x28180a06028180a067802c0a06028180a06414f]
def raw19UniformArc24Jobs39 : List ℕ := [0x14070501c5c2e170b814072951]
def raw19UniformArc24Jobs40 : List ℕ := [0x14070501c14070501c14070501c14070501c14074955]
def raw19UniformArc24Jobs41 : List ℕ := [0x3e9b4ca645028140a0160b0fa6c3e260f8b43e2d0f8b43f2f595a]
def raw19UniformArc24Jobs42 : List ℕ := [0xfa6cb65b0904824120582c2a150a8543f2d415b]
def raw19UniformArc24Jobs43 : List ℕ := [0x2894d82c10d86c361b0582c763b1d8eca2534181,0xa253160b0a2531982]
def raw19UniformArc24Jobs44 : List ℕ := [0x3b1d8ea753b9dcf0782184]
def raw19UniformArc24Jobs45 : List ℕ := [0x80112084416110e04438110584444111104482114987,0x2084482111188]
def raw19UniformArc24Jobs46 : List ℕ := [0x1581105844c411310448211298a]
def raw19UniformArc24Jobs47 : List ℕ := [0x78401e10078401e100582c1e10078401e10418d,0x1a8d46e37118e]
def raw19UniformArc24Jobs48 : List ℕ := [0x78401e10078401e100582c1e10078401e104190,0x2a954ac561191]
def raw19UniformArc24Jobs49 : List ℕ := [0x14c6b0582c341a0d068c6f82993,0x172b90994]
def raw19UniformArc24Jobs50 : List ℕ := [0x8040319c8160b0e070381c0582c442211088c6724996,0xb05a86721197]
def raw19UniformArc24Jobs51 : List ℕ := [0x241208e4724924964b2199,0x28148b65b0904824120582c2a150a854a052419c]
def raw19UniformArc24Jobs52 : List ℕ := [0xa052160b0a052199d,0x406b100a8402a100a840f829a2,0x100a8402a11a3,0x2a954ac5611c3]
def raw19UniformArc24Jobs53 : List ℕ := [0x301809c4,0x5b2dd6cb711c9,0x16cb709ca,0xae582b960ae5819cf,0x3c1e09d0,0x2a954ac5611d2,0x30985f8fd11d5]
def raw19UniformArc24Jobs54 : List ℕ := [0x1488c09d6,0xb059f6fb11d8,0x1a8d46e3711db,0x984d09dc,0x984d26134984d19de,0x301809df,0x172b309e1]
def raw19UniformArc24Jobs55 : List ℕ := [0x38b54e2b311e4,0xe2b309e5,0x1a8d46e3711ea,0x3c1e09eb,0xc06030181211,0x402010081212,0xb05abf601217]
def raw19UniformArc24Jobs56 : List ℕ := [0xb058e0831218,0x3c1e0f0783c1e1a1d,0x582c64320fe7f1a1e,0x30180c06030181a20]
def raw19UniformArc24Jobs57 : List ℕ := [0x46291188c1223,0x30985f4fa1226,0x85c4a21171229,0xf0783c1e122c,0x40201008122d,0x1f35e0a32,0x1f2830a33]
def raw19UniformArc24Jobs58 : List ℕ := [0x8040e04208040201008040201008040201008465f]
def raw19UniformArc24Jobs59 : List ℕ := [0x1008e042010080402010080402010080402014660]
def raw19UniformArc24Jobs60 : List ℕ := [0x703838108e04222110703822111c0e0402057506704e65]
def raw19UniformArc24Jobs61 : List ℕ := [0x120950842150a84824150a96cb64e27c6cfe7f466b]
def raw19UniformArc24Jobs62 : List ℕ := [0x8040e04208040201008040201008040201008466e]
def raw19UniformArc24Jobs63 : List ℕ := [0xe0421a0d06834a635d4d06702e74,0x10e8ac32270d8a42a2318267a]
def raw19UniformArc24Jobs64 : List ℕ := [0x1008040201008040201267b]
def raw19UniformArc24Jobs65 : List ℕ := [0x4020100804020100d3442010080402010080402010080402015ebc]
def raw19UniformArc24Jobs66 : List ℕ := [0x4c6733b0c00,0x9c4f0999,0x9c4f099c,0x9c4f099d,0xbc5e09db,0x26f3a09dc,0x19ecf09de,0x602109e1,0x702109e4,0xbc5e09ea,0x4c2609eb]
def raw19UniformArc24Jobs67 : List ℕ := [0x4c260a1d,0xbe5f0a1e,0x160b0a23,0x271360a29,0x4c260a2c,0x1640b0a32,0xbe5f0a6b,0xbe5f0a7a]
def raw19UniformArc24Jobs68 : List ℕ := [0x6040800,0x604098e,0x60409dc,0x604099d,0x60300994,0x1c0e209a3,0x60409a9,0x60409eb,0x6040a1d,0x6040a1e,0x160b0a23,0x6040a29]
def raw19UniformArc24Jobs69 : List ℕ := [0x6040a2c,0x1c6e50a32,0x6040a6b,0x6040a7a]
def raw19UniformArc24Jobs70 : List ℕ := [0x26140800,0x2614098e,0x261409dc,0x2614099d,0x60300994,0x1b8dd09a3,0x26140a1d,0x26140a1e,0x160b0a23,0x26140a29,0x26140a2c,0x1bcdf0a32]
def raw19UniformArc24Jobs71 : List ℕ := [0x26140a6b,0x26140a7a]
def raw19UniformArc24Jobs72 : List ℕ := [0x266a0800,0x2c16098e,0x2c1609dc,0x2c16099d,0x60300994,0x1cce709a3,0x1706a0a1d,0x1706a0a1e,0x175c0a23,0x10ea20a29,0x10ea20a2c,0x1d3410a32]
def raw19UniformArc24Jobs73 : List ℕ := [0x266a0a6b,0x1d7400a7a]
def raw19UniformArc24Jobs74 : List ℕ := [0xa060800,0xa06098e,0xa0609dc,0xa06099d,0x10c300994,0x10ce109a3,0xa0609a9,0xa0609eb,0xa060a1d,0xa060a1e,0x1e40b0a23,0xa060a29]
def raw19UniformArc24Jobs75 : List ℕ := [0xa060a2c,0x1aee40a32,0xa060a6b,0xa060a7a]
def raw19UniformArc24Jobs76 : List ℕ := [0x14070800,0x1407098e,0x140709dc,0x1407099d,0x14070994,0x140709a3,0x14070a1d,0x14070a1e,0x14070a23,0x14070a29,0x14070a2c,0x14070a32]
def raw19UniformArc24Jobs77 : List ℕ := [0x14070a6b,0x14070a7a]
def raw19UniformArc24Jobs78 : List ℕ := [0x402010c00,0x2010999,0x201099c,0x201099d,0x20109db,0x20109dc,0x20109de,0x2ac2109e1,0x702109e4,0x20109ea,0x20109eb]
def raw19UniformArc24Jobs79 : List ℕ := [0x2010a1d,0x14ea70a23,0x2010a29,0x2010a2c,0x164a70a32]
def raw19UniformArc24Jobs80 : List ℕ := [0xb85c1a0d1000,0x2e0d08b0,0x2e0d08bf,0xd0501,0x2e0008c5,0x507,0x1760d08cb,0xd050d,0x1a0d093f,0x1a0d0942,0x156a10948,0x1a0d094e]
def raw19UniformArc24Jobs81 : List ℕ := [0x1a0d094f,0x1a0d0981,0x1a0d0990]
def raw19UniformArc24Jobs82 : List ℕ := [0xb85d02811000,0x2f2208b0,0x2f2308bf,0x1210501,0x2e9308cb,0x93050d,0x604093f,0x6040942,0x156a10948,0xa06094e,0xa06094f,0xa2530981]
def raw19UniformArc24Jobs83 : List ℕ := [0x1e100990]
def raw19UniformArc24Jobs84 : List ℕ := [0x7339c7267341400,0xe71f08b0,0xe72008bf,0x290501,0xe69308cb,0x93050d,0x604093f,0x6040942,0xe8740943,0x274e0948,0x154aa0949]
def raw19UniformArc24Jobs85 : List ℕ := [0xa06094e,0xa06094f,0x18ec70981,0xe8740984,0x15411098a,0x1e100990,0xa8540991,0xa85409c3,0xa85409d2]
def raw19UniformArc24Jobs86 : List ℕ := [0x5e0c4623104824323d20bc,0x6434219088846190a,0x2083d08cb,0xc83d090d,0xb85d094b,0x8a45094c]
def raw19UniformArc24Jobs87 : List ℕ := [0x32190b85d114e,0x5d85cb85d114f,0x7c3f0951,0x7c3f0954,0x7c3f0955]
def raw19UniformArc24Jobs88 : List ℕ := [0x190c868342190c8442221108c463157,0x12a950958,0xcf3d095a,0xce9a095b,0x723a098d,0x6633098e]
def raw19UniformArc24Jobs89 : List ℕ := [0xb85c723a1190,0x1c8e8723a1191,0xda6e0993,0xda6e0996,0x1148a0997,0x8a450999,0x1349a099c,0xfa7e099d,0xc06f09a2,0xc06f09a3]
def raw19UniformArc24Jobs90 : List ℕ := [0x4aa55048211a5,0x1148a450da8,0xcc66330da9,0x1e8f67c0dcf,0x8c46230dd0,0x127a04824f67c19d2,0x15aae09d5]
def raw19UniformArc24Jobs91 : List ℕ := [0x1148a09d8,0x663309db,0xca6609de,0xca6609df,0x168b509e4,0x1108809e5,0xc466330dea,0xc446230deb]
def raw19UniformArc24Jobs92 : List ℕ := [0x50300c08020100aa2000da74249c2713d3c9f4611]
def raw19UniformArc24Jobs93 : List ℕ := [0xc06030180c06030015006030180c06030180c4612,0x2a54600002bd60b11e17]
def raw19UniformArc24Jobs94 : List ℕ := [0x46231188c46231a1d,0x60462b19a2d11a20,0x110880a26,0x24046230e2c,0x240180c0e2d]
def raw19UniformArc24Jobs95 : List ℕ := [0x60320a0c06030180c226e]
def raw19UniformArc24Jobs96 : List ℕ := [0x2412f50cb281c090c86538f317964b2590904824294cb0]
def raw19UniformArc24Jobs97 : List ℕ := [0x2412281403812191e0b45a292cfe]
def raw19UniformArc24Jobs98 : List ℕ := [0x2412f60cb2c1c090c8653af417968b45a0d86c36294cbf]
def raw19UniformArc24Jobs99 : List ℕ := [0x2412793c83812191e1a4d2292d01]
def raw19UniformArc24Jobs100 : List ℕ := [0x38b6,0x36c5c001504]
def raw19UniformArc24Jobs101 : List ℕ := [0x4cc5]
def raw19UniformArc24Jobs102 : List ℕ := [0x750000000003a000003907]
def raw19UniformArc24Jobs103 : List ℕ := [0x80402013b804020100804022cbc]
def raw19UniformArc24Jobs104 : List ℕ := [0x804d601009de020100804854280804020100804024ccb]
def raw19UniformArc24Jobs105 : List ℕ := [0x1009a802013b40402010090884010080402410d]
def raw19UniformArc24Jobs106 : List ℕ := [0x181006040181006043603806040181006044140]
def raw19UniformArc24Jobs107 : List ℕ := [0x604018100604018101c0e0181006040181006040181006045942]
def raw19UniformArc24Jobs108 : List ℕ := [0x4c2612c964ba5ed9092143]
def raw19UniformArc24Jobs109 : List ℕ := [0x2aa143603834a5aa06826142946]
def raw19UniformArc24Jobs110 : List ℕ := [0xa06028180a0602819e20e028180a06028180a06028180a06594b]
def raw19UniformArc24Jobs111 : List ℕ := [0x2190c8442221108c46214c]
def raw19UniformArc24Jobs112 : List ℕ := [0x28180a06028180a06780380a06028180a06414f]
def raw19UniformArc24Jobs113 : List ℕ := [0x14070501db62e170b814072951]
def raw19UniformArc24Jobs114 : List ℕ := [0x2b407ad81cd807ac01eae073601c14a8ac81c14074955]
def raw19UniformArc24Jobs115 : List ℕ := [0x1209048245028140a01c0e0482432191e0f03e2d0f8b43ea0595a]
def raw19UniformArc24Jobs116 : List ℕ := [0x48241209090482412360382a150a8543ea0415b]
def raw19UniformArc24Jobs117 : List ℕ := [0x482412090d86c361b07038763b1d8eca2534181,0x1209160b0a2531982]
def raw19UniformArc24Jobs118 : List ℕ := [0x4c2612c964ba5e136e2184,0x2cb080985]
def raw19UniformArc24Jobs119 : List ℕ := [0x8011208441c110e04438110704550111104482114987,0x6d04482111188]
def raw19UniformArc24Jobs120 : List ℕ := [0x78401e10078401e10070381e10078401e10418d,0x190c86834118e]
def raw19UniformArc24Jobs121 : List ℕ := [0x78401e10078401e10070381e10078401e104190]
def raw19UniformArc24Jobs122 : List ℕ := [0x14c6b070394a1a0d068c6d32993]
def raw19UniformArc24Jobs123 : List ℕ := [0x8040319c81c0e0e070381c07039502211088c6724996]
def raw19UniformArc24Jobs124 : List ℕ := [0x2190c8442221108c462199,0x48241209090482412070382a150a854a052419c]
def raw19UniformArc24Jobs125 : List ℕ := [0x1209160b0a052199d,0x406b100a94a2a100a840d329a2,0x6d0a8402a11a3,0x2116b09c6]
def raw19UniformArc24Jobs126 : List ℕ := [0xae582b960ae5819cf,0x3a1d09d0,0x30985f8fd11d5,0x190c8683411db,0x984d26134984d19de]
def raw19UniformArc24Jobs127 : List ℕ := [0x38b54e34c11e4,0x190c8683411ea,0x3a1d09eb,0x3a1d0e8743a1d1a1d,0xe8743a1d122c]
def raw19UniformArc24Jobs128 : List ℕ := [0x4767f3e0c00,0x9c4f0999,0x192c9099c,0x783c099d,0x1a0d009db,0x1008009dc,0x783c09de,0x5e2109e1,0x702109e4,0x13c9f09ea,0x321909eb]
def raw19UniformArc24Jobs129 : List ℕ := [0x32190a1d,0x12090a1e,0x1c0e0a23,0x100800a29,0x32190a2c,0x1640e0a32,0x12090a6b,0x12090a7a]
def raw19UniformArc24Jobs130 : List ℕ := [0x6040800,0x604098e,0x60409dc,0x604099d,0x5e2f0994,0x1c0e209a3,0x60409a9,0x60409eb,0x6040a1d,0x6040a1e,0x1c0e0a23,0x6040a29]
def raw19UniformArc24Jobs131 : List ℕ := [0x6040a2c,0x1c6e50a32,0x6040a6b,0x6040a7a]
def raw19UniformArc24Jobs132 : List ℕ := [0x26140800,0x2614098e,0x1d81409dc,0x2614099d,0x5e2f0994,0x1b8dd09a3,0x26140a1d,0x1d8140a1e,0x1c0e0a23,0x26140a29,0x26140a2c,0x1bcdf0a32]
def raw19UniformArc24Jobs133 : List ℕ := [0x26140a6b,0x26140a7a]
def raw19UniformArc24Jobs134 : List ℕ := [0x274b0800,0x2c16098e,0x1d01609dc,0x2c16099d,0x5e2f0994,0x1cce709a3,0x1714a0a1d,0x1d5450a1e,0x1d490a23,0x10f470a29,0x10ea20a2c,0x1d3480a32]
def raw19UniformArc24Jobs135 : List ℕ := [0x27460a6b,0x1d7440a7a]
def raw19UniformArc24Jobs136 : List ℕ := [0xa060800,0xa06098e,0xa0609dc,0xa06099d,0x10c2f0994,0x10ce109a3,0xa0609a9,0xa0609eb,0xa060a1d,0xa060a1e,0x1e40e0a23,0xa060a29]
def raw19UniformArc24Jobs137 : List ℕ := [0xa060a2c,0x1aee40a32,0xa060a6b,0xa060a7a]
def raw19UniformArc24Jobs138 : List ℕ := [0x14070800,0x1407098e,0x1b00709dc,0x1407099d,0x14070994,0x140709a3,0x14070a1d,0x1b0070a1e,0x14070a23,0x14070a29,0x14070a2c,0x14070a32]
def raw19UniformArc24Jobs139 : List ℕ := [0x14070a6b,0x14070a7a]
def raw19UniformArc24Jobs140 : List ℕ := [0xb85c180c1000,0x1740c08b0,0x1740c08bf,0xc0501,0x1740008c5,0x507,0x1760c08cb,0xc050d,0x180c093f,0x180c0942,0x156a10948,0x180c094e]
def raw19UniformArc24Jobs141 : List ℕ := [0x180c094f,0x180c0981,0x180c0990]
def raw19ChunkNode5250 : AssignmentTree 48 := raw19UniformArc24Context5250.node ((raw19UniformArc24Jobs140.map raw19UniformArc24Context5250.tree)++(raw19UniformArc24Jobs141.map raw19UniformArc24Context5250.tree))
def raw19ChunkNode5249 : AssignmentTree 48 := raw19UniformArc24Context5249.node [raw19ChunkNode5250]
def raw19ChunkNode4171 : AssignmentTree 48 := raw19UniformArc24Context4171.node ((raw19UniformArc24Jobs138.map raw19UniformArc24Context4171.tree)++(raw19UniformArc24Jobs139.map raw19UniformArc24Context4171.tree))
def raw19ChunkNode4170 : AssignmentTree 48 := raw19UniformArc24Context4170.node [raw19ChunkNode4171]
def raw19ChunkNode4078 : AssignmentTree 48 := raw19UniformArc24Context4078.node ((raw19UniformArc24Jobs136.map raw19UniformArc24Context4078.tree)++(raw19UniformArc24Jobs137.map raw19UniformArc24Context4078.tree))
def raw19ChunkNode4077 : AssignmentTree 48 := raw19UniformArc24Context4077.node [raw19ChunkNode4078]
def raw19ChunkNode3985 : AssignmentTree 48 := raw19UniformArc24Context3985.node ((raw19UniformArc24Jobs134.map raw19UniformArc24Context3985.tree)++(raw19UniformArc24Jobs135.map raw19UniformArc24Context3985.tree))
def raw19ChunkNode3984 : AssignmentTree 48 := raw19UniformArc24Context3984.node [raw19ChunkNode3985]
def raw19ChunkNode3924 : AssignmentTree 48 := raw19UniformArc24Context3924.node ((raw19UniformArc24Jobs132.map raw19UniformArc24Context3924.tree)++(raw19UniformArc24Jobs133.map raw19UniformArc24Context3924.tree))
def raw19ChunkNode3923 : AssignmentTree 48 := raw19UniformArc24Context3923.node [raw19ChunkNode3924]
def raw19ChunkNode3799 : AssignmentTree 48 := raw19UniformArc24Context3799.node ((raw19UniformArc24Jobs130.map raw19UniformArc24Context3799.tree)++(raw19UniformArc24Jobs131.map raw19UniformArc24Context3799.tree))
def raw19ChunkNode3798 : AssignmentTree 48 := raw19UniformArc24Context3798.node [raw19ChunkNode3799]
def raw19ChunkNode3401 : AssignmentTree 48 := raw19UniformArc24Context3401.node ((raw19UniformArc24Jobs128.map raw19UniformArc24Context3401.tree)++(raw19UniformArc24Jobs129.map raw19UniformArc24Context3401.tree))
def raw19ChunkNode3400 : AssignmentTree 48 := raw19UniformArc24Context3400.node [raw19ChunkNode3401]
def raw19ChunkNode3399 : AssignmentTree 48 := raw19UniformArc24Context3399.node ((((([raw19ChunkNode3400]++(raw19UniformArc24Jobs96.map raw19UniformArc24Context3399.tree))++((raw19UniformArc24Jobs97.map raw19UniformArc24Context3399.tree)++(raw19UniformArc24Jobs98.map raw19UniformArc24Context3399.tree)))++(((raw19UniformArc24Jobs99.map raw19UniformArc24Context3399.tree)++(raw19UniformArc24Jobs100.map raw19UniformArc24Context3399.tree))++((raw19UniformArc24Jobs101.map raw19UniformArc24Context3399.tree)++((raw19UniformArc24Jobs102.map raw19UniformArc24Context3399.tree)++(raw19UniformArc24Jobs103.map raw19UniformArc24Context3399.tree)))))++((((raw19UniformArc24Jobs104.map raw19UniformArc24Context3399.tree)++(raw19UniformArc24Jobs105.map raw19UniformArc24Context3399.tree))++([raw19ChunkNode3798]++((raw19UniformArc24Jobs106.map raw19UniformArc24Context3399.tree)++(raw19UniformArc24Jobs107.map raw19UniformArc24Context3399.tree))))++(((raw19UniformArc24Jobs108.map raw19UniformArc24Context3399.tree)++[raw19ChunkNode3923])++((raw19UniformArc24Jobs109.map raw19UniformArc24Context3399.tree)++([raw19ChunkNode3984]++(raw19UniformArc24Jobs110.map raw19UniformArc24Context3399.tree))))))++(((((raw19UniformArc24Jobs111.map raw19UniformArc24Context3399.tree)++[raw19ChunkNode4077])++((raw19UniformArc24Jobs112.map raw19UniformArc24Context3399.tree)++(raw19UniformArc24Jobs113.map raw19UniformArc24Context3399.tree)))++(([raw19ChunkNode4170]++(raw19UniformArc24Jobs114.map raw19UniformArc24Context3399.tree))++((raw19UniformArc24Jobs115.map raw19UniformArc24Context3399.tree)++((raw19UniformArc24Jobs116.map raw19UniformArc24Context3399.tree)++(raw19UniformArc24Jobs117.map raw19UniformArc24Context3399.tree)))))++((((raw19UniformArc24Jobs118.map raw19UniformArc24Context3399.tree)++(raw19UniformArc24Jobs119.map raw19UniformArc24Context3399.tree))++((raw19UniformArc24Jobs120.map raw19UniformArc24Context3399.tree)++((raw19UniformArc24Jobs121.map raw19UniformArc24Context3399.tree)++(raw19UniformArc24Jobs122.map raw19UniformArc24Context3399.tree))))++(((raw19UniformArc24Jobs123.map raw19UniformArc24Context3399.tree)++(raw19UniformArc24Jobs124.map raw19UniformArc24Context3399.tree))++((raw19UniformArc24Jobs125.map raw19UniformArc24Context3399.tree)++((raw19UniformArc24Jobs126.map raw19UniformArc24Context3399.tree)++(raw19UniformArc24Jobs127.map raw19UniformArc24Context3399.tree)))))))
def raw19ChunkNode3398 : AssignmentTree 48 := raw19UniformArc24Context3398.node [raw19ChunkNode3399]
def raw19ChunkNode3397 : AssignmentTree 48 := raw19UniformArc24Context3397.node ((([raw19ChunkNode3398]++((raw19UniformArc24Jobs86.map raw19UniformArc24Context3397.tree)++(raw19UniformArc24Jobs87.map raw19UniformArc24Context3397.tree)))++((raw19UniformArc24Jobs88.map raw19UniformArc24Context3397.tree)++((raw19UniformArc24Jobs89.map raw19UniformArc24Context3397.tree)++(raw19UniformArc24Jobs90.map raw19UniformArc24Context3397.tree))))++(((raw19UniformArc24Jobs91.map raw19UniformArc24Context3397.tree)++((raw19UniformArc24Jobs92.map raw19UniformArc24Context3397.tree)++(raw19UniformArc24Jobs93.map raw19UniformArc24Context3397.tree)))++((raw19UniformArc24Jobs94.map raw19UniformArc24Context3397.tree)++([raw19ChunkNode5249]++(raw19UniformArc24Jobs95.map raw19UniformArc24Context3397.tree)))))
def raw19ChunkNode3247 : AssignmentTree 48 := raw19UniformArc24Context3247.node ((raw19UniformArc24Jobs84.map raw19UniformArc24Context3247.tree)++(raw19UniformArc24Jobs85.map raw19UniformArc24Context3247.tree))
def raw19ChunkNode3246 : AssignmentTree 48 := raw19UniformArc24Context3246.node [raw19ChunkNode3247]
def raw19ChunkNode3004 : AssignmentTree 48 := raw19UniformArc24Context3004.node ((raw19UniformArc24Jobs82.map raw19UniformArc24Context3004.tree)++(raw19UniformArc24Jobs83.map raw19UniformArc24Context3004.tree))
def raw19ChunkNode3003 : AssignmentTree 48 := raw19UniformArc24Context3003.node [raw19ChunkNode3004]
def raw19ChunkNode2923 : AssignmentTree 48 := raw19UniformArc24Context2923.node ((raw19UniformArc24Jobs80.map raw19UniformArc24Context2923.tree)++(raw19UniformArc24Jobs81.map raw19UniformArc24Context2923.tree))
def raw19ChunkNode2922 : AssignmentTree 48 := raw19UniformArc24Context2922.node [raw19ChunkNode2923]
def raw19ChunkNode1666 : AssignmentTree 48 := raw19UniformArc24Context1666.node ((raw19UniformArc24Jobs78.map raw19UniformArc24Context1666.tree)++(raw19UniformArc24Jobs79.map raw19UniformArc24Context1666.tree))
def raw19ChunkNode1665 : AssignmentTree 48 := raw19UniformArc24Context1665.node [raw19ChunkNode1666]
def raw19ChunkNode792 : AssignmentTree 48 := raw19UniformArc24Context792.node ((raw19UniformArc24Jobs76.map raw19UniformArc24Context792.tree)++(raw19UniformArc24Jobs77.map raw19UniformArc24Context792.tree))
def raw19ChunkNode791 : AssignmentTree 48 := raw19UniformArc24Context791.node [raw19ChunkNode792]
def raw19ChunkNode699 : AssignmentTree 48 := raw19UniformArc24Context699.node ((raw19UniformArc24Jobs74.map raw19UniformArc24Context699.tree)++(raw19UniformArc24Jobs75.map raw19UniformArc24Context699.tree))
def raw19ChunkNode698 : AssignmentTree 48 := raw19UniformArc24Context698.node [raw19ChunkNode699]
def raw19ChunkNode589 : AssignmentTree 48 := raw19UniformArc24Context589.node ((raw19UniformArc24Jobs72.map raw19UniformArc24Context589.tree)++(raw19UniformArc24Jobs73.map raw19UniformArc24Context589.tree))
def raw19ChunkNode588 : AssignmentTree 48 := raw19UniformArc24Context588.node [raw19ChunkNode589]
def raw19ChunkNode528 : AssignmentTree 48 := raw19UniformArc24Context528.node ((raw19UniformArc24Jobs70.map raw19UniformArc24Context528.tree)++(raw19UniformArc24Jobs71.map raw19UniformArc24Context528.tree))
def raw19ChunkNode527 : AssignmentTree 48 := raw19UniformArc24Context527.node [raw19ChunkNode528]
def raw19ChunkNode403 : AssignmentTree 48 := raw19UniformArc24Context403.node ((raw19UniformArc24Jobs68.map raw19UniformArc24Context403.tree)++(raw19UniformArc24Jobs69.map raw19UniformArc24Context403.tree))
def raw19ChunkNode402 : AssignmentTree 48 := raw19UniformArc24Context402.node [raw19ChunkNode403]
def raw19ChunkNode5 : AssignmentTree 48 := raw19UniformArc24Context5.node ((raw19UniformArc24Jobs66.map raw19UniformArc24Context5.tree)++(raw19UniformArc24Jobs67.map raw19UniformArc24Context5.tree))
def raw19ChunkNode4 : AssignmentTree 48 := raw19UniformArc24Context4.node [raw19ChunkNode5]
def raw19ChunkNode3 : AssignmentTree 48 := raw19UniformArc24Context3.node ((((([raw19ChunkNode4]++((raw19UniformArc24Jobs21.map raw19UniformArc24Context3.tree)++(raw19UniformArc24Jobs22.map raw19UniformArc24Context3.tree)))++((raw19UniformArc24Jobs23.map raw19UniformArc24Context3.tree)++((raw19UniformArc24Jobs24.map raw19UniformArc24Context3.tree)++(raw19UniformArc24Jobs25.map raw19UniformArc24Context3.tree))))++(((raw19UniformArc24Jobs26.map raw19UniformArc24Context3.tree)++((raw19UniformArc24Jobs27.map raw19UniformArc24Context3.tree)++(raw19UniformArc24Jobs28.map raw19UniformArc24Context3.tree)))++(((raw19UniformArc24Jobs29.map raw19UniformArc24Context3.tree)++(raw19UniformArc24Jobs30.map raw19UniformArc24Context3.tree))++([raw19ChunkNode402]++(raw19UniformArc24Jobs31.map raw19UniformArc24Context3.tree)))))++((((raw19UniformArc24Jobs32.map raw19UniformArc24Context3.tree)++((raw19UniformArc24Jobs33.map raw19UniformArc24Context3.tree)++[raw19ChunkNode527]))++((raw19UniformArc24Jobs34.map raw19UniformArc24Context3.tree)++([raw19ChunkNode588]++(raw19UniformArc24Jobs35.map raw19UniformArc24Context3.tree))))++(((raw19UniformArc24Jobs36.map raw19UniformArc24Context3.tree)++((raw19UniformArc24Jobs37.map raw19UniformArc24Context3.tree)++[raw19ChunkNode698]))++(((raw19UniformArc24Jobs38.map raw19UniformArc24Context3.tree)++(raw19UniformArc24Jobs39.map raw19UniformArc24Context3.tree))++([raw19ChunkNode791]++(raw19UniformArc24Jobs40.map raw19UniformArc24Context3.tree))))))++(((((raw19UniformArc24Jobs41.map raw19UniformArc24Context3.tree)++((raw19UniformArc24Jobs42.map raw19UniformArc24Context3.tree)++(raw19UniformArc24Jobs43.map raw19UniformArc24Context3.tree)))++((raw19UniformArc24Jobs44.map raw19UniformArc24Context3.tree)++((raw19UniformArc24Jobs45.map raw19UniformArc24Context3.tree)++(raw19UniformArc24Jobs46.map raw19UniformArc24Context3.tree))))++(((raw19UniformArc24Jobs47.map raw19UniformArc24Context3.tree)++((raw19UniformArc24Jobs48.map raw19UniformArc24Context3.tree)++(raw19UniformArc24Jobs49.map raw19UniformArc24Context3.tree)))++(((raw19UniformArc24Jobs50.map raw19UniformArc24Context3.tree)++(raw19UniformArc24Jobs51.map raw19UniformArc24Context3.tree))++((raw19UniformArc24Jobs52.map raw19UniformArc24Context3.tree)++(raw19UniformArc24Jobs53.map raw19UniformArc24Context3.tree)))))++((((raw19UniformArc24Jobs54.map raw19UniformArc24Context3.tree)++((raw19UniformArc24Jobs55.map raw19UniformArc24Context3.tree)++(raw19UniformArc24Jobs56.map raw19UniformArc24Context3.tree)))++((raw19UniformArc24Jobs57.map raw19UniformArc24Context3.tree)++((raw19UniformArc24Jobs58.map raw19UniformArc24Context3.tree)++(raw19UniformArc24Jobs59.map raw19UniformArc24Context3.tree))))++(((raw19UniformArc24Jobs60.map raw19UniformArc24Context3.tree)++((raw19UniformArc24Jobs61.map raw19UniformArc24Context3.tree)++(raw19UniformArc24Jobs62.map raw19UniformArc24Context3.tree)))++(((raw19UniformArc24Jobs63.map raw19UniformArc24Context3.tree)++(raw19UniformArc24Jobs64.map raw19UniformArc24Context3.tree))++([raw19ChunkNode1665]++(raw19UniformArc24Jobs65.map raw19UniformArc24Context3.tree)))))))
def raw19ChunkNode2 : AssignmentTree 48 := raw19UniformArc24Context2.node ([raw19ChunkNode3]++(raw19UniformArc24Jobs20.map raw19UniformArc24Context2.tree))
def raw19ChunkNode1 : AssignmentTree 48 := raw19UniformArc24Context1.node (((([raw19ChunkNode2]++(raw19UniformArc24Jobs1.map raw19UniformArc24Context1.tree))++((raw19UniformArc24Jobs2.map raw19UniformArc24Context1.tree)++((raw19UniformArc24Jobs3.map raw19UniformArc24Context1.tree)++(raw19UniformArc24Jobs4.map raw19UniformArc24Context1.tree))))++(((raw19UniformArc24Jobs5.map raw19UniformArc24Context1.tree)++((raw19UniformArc24Jobs6.map raw19UniformArc24Context1.tree)++(raw19UniformArc24Jobs7.map raw19UniformArc24Context1.tree)))++((raw19UniformArc24Jobs8.map raw19UniformArc24Context1.tree)++((raw19UniformArc24Jobs9.map raw19UniformArc24Context1.tree)++(raw19UniformArc24Jobs10.map raw19UniformArc24Context1.tree)))))++((((raw19UniformArc24Jobs11.map raw19UniformArc24Context1.tree)++((raw19UniformArc24Jobs12.map raw19UniformArc24Context1.tree)++(raw19UniformArc24Jobs13.map raw19UniformArc24Context1.tree)))++((raw19UniformArc24Jobs14.map raw19UniformArc24Context1.tree)++((raw19UniformArc24Jobs15.map raw19UniformArc24Context1.tree)++[raw19ChunkNode2922])))++(([raw19ChunkNode3003]++((raw19UniformArc24Jobs16.map raw19UniformArc24Context1.tree)++(raw19UniformArc24Jobs17.map raw19UniformArc24Context1.tree)))++((raw19UniformArc24Jobs18.map raw19UniformArc24Context1.tree)++([raw19ChunkNode3246]++(raw19UniformArc24Jobs19.map raw19UniformArc24Context1.tree))))))
def raw19ChunkNode0 : AssignmentTree 48 := raw19UniformArc24Context0.node ([raw19ChunkNode1]++([raw19ChunkNode3397]++(raw19UniformArc24Jobs0.map raw19UniformArc24Context0.tree)))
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
theorem raw19_chunk_children_0 : raw19UniformArc24Context0.c raw19ChunkNode0.children=true := by decide +kernel
theorem raw19_chunk_children_1 : raw19UniformArc24Context1.c raw19ChunkNode1.children=true := by decide +kernel
theorem raw19_chunk_children_2 : raw19UniformArc24Context2.c raw19ChunkNode2.children=true := by decide +kernel
theorem raw19_chunk_children_3 : raw19UniformArc24Context3.c raw19ChunkNode3.children=true := by decide +kernel
theorem raw19_chunk_children_4 : raw19UniformArc24Context4.c raw19ChunkNode4.children=true := by decide +kernel
theorem raw19_chunk_children_5 : raw19UniformArc24Context5.c raw19ChunkNode5.children=true := by decide +kernel
theorem raw19_chunk_children_402 : raw19UniformArc24Context402.c raw19ChunkNode402.children=true := by decide +kernel
theorem raw19_chunk_children_403 : raw19UniformArc24Context403.c raw19ChunkNode403.children=true := by decide +kernel
theorem raw19_chunk_children_527 : raw19UniformArc24Context527.c raw19ChunkNode527.children=true := by decide +kernel
theorem raw19_chunk_children_528 : raw19UniformArc24Context528.c raw19ChunkNode528.children=true := by decide +kernel
theorem raw19_chunk_children_588 : raw19UniformArc24Context588.c raw19ChunkNode588.children=true := by decide +kernel
theorem raw19_chunk_children_589 : raw19UniformArc24Context589.c raw19ChunkNode589.children=true := by decide +kernel
theorem raw19_chunk_children_698 : raw19UniformArc24Context698.c raw19ChunkNode698.children=true := by decide +kernel
theorem raw19_chunk_children_699 : raw19UniformArc24Context699.c raw19ChunkNode699.children=true := by decide +kernel
theorem raw19_chunk_children_791 : raw19UniformArc24Context791.c raw19ChunkNode791.children=true := by decide +kernel
theorem raw19_chunk_children_792 : raw19UniformArc24Context792.c raw19ChunkNode792.children=true := by decide +kernel
theorem raw19_chunk_children_1665 : raw19UniformArc24Context1665.c raw19ChunkNode1665.children=true := by decide +kernel
theorem raw19_chunk_children_1666 : raw19UniformArc24Context1666.c raw19ChunkNode1666.children=true := by decide +kernel
theorem raw19_chunk_children_2922 : raw19UniformArc24Context2922.c raw19ChunkNode2922.children=true := by decide +kernel
theorem raw19_chunk_children_2923 : raw19UniformArc24Context2923.c raw19ChunkNode2923.children=true := by decide +kernel
theorem raw19_chunk_children_3003 : raw19UniformArc24Context3003.c raw19ChunkNode3003.children=true := by decide +kernel
theorem raw19_chunk_children_3004 : raw19UniformArc24Context3004.c raw19ChunkNode3004.children=true := by decide +kernel
theorem raw19_chunk_children_3246 : raw19UniformArc24Context3246.c raw19ChunkNode3246.children=true := by decide +kernel
theorem raw19_chunk_children_3247 : raw19UniformArc24Context3247.c raw19ChunkNode3247.children=true := by decide +kernel
theorem raw19_chunk_children_3397 : raw19UniformArc24Context3397.c raw19ChunkNode3397.children=true := by decide +kernel
theorem raw19_chunk_children_3398 : raw19UniformArc24Context3398.c raw19ChunkNode3398.children=true := by decide +kernel
theorem raw19_chunk_children_3399 : raw19UniformArc24Context3399.c raw19ChunkNode3399.children=true := by decide +kernel
theorem raw19_chunk_children_3400 : raw19UniformArc24Context3400.c raw19ChunkNode3400.children=true := by decide +kernel
theorem raw19_chunk_children_3401 : raw19UniformArc24Context3401.c raw19ChunkNode3401.children=true := by decide +kernel
theorem raw19_chunk_children_3798 : raw19UniformArc24Context3798.c raw19ChunkNode3798.children=true := by decide +kernel
theorem raw19_chunk_children_3799 : raw19UniformArc24Context3799.c raw19ChunkNode3799.children=true := by decide +kernel
theorem raw19_chunk_children_3923 : raw19UniformArc24Context3923.c raw19ChunkNode3923.children=true := by decide +kernel
theorem raw19_chunk_children_3924 : raw19UniformArc24Context3924.c raw19ChunkNode3924.children=true := by decide +kernel
theorem raw19_chunk_children_3984 : raw19UniformArc24Context3984.c raw19ChunkNode3984.children=true := by decide +kernel
theorem raw19_chunk_children_3985 : raw19UniformArc24Context3985.c raw19ChunkNode3985.children=true := by decide +kernel
theorem raw19_chunk_children_4077 : raw19UniformArc24Context4077.c raw19ChunkNode4077.children=true := by decide +kernel
theorem raw19_chunk_children_4078 : raw19UniformArc24Context4078.c raw19ChunkNode4078.children=true := by decide +kernel
theorem raw19_chunk_children_4170 : raw19UniformArc24Context4170.c raw19ChunkNode4170.children=true := by decide +kernel
theorem raw19_chunk_children_4171 : raw19UniformArc24Context4171.c raw19ChunkNode4171.children=true := by decide +kernel
theorem raw19_chunk_children_5249 : raw19UniformArc24Context5249.c raw19ChunkNode5249.children=true := by decide +kernel
theorem raw19_chunk_children_5250 : raw19UniformArc24Context5250.c raw19ChunkNode5250.children=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw19_six_checked_0 : raw19UniformArc24Context0.check raw19UniformArc24Jobs0=true := by decide +kernel
theorem raw19_six_checked_1 : raw19UniformArc24Context1.check raw19UniformArc24Jobs1=true := by decide +kernel
theorem raw19_six_checked_2 : raw19UniformArc24Context1.check raw19UniformArc24Jobs2=true := by decide +kernel
theorem raw19_six_checked_3 : raw19UniformArc24Context1.check raw19UniformArc24Jobs3=true := by decide +kernel
theorem raw19_six_checked_4 : raw19UniformArc24Context1.check raw19UniformArc24Jobs4=true := by decide +kernel
theorem raw19_six_checked_5 : raw19UniformArc24Context1.check raw19UniformArc24Jobs5=true := by decide +kernel
theorem raw19_six_checked_6 : raw19UniformArc24Context1.check raw19UniformArc24Jobs6=true := by decide +kernel
theorem raw19_six_checked_7 : raw19UniformArc24Context1.check raw19UniformArc24Jobs7=true := by decide +kernel
theorem raw19_six_checked_8 : raw19UniformArc24Context1.check raw19UniformArc24Jobs8=true := by decide +kernel
theorem raw19_six_checked_9 : raw19UniformArc24Context1.check raw19UniformArc24Jobs9=true := by decide +kernel
theorem raw19_six_checked_10 : raw19UniformArc24Context1.check raw19UniformArc24Jobs10=true := by decide +kernel
theorem raw19_six_checked_11 : raw19UniformArc24Context1.check raw19UniformArc24Jobs11=true := by decide +kernel
theorem raw19_six_checked_12 : raw19UniformArc24Context1.check raw19UniformArc24Jobs12=true := by decide +kernel
theorem raw19_six_checked_13 : raw19UniformArc24Context1.check raw19UniformArc24Jobs13=true := by decide +kernel
theorem raw19_six_checked_14 : raw19UniformArc24Context1.check raw19UniformArc24Jobs14=true := by decide +kernel
theorem raw19_six_checked_15 : raw19UniformArc24Context1.check raw19UniformArc24Jobs15=true := by decide +kernel
theorem raw19_six_checked_16 : raw19UniformArc24Context1.check raw19UniformArc24Jobs16=true := by decide +kernel
theorem raw19_six_checked_17 : raw19UniformArc24Context1.check raw19UniformArc24Jobs17=true := by decide +kernel
theorem raw19_six_checked_18 : raw19UniformArc24Context1.check raw19UniformArc24Jobs18=true := by decide +kernel
theorem raw19_six_checked_19 : raw19UniformArc24Context1.check raw19UniformArc24Jobs19=true := by decide +kernel
theorem raw19_six_checked_20 : raw19UniformArc24Context2.check raw19UniformArc24Jobs20=true := by decide +kernel
theorem raw19_six_checked_21 : raw19UniformArc24Context3.check raw19UniformArc24Jobs21=true := by decide +kernel
theorem raw19_six_checked_22 : raw19UniformArc24Context3.check raw19UniformArc24Jobs22=true := by decide +kernel
theorem raw19_six_checked_23 : raw19UniformArc24Context3.check raw19UniformArc24Jobs23=true := by decide +kernel
theorem raw19_six_checked_24 : raw19UniformArc24Context3.check raw19UniformArc24Jobs24=true := by decide +kernel
theorem raw19_six_checked_25 : raw19UniformArc24Context3.check raw19UniformArc24Jobs25=true := by decide +kernel
theorem raw19_six_checked_26 : raw19UniformArc24Context3.check raw19UniformArc24Jobs26=true := by decide +kernel
theorem raw19_six_checked_27 : raw19UniformArc24Context3.check raw19UniformArc24Jobs27=true := by decide +kernel
theorem raw19_six_checked_28 : raw19UniformArc24Context3.check raw19UniformArc24Jobs28=true := by decide +kernel
theorem raw19_six_checked_29 : raw19UniformArc24Context3.check raw19UniformArc24Jobs29=true := by decide +kernel
theorem raw19_six_checked_30 : raw19UniformArc24Context3.check raw19UniformArc24Jobs30=true := by decide +kernel
theorem raw19_six_checked_31 : raw19UniformArc24Context3.check raw19UniformArc24Jobs31=true := by decide +kernel
theorem raw19_six_checked_32 : raw19UniformArc24Context3.check raw19UniformArc24Jobs32=true := by decide +kernel
theorem raw19_six_checked_33 : raw19UniformArc24Context3.check raw19UniformArc24Jobs33=true := by decide +kernel
theorem raw19_six_checked_34 : raw19UniformArc24Context3.check raw19UniformArc24Jobs34=true := by decide +kernel
theorem raw19_six_checked_35 : raw19UniformArc24Context3.check raw19UniformArc24Jobs35=true := by decide +kernel
theorem raw19_six_checked_36 : raw19UniformArc24Context3.check raw19UniformArc24Jobs36=true := by decide +kernel
theorem raw19_six_checked_37 : raw19UniformArc24Context3.check raw19UniformArc24Jobs37=true := by decide +kernel
theorem raw19_six_checked_38 : raw19UniformArc24Context3.check raw19UniformArc24Jobs38=true := by decide +kernel
theorem raw19_six_checked_39 : raw19UniformArc24Context3.check raw19UniformArc24Jobs39=true := by decide +kernel
theorem raw19_six_checked_40 : raw19UniformArc24Context3.check raw19UniformArc24Jobs40=true := by decide +kernel
theorem raw19_six_checked_41 : raw19UniformArc24Context3.check raw19UniformArc24Jobs41=true := by decide +kernel
theorem raw19_six_checked_42 : raw19UniformArc24Context3.check raw19UniformArc24Jobs42=true := by decide +kernel
theorem raw19_six_checked_43 : raw19UniformArc24Context3.check raw19UniformArc24Jobs43=true := by decide +kernel
theorem raw19_six_checked_44 : raw19UniformArc24Context3.check raw19UniformArc24Jobs44=true := by decide +kernel
theorem raw19_six_checked_45 : raw19UniformArc24Context3.check raw19UniformArc24Jobs45=true := by decide +kernel
theorem raw19_six_checked_46 : raw19UniformArc24Context3.check raw19UniformArc24Jobs46=true := by decide +kernel
theorem raw19_six_checked_47 : raw19UniformArc24Context3.check raw19UniformArc24Jobs47=true := by decide +kernel
theorem raw19_six_checked_48 : raw19UniformArc24Context3.check raw19UniformArc24Jobs48=true := by decide +kernel
theorem raw19_six_checked_49 : raw19UniformArc24Context3.check raw19UniformArc24Jobs49=true := by decide +kernel
theorem raw19_six_checked_50 : raw19UniformArc24Context3.check raw19UniformArc24Jobs50=true := by decide +kernel
theorem raw19_six_checked_51 : raw19UniformArc24Context3.check raw19UniformArc24Jobs51=true := by decide +kernel
theorem raw19_six_checked_52 : raw19UniformArc24Context3.check raw19UniformArc24Jobs52=true := by decide +kernel
theorem raw19_six_checked_53 : raw19UniformArc24Context3.check raw19UniformArc24Jobs53=true := by decide +kernel
theorem raw19_six_checked_54 : raw19UniformArc24Context3.check raw19UniformArc24Jobs54=true := by decide +kernel
theorem raw19_six_checked_55 : raw19UniformArc24Context3.check raw19UniformArc24Jobs55=true := by decide +kernel
theorem raw19_six_checked_56 : raw19UniformArc24Context3.check raw19UniformArc24Jobs56=true := by decide +kernel
theorem raw19_six_checked_57 : raw19UniformArc24Context3.check raw19UniformArc24Jobs57=true := by decide +kernel
theorem raw19_six_checked_58 : raw19UniformArc24Context3.check raw19UniformArc24Jobs58=true := by decide +kernel
theorem raw19_six_checked_59 : raw19UniformArc24Context3.check raw19UniformArc24Jobs59=true := by decide +kernel
theorem raw19_six_checked_60 : raw19UniformArc24Context3.check raw19UniformArc24Jobs60=true := by decide +kernel
theorem raw19_six_checked_61 : raw19UniformArc24Context3.check raw19UniformArc24Jobs61=true := by decide +kernel
theorem raw19_six_checked_62 : raw19UniformArc24Context3.check raw19UniformArc24Jobs62=true := by decide +kernel
theorem raw19_six_checked_63 : raw19UniformArc24Context3.check raw19UniformArc24Jobs63=true := by decide +kernel
theorem raw19_six_checked_64 : raw19UniformArc24Context3.check raw19UniformArc24Jobs64=true := by decide +kernel
theorem raw19_six_checked_65 : raw19UniformArc24Context3.check raw19UniformArc24Jobs65=true := by decide +kernel
theorem raw19_six_checked_66 : raw19UniformArc24Context5.check raw19UniformArc24Jobs66=true := by decide +kernel
theorem raw19_six_checked_67 : raw19UniformArc24Context5.check raw19UniformArc24Jobs67=true := by decide +kernel
theorem raw19_six_checked_68 : raw19UniformArc24Context403.check raw19UniformArc24Jobs68=true := by decide +kernel
theorem raw19_six_checked_69 : raw19UniformArc24Context403.check raw19UniformArc24Jobs69=true := by decide +kernel
theorem raw19_six_checked_70 : raw19UniformArc24Context528.check raw19UniformArc24Jobs70=true := by decide +kernel
theorem raw19_six_checked_71 : raw19UniformArc24Context528.check raw19UniformArc24Jobs71=true := by decide +kernel
theorem raw19_six_checked_72 : raw19UniformArc24Context589.check raw19UniformArc24Jobs72=true := by decide +kernel
theorem raw19_six_checked_73 : raw19UniformArc24Context589.check raw19UniformArc24Jobs73=true := by decide +kernel
theorem raw19_six_checked_74 : raw19UniformArc24Context699.check raw19UniformArc24Jobs74=true := by decide +kernel
theorem raw19_six_checked_75 : raw19UniformArc24Context699.check raw19UniformArc24Jobs75=true := by decide +kernel
theorem raw19_six_checked_76 : raw19UniformArc24Context792.check raw19UniformArc24Jobs76=true := by decide +kernel
theorem raw19_six_checked_77 : raw19UniformArc24Context792.check raw19UniformArc24Jobs77=true := by decide +kernel
theorem raw19_six_checked_78 : raw19UniformArc24Context1666.check raw19UniformArc24Jobs78=true := by decide +kernel
theorem raw19_six_checked_79 : raw19UniformArc24Context1666.check raw19UniformArc24Jobs79=true := by decide +kernel
theorem raw19_six_checked_80 : raw19UniformArc24Context2923.check raw19UniformArc24Jobs80=true := by decide +kernel
theorem raw19_six_checked_81 : raw19UniformArc24Context2923.check raw19UniformArc24Jobs81=true := by decide +kernel
theorem raw19_six_checked_82 : raw19UniformArc24Context3004.check raw19UniformArc24Jobs82=true := by decide +kernel
theorem raw19_six_checked_83 : raw19UniformArc24Context3004.check raw19UniformArc24Jobs83=true := by decide +kernel
theorem raw19_six_checked_84 : raw19UniformArc24Context3247.check raw19UniformArc24Jobs84=true := by decide +kernel
theorem raw19_six_checked_85 : raw19UniformArc24Context3247.check raw19UniformArc24Jobs85=true := by decide +kernel
theorem raw19_six_checked_86 : raw19UniformArc24Context3397.check raw19UniformArc24Jobs86=true := by decide +kernel
theorem raw19_six_checked_87 : raw19UniformArc24Context3397.check raw19UniformArc24Jobs87=true := by decide +kernel
theorem raw19_six_checked_88 : raw19UniformArc24Context3397.check raw19UniformArc24Jobs88=true := by decide +kernel
theorem raw19_six_checked_89 : raw19UniformArc24Context3397.check raw19UniformArc24Jobs89=true := by decide +kernel
theorem raw19_six_checked_90 : raw19UniformArc24Context3397.check raw19UniformArc24Jobs90=true := by decide +kernel
theorem raw19_six_checked_91 : raw19UniformArc24Context3397.check raw19UniformArc24Jobs91=true := by decide +kernel
theorem raw19_six_checked_92 : raw19UniformArc24Context3397.check raw19UniformArc24Jobs92=true := by decide +kernel
theorem raw19_six_checked_93 : raw19UniformArc24Context3397.check raw19UniformArc24Jobs93=true := by decide +kernel
theorem raw19_six_checked_94 : raw19UniformArc24Context3397.check raw19UniformArc24Jobs94=true := by decide +kernel
theorem raw19_six_checked_95 : raw19UniformArc24Context3397.check raw19UniformArc24Jobs95=true := by decide +kernel
theorem raw19_six_checked_96 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs96=true := by decide +kernel
theorem raw19_six_checked_97 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs97=true := by decide +kernel
theorem raw19_six_checked_98 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs98=true := by decide +kernel
theorem raw19_six_checked_99 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs99=true := by decide +kernel
theorem raw19_six_checked_100 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs100=true := by decide +kernel
theorem raw19_six_checked_101 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs101=true := by decide +kernel
theorem raw19_six_checked_102 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs102=true := by decide +kernel
theorem raw19_six_checked_103 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs103=true := by decide +kernel
theorem raw19_six_checked_104 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs104=true := by decide +kernel
theorem raw19_six_checked_105 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs105=true := by decide +kernel
theorem raw19_six_checked_106 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs106=true := by decide +kernel
theorem raw19_six_checked_107 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs107=true := by decide +kernel
theorem raw19_six_checked_108 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs108=true := by decide +kernel
theorem raw19_six_checked_109 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs109=true := by decide +kernel
theorem raw19_six_checked_110 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs110=true := by decide +kernel
theorem raw19_six_checked_111 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs111=true := by decide +kernel
theorem raw19_six_checked_112 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs112=true := by decide +kernel
theorem raw19_six_checked_113 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs113=true := by decide +kernel
theorem raw19_six_checked_114 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs114=true := by decide +kernel
theorem raw19_six_checked_115 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs115=true := by decide +kernel
theorem raw19_six_checked_116 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs116=true := by decide +kernel
theorem raw19_six_checked_117 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs117=true := by decide +kernel
theorem raw19_six_checked_118 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs118=true := by decide +kernel
theorem raw19_six_checked_119 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs119=true := by decide +kernel
theorem raw19_six_checked_120 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs120=true := by decide +kernel
theorem raw19_six_checked_121 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs121=true := by decide +kernel
theorem raw19_six_checked_122 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs122=true := by decide +kernel
theorem raw19_six_checked_123 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs123=true := by decide +kernel
theorem raw19_six_checked_124 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs124=true := by decide +kernel
theorem raw19_six_checked_125 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs125=true := by decide +kernel
theorem raw19_six_checked_126 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs126=true := by decide +kernel
theorem raw19_six_checked_127 : raw19UniformArc24Context3399.check raw19UniformArc24Jobs127=true := by decide +kernel
theorem raw19_six_checked_128 : raw19UniformArc24Context3401.check raw19UniformArc24Jobs128=true := by decide +kernel
theorem raw19_six_checked_129 : raw19UniformArc24Context3401.check raw19UniformArc24Jobs129=true := by decide +kernel
theorem raw19_six_checked_130 : raw19UniformArc24Context3799.check raw19UniformArc24Jobs130=true := by decide +kernel
theorem raw19_six_checked_131 : raw19UniformArc24Context3799.check raw19UniformArc24Jobs131=true := by decide +kernel
theorem raw19_six_checked_132 : raw19UniformArc24Context3924.check raw19UniformArc24Jobs132=true := by decide +kernel
theorem raw19_six_checked_133 : raw19UniformArc24Context3924.check raw19UniformArc24Jobs133=true := by decide +kernel
theorem raw19_six_checked_134 : raw19UniformArc24Context3985.check raw19UniformArc24Jobs134=true := by decide +kernel
theorem raw19_six_checked_135 : raw19UniformArc24Context3985.check raw19UniformArc24Jobs135=true := by decide +kernel
theorem raw19_six_checked_136 : raw19UniformArc24Context4078.check raw19UniformArc24Jobs136=true := by decide +kernel
theorem raw19_six_checked_137 : raw19UniformArc24Context4078.check raw19UniformArc24Jobs137=true := by decide +kernel
theorem raw19_six_checked_138 : raw19UniformArc24Context4171.check raw19UniformArc24Jobs138=true := by decide +kernel
theorem raw19_six_checked_139 : raw19UniformArc24Context4171.check raw19UniformArc24Jobs139=true := by decide +kernel
theorem raw19_six_checked_140 : raw19UniformArc24Context5250.check raw19UniformArc24Jobs140=true := by decide +kernel
theorem raw19_six_checked_141 : raw19UniformArc24Context5250.check raw19UniformArc24Jobs141=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw19_chunk_evidence_5250 : raw19UniformArc24Context5250.E raw19ChunkNode5250 :=
  PatternContext.step (ctx:=raw19UniformArc24Context5250) raw19_chunk_children_5250 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_140) (PatternContext.evidence raw19_six_checked_141))
theorem raw19_chunk_evidence_5249 : raw19UniformArc24Context5249.E raw19ChunkNode5249 :=
  PatternContext.step (ctx:=raw19UniformArc24Context5249) raw19_chunk_children_5249 (refinementEvidence_singleton raw19_chunk_evidence_5250)
theorem raw19_chunk_evidence_4171 : raw19UniformArc24Context4171.E raw19ChunkNode4171 :=
  PatternContext.step (ctx:=raw19UniformArc24Context4171) raw19_chunk_children_4171 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_138) (PatternContext.evidence raw19_six_checked_139))
theorem raw19_chunk_evidence_4170 : raw19UniformArc24Context4170.E raw19ChunkNode4170 :=
  PatternContext.step (ctx:=raw19UniformArc24Context4170) raw19_chunk_children_4170 (refinementEvidence_singleton raw19_chunk_evidence_4171)
theorem raw19_chunk_evidence_4078 : raw19UniformArc24Context4078.E raw19ChunkNode4078 :=
  PatternContext.step (ctx:=raw19UniformArc24Context4078) raw19_chunk_children_4078 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_136) (PatternContext.evidence raw19_six_checked_137))
theorem raw19_chunk_evidence_4077 : raw19UniformArc24Context4077.E raw19ChunkNode4077 :=
  PatternContext.step (ctx:=raw19UniformArc24Context4077) raw19_chunk_children_4077 (refinementEvidence_singleton raw19_chunk_evidence_4078)
theorem raw19_chunk_evidence_3985 : raw19UniformArc24Context3985.E raw19ChunkNode3985 :=
  PatternContext.step (ctx:=raw19UniformArc24Context3985) raw19_chunk_children_3985 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_134) (PatternContext.evidence raw19_six_checked_135))
theorem raw19_chunk_evidence_3984 : raw19UniformArc24Context3984.E raw19ChunkNode3984 :=
  PatternContext.step (ctx:=raw19UniformArc24Context3984) raw19_chunk_children_3984 (refinementEvidence_singleton raw19_chunk_evidence_3985)
theorem raw19_chunk_evidence_3924 : raw19UniformArc24Context3924.E raw19ChunkNode3924 :=
  PatternContext.step (ctx:=raw19UniformArc24Context3924) raw19_chunk_children_3924 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_132) (PatternContext.evidence raw19_six_checked_133))
theorem raw19_chunk_evidence_3923 : raw19UniformArc24Context3923.E raw19ChunkNode3923 :=
  PatternContext.step (ctx:=raw19UniformArc24Context3923) raw19_chunk_children_3923 (refinementEvidence_singleton raw19_chunk_evidence_3924)
theorem raw19_chunk_evidence_3799 : raw19UniformArc24Context3799.E raw19ChunkNode3799 :=
  PatternContext.step (ctx:=raw19UniformArc24Context3799) raw19_chunk_children_3799 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_130) (PatternContext.evidence raw19_six_checked_131))
theorem raw19_chunk_evidence_3798 : raw19UniformArc24Context3798.E raw19ChunkNode3798 :=
  PatternContext.step (ctx:=raw19UniformArc24Context3798) raw19_chunk_children_3798 (refinementEvidence_singleton raw19_chunk_evidence_3799)
theorem raw19_chunk_evidence_3401 : raw19UniformArc24Context3401.E raw19ChunkNode3401 :=
  PatternContext.step (ctx:=raw19UniformArc24Context3401) raw19_chunk_children_3401 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_128) (PatternContext.evidence raw19_six_checked_129))
theorem raw19_chunk_evidence_3400 : raw19UniformArc24Context3400.E raw19ChunkNode3400 :=
  PatternContext.step (ctx:=raw19UniformArc24Context3400) raw19_chunk_children_3400 (refinementEvidence_singleton raw19_chunk_evidence_3401)
theorem raw19_chunk_evidence_3399 : raw19UniformArc24Context3399.E raw19ChunkNode3399 :=
  PatternContext.step (ctx:=raw19UniformArc24Context3399) raw19_chunk_children_3399 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3400) (PatternContext.evidence raw19_six_checked_96)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_97) (PatternContext.evidence raw19_six_checked_98))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_99) (PatternContext.evidence raw19_six_checked_100)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_101) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_102) (PatternContext.evidence raw19_six_checked_103))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_104) (PatternContext.evidence raw19_six_checked_105)) (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3798) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_106) (PatternContext.evidence raw19_six_checked_107)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_108) (refinementEvidence_singleton raw19_chunk_evidence_3923)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_109) (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3984) (PatternContext.evidence raw19_six_checked_110)))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_111) (refinementEvidence_singleton raw19_chunk_evidence_4077)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_112) (PatternContext.evidence raw19_six_checked_113))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_4170) (PatternContext.evidence raw19_six_checked_114)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_115) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_116) (PatternContext.evidence raw19_six_checked_117))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_118) (PatternContext.evidence raw19_six_checked_119)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_120) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_121) (PatternContext.evidence raw19_six_checked_122)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_123) (PatternContext.evidence raw19_six_checked_124)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_125) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_126) (PatternContext.evidence raw19_six_checked_127)))))))
theorem raw19_chunk_evidence_3398 : raw19UniformArc24Context3398.E raw19ChunkNode3398 :=
  PatternContext.step (ctx:=raw19UniformArc24Context3398) raw19_chunk_children_3398 (refinementEvidence_singleton raw19_chunk_evidence_3399)
theorem raw19_chunk_evidence_3397 : raw19UniformArc24Context3397.E raw19ChunkNode3397 :=
  PatternContext.step (ctx:=raw19UniformArc24Context3397) raw19_chunk_children_3397 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3398) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_86) (PatternContext.evidence raw19_six_checked_87))) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_88) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_89) (PatternContext.evidence raw19_six_checked_90)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_91) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_92) (PatternContext.evidence raw19_six_checked_93))) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_94) (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_5249) (PatternContext.evidence raw19_six_checked_95)))))
theorem raw19_chunk_evidence_3247 : raw19UniformArc24Context3247.E raw19ChunkNode3247 :=
  PatternContext.step (ctx:=raw19UniformArc24Context3247) raw19_chunk_children_3247 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_84) (PatternContext.evidence raw19_six_checked_85))
theorem raw19_chunk_evidence_3246 : raw19UniformArc24Context3246.E raw19ChunkNode3246 :=
  PatternContext.step (ctx:=raw19UniformArc24Context3246) raw19_chunk_children_3246 (refinementEvidence_singleton raw19_chunk_evidence_3247)
theorem raw19_chunk_evidence_3004 : raw19UniformArc24Context3004.E raw19ChunkNode3004 :=
  PatternContext.step (ctx:=raw19UniformArc24Context3004) raw19_chunk_children_3004 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_82) (PatternContext.evidence raw19_six_checked_83))
theorem raw19_chunk_evidence_3003 : raw19UniformArc24Context3003.E raw19ChunkNode3003 :=
  PatternContext.step (ctx:=raw19UniformArc24Context3003) raw19_chunk_children_3003 (refinementEvidence_singleton raw19_chunk_evidence_3004)
theorem raw19_chunk_evidence_2923 : raw19UniformArc24Context2923.E raw19ChunkNode2923 :=
  PatternContext.step (ctx:=raw19UniformArc24Context2923) raw19_chunk_children_2923 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_80) (PatternContext.evidence raw19_six_checked_81))
theorem raw19_chunk_evidence_2922 : raw19UniformArc24Context2922.E raw19ChunkNode2922 :=
  PatternContext.step (ctx:=raw19UniformArc24Context2922) raw19_chunk_children_2922 (refinementEvidence_singleton raw19_chunk_evidence_2923)
theorem raw19_chunk_evidence_1666 : raw19UniformArc24Context1666.E raw19ChunkNode1666 :=
  PatternContext.step (ctx:=raw19UniformArc24Context1666) raw19_chunk_children_1666 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_78) (PatternContext.evidence raw19_six_checked_79))
theorem raw19_chunk_evidence_1665 : raw19UniformArc24Context1665.E raw19ChunkNode1665 :=
  PatternContext.step (ctx:=raw19UniformArc24Context1665) raw19_chunk_children_1665 (refinementEvidence_singleton raw19_chunk_evidence_1666)
theorem raw19_chunk_evidence_792 : raw19UniformArc24Context792.E raw19ChunkNode792 :=
  PatternContext.step (ctx:=raw19UniformArc24Context792) raw19_chunk_children_792 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_76) (PatternContext.evidence raw19_six_checked_77))
theorem raw19_chunk_evidence_791 : raw19UniformArc24Context791.E raw19ChunkNode791 :=
  PatternContext.step (ctx:=raw19UniformArc24Context791) raw19_chunk_children_791 (refinementEvidence_singleton raw19_chunk_evidence_792)
theorem raw19_chunk_evidence_699 : raw19UniformArc24Context699.E raw19ChunkNode699 :=
  PatternContext.step (ctx:=raw19UniformArc24Context699) raw19_chunk_children_699 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_74) (PatternContext.evidence raw19_six_checked_75))
theorem raw19_chunk_evidence_698 : raw19UniformArc24Context698.E raw19ChunkNode698 :=
  PatternContext.step (ctx:=raw19UniformArc24Context698) raw19_chunk_children_698 (refinementEvidence_singleton raw19_chunk_evidence_699)
theorem raw19_chunk_evidence_589 : raw19UniformArc24Context589.E raw19ChunkNode589 :=
  PatternContext.step (ctx:=raw19UniformArc24Context589) raw19_chunk_children_589 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_72) (PatternContext.evidence raw19_six_checked_73))
theorem raw19_chunk_evidence_588 : raw19UniformArc24Context588.E raw19ChunkNode588 :=
  PatternContext.step (ctx:=raw19UniformArc24Context588) raw19_chunk_children_588 (refinementEvidence_singleton raw19_chunk_evidence_589)
theorem raw19_chunk_evidence_528 : raw19UniformArc24Context528.E raw19ChunkNode528 :=
  PatternContext.step (ctx:=raw19UniformArc24Context528) raw19_chunk_children_528 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_70) (PatternContext.evidence raw19_six_checked_71))
theorem raw19_chunk_evidence_527 : raw19UniformArc24Context527.E raw19ChunkNode527 :=
  PatternContext.step (ctx:=raw19UniformArc24Context527) raw19_chunk_children_527 (refinementEvidence_singleton raw19_chunk_evidence_528)
theorem raw19_chunk_evidence_403 : raw19UniformArc24Context403.E raw19ChunkNode403 :=
  PatternContext.step (ctx:=raw19UniformArc24Context403) raw19_chunk_children_403 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_68) (PatternContext.evidence raw19_six_checked_69))
theorem raw19_chunk_evidence_402 : raw19UniformArc24Context402.E raw19ChunkNode402 :=
  PatternContext.step (ctx:=raw19UniformArc24Context402) raw19_chunk_children_402 (refinementEvidence_singleton raw19_chunk_evidence_403)
theorem raw19_chunk_evidence_5 : raw19UniformArc24Context5.E raw19ChunkNode5 :=
  PatternContext.step (ctx:=raw19UniformArc24Context5) raw19_chunk_children_5 (refinementEvidence_append (PatternContext.evidence raw19_six_checked_66) (PatternContext.evidence raw19_six_checked_67))
theorem raw19_chunk_evidence_4 : raw19UniformArc24Context4.E raw19ChunkNode4 :=
  PatternContext.step (ctx:=raw19UniformArc24Context4) raw19_chunk_children_4 (refinementEvidence_singleton raw19_chunk_evidence_5)
theorem raw19_chunk_evidence_3 : raw19UniformArc24Context3.E raw19ChunkNode3 :=
  PatternContext.step (ctx:=raw19UniformArc24Context3) raw19_chunk_children_3 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_4) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_21) (PatternContext.evidence raw19_six_checked_22))) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_23) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_24) (PatternContext.evidence raw19_six_checked_25)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_26) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_27) (PatternContext.evidence raw19_six_checked_28))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_29) (PatternContext.evidence raw19_six_checked_30)) (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_402) (PatternContext.evidence raw19_six_checked_31))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_32) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_33) (refinementEvidence_singleton raw19_chunk_evidence_527))) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_34) (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_588) (PatternContext.evidence raw19_six_checked_35)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_36) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_37) (refinementEvidence_singleton raw19_chunk_evidence_698))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_38) (PatternContext.evidence raw19_six_checked_39)) (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_791) (PatternContext.evidence raw19_six_checked_40)))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_41) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_42) (PatternContext.evidence raw19_six_checked_43))) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_44) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_45) (PatternContext.evidence raw19_six_checked_46)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_47) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_48) (PatternContext.evidence raw19_six_checked_49))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_50) (PatternContext.evidence raw19_six_checked_51)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_52) (PatternContext.evidence raw19_six_checked_53))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_54) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_55) (PatternContext.evidence raw19_six_checked_56))) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_57) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_58) (PatternContext.evidence raw19_six_checked_59)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_60) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_61) (PatternContext.evidence raw19_six_checked_62))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_63) (PatternContext.evidence raw19_six_checked_64)) (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_1665) (PatternContext.evidence raw19_six_checked_65)))))))
theorem raw19_chunk_evidence_2 : raw19UniformArc24Context2.E raw19ChunkNode2 :=
  PatternContext.step (ctx:=raw19UniformArc24Context2) raw19_chunk_children_2 (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3) (PatternContext.evidence raw19_six_checked_20))
theorem raw19_chunk_evidence_1 : raw19UniformArc24Context1.E raw19ChunkNode1 :=
  PatternContext.step (ctx:=raw19UniformArc24Context1) raw19_chunk_children_1 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_2) (PatternContext.evidence raw19_six_checked_1)) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_2) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_3) (PatternContext.evidence raw19_six_checked_4)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_5) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_6) (PatternContext.evidence raw19_six_checked_7))) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_8) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_9) (PatternContext.evidence raw19_six_checked_10))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_six_checked_11) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_12) (PatternContext.evidence raw19_six_checked_13))) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_14) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_15) (refinementEvidence_singleton raw19_chunk_evidence_2922)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3003) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_16) (PatternContext.evidence raw19_six_checked_17))) (refinementEvidence_append (PatternContext.evidence raw19_six_checked_18) (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3246) (PatternContext.evidence raw19_six_checked_19))))))
theorem raw19_chunk_evidence_0 : raw19UniformArc24Context0.E raw19ChunkNode0 :=
  PatternContext.step (ctx:=raw19UniformArc24Context0) raw19_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3397) (PatternContext.evidence raw19_six_checked_0)))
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
