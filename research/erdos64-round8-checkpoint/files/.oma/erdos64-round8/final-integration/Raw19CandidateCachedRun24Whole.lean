import RankInputs19
import ParityPrune
import PackedHybridCandidateRunCore
import CandidateParity
import CachedWordCore
import PoolInputs19

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
abbrev raw19EdgeValues : List (ℕ×ℕ) := rawPatch19.target.edges
theorem raw19_edge_values : rawPatch19.target.edges=raw19EdgeValues := rfl

def raw19ChunkTargets : List NextTarget := []
def raw19ChunkPrune : PartialState (Fin 48) → Bool :=
  parityArcPrune (patchParityAnchor rawPatch19 rawPatch19_positive) raw19CompactLengthOracle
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

end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open SimpleGraph
def raw19Word24Stage : HybridStage 48 := ⟨raw19EdgeValues,raw19ChunkTargets,cachedFoldLeaf (n:=48) raw19PooledWords raw19ChunkTargets raw19EdgeValues,(fun _ _ _ h => cachedFoldLeaf_sound raw19_pool_checked h),raw19ChunkPrune,9,(foldParityCandidates (cachedFoldLeaf raw19PooledWords raw19ChunkTargets raw19EdgeValues) (patchParityAnchor rawPatch19 rawPatch19_positive) raw19CompactLengthOracle),(foldParityCandidates_eq (cachedFoldLeaf raw19PooledWords raw19ChunkTargets raw19EdgeValues) (patchParityAnchor rawPatch19 rawPatch19_positive) raw19CompactLengthOracle)⟩
def raw19Word24Context0 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport0,raw19ChunkRefFace0,raw19ChunkPlan1,packedAssignment 0xfffffffffffffef187⟩
def raw19Word24Context1 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport1,raw19ChunkRefFace1,raw19ChunkPlan2,packedAssignment 0xfffffffffffffef187⟩
def raw19Word24Context2 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport2,raw19ChunkRefFace2,raw19ChunkPlan3,packedAssignment 0xfffffffffffffef187⟩
def raw19Word24Context3 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport3,raw19ChunkRefFace3,raw19ChunkPlan4,packedAssignment 0x67fffffffffffef187⟩
def raw19Word24Context3397 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport1,raw19ChunkRefFace1,raw19ChunkPlan2,packedAssignment 0x23fffffffffffef187⟩
def raw19Word24Context3398 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport2,raw19ChunkRefFace2,raw19ChunkPlan3,packedAssignment 0x23fffffffffffef187⟩
def raw19Word24Context3399 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport3,raw19ChunkRefFace3,raw19ChunkPlan4,packedAssignment 0x23fffffffffffef187⟩
def raw19RunJobs0 : Fin 1 → List ℕ := ![[0x1fe]]
def raw19RunJobs1 : Fin 17 → List ℕ := ![[0x2d2bc5e0c462318d0f47a3d28bc,0x6a372411c924b190a,0x251280804062083d1ccb],[0x251280804060c83d1d0d,0xb3da9249249248b85d214b,0x81c051c2b470ac944a214c],[0x20100804100804020301832190b85d394e,0x2010080410080b85cb85d294f],[0x1a8d46e37241208e4724924964b3157,0xcf3c0958,0xcf2e095a,0xcf2c095b,0x723a098d,0x6c36098e],[0x2010080410080b85c723a2990,0x2011c8e8723a1991,0x80c0c562b158ac944a2199],[0x3e9f8fa7e119a,0xfa7e099c,0xd068099d,0xfa81048211a5,0x128944a0da8,0xd86c360da9,0x1a0d0680dcf,0x9048240dd0],[0x804f47a3d9f0f67c21d2,0x6c3609db,0xca6609dc,0xca6609de,0xca6609df,0x6633598cd11e7,0xc46c360dea],[0xc448240deb,0x624d5a4d211f6,0x1893209f7,0x140c030200804020da74249c2713d3c9f3e11],[0x341a0d068341a0d068341a0d068341a0d3e12,0x48241209048241a1d],[0x604128944a251a1e,0x60462b199cce1a20,0x21f160a29,0x24048240e2c,0x2401a0d0e2d,0x2814a552b1238],[0x128944a251239],[0x68341a0d068341a0d068341a0d06aec1a0d0b8342e0d0b85c1a0d625f],[0x7840a253028180a060181006044985d27210bc8c2f220b85d02816260],[0xc0825128944a251e6b,0x68360a0d068341a0d226e],[0xac568e15c012291832f97ec02e7a,0xac568e15c012291832f97ec02e7b],[0x150a8542a150a80f081d0e8c7638140c05031d0e8030200c089339a4c5273901ce3e7339c7267348ead],[0x2f57b615ed9a0e03024785307b6cc102813ebc]]
def raw19RunJobs2 : Fin 1 → List ℕ := ![[0x2ef]]
def raw19RunJobs3 : Fin 32 → List ℕ := ![[0x17cbe5f2f8984d389b17cbe26130984c5e2f33d9f379d178bc4e279389e4e27cc6733b7c00],[0x4a248266530984262f164b2590904824293cb0],[0x24c99140a05226168b45a2928fe],[0x4a64a2665b0d86262f168b45a0d86c36293cbf],[0x24f193c9e45226349a4d2292901,0x40201008040201008040228bc],[0x804020100804020100804020100804023ccb],[0x10080402010080402010080402310d],[0x18100604018100604018100604018100604018100604018100604613f],[0x6040181006040181006040181006043940],[0x181006040181006040181006040181006040181006045142],[0x3b1d8ea753b9dcf0782143],[0x28180a06028180a06028180a06028180a06028180a06514b],[0x241208e4724924964b214c],[0x28180a06028180a06028180a06028180a06028180a06028180a06614e],[0xa06028180a06028180a06028180a06394f],[0xfa6d3299140a050280fa6c3e260f8b43e2d0f8b43f2f515a],[0x3e9b2d96c2412090482a150a8543f2d395b],[0xa25360b04361b0d86c763b1d8eca2533981,0xa253160b0a2531982],[0x3b1d8ea753b9dcf0782184,0x1e10078401e10078401e10078401e10398d],[0x1a8d46e37118e,0x1e10078401e10078401e10078401e103990,0x2a954ac561191],[0x241208e4724924964b2199,0xa0522d96c2412090482a150a854a052399c],[0xa052160b0a052199d,0x2a954ac5611c3,0x301809c4,0xae582b960ae5819cf,0x3c1e09d0,0x2a954ac5611d2],[0x1a8d46e3711db,0x984d09dc,0x984d26134984d19de,0x301809df,0x1a8d46e3711ea,0x3c1e09eb,0xc06030181211],[0x402010081212,0x3c1e0f0783c1e1a1d,0x582c64320fe7f1a1e,0x30180c06030181a20],[0x85c4a21171229,0xf0783c1e122c,0x40201008122d],[0x2010080402010080402010080402010083e5f],[0x402010080402010080402010080402013e60],[0x4824150a84824150a96cb64e27c6cfe7f3e6b],[0x2010080402010080402010080402010083e6e,0x10e8ac32270d8a42a2318267a],[0x1008040201008040201267b],[0x100804020100804020100804020100804020100804020100804020166ad],[0x100804020100804020100804020100804020100804020156bc]]
def raw19RunJobs4 : Fin 9 → List ℕ := ![[0x5e0c4623104824323d20bc,0x6434219088846190a,0x2083d08cb,0xc83d090d,0xb85d094b,0x8a45094c],[0x32190b85d114e,0x5d85cb85d114f,0x190c868342190c8442221108c463157,0x12a950958,0xcf3d095a],[0xce9a095b,0x723a098d,0x6633098e,0xb85c723a1190,0x1c8e8723a1191,0x8a450999,0x1349a099c,0xfa7e099d,0x4aa55048211a5],[0x1148a450da8,0xcc66330da9,0x1e8f67c0dcf,0x8c46230dd0,0x127a04824f67c19d2,0x663309db,0xca6609de,0xca6609df],[0xc466330dea,0xc446230deb,0x140c030200804020da74249c2713d3c9f3e11],[0x30180c06030180c06030180c06030180c3e12,0x46231188c46231a1d],[0x60462b19a2d11a20,0x24046230e2c,0x240180c0e2d],[0x6030180c06030180c06030180c062ec180c5d031740c0b85c180c625f],[0x60320a0c06030180c226e]]
def raw19RunJobs5 : Fin 23 → List ℕ := ![[0x2412090486432804002412190c864329e4f8f0788040341a03c1e325924e27c767f3e7c00],[0x2412196502432194e164b2590904824293cb0],[0x1209140a012191e0b45a2928fe],[0x2412196582432194e968b45a0d86c36293cbf],[0x12093c9e412191e1a4d2292901,0x40201008040201008040228bc],[0x804020100804020100804020100804023ccb],[0x10080402010080402010080402310d],[0x18100604018100604018100604018100604018100604018100604613f],[0x6040181006040181006040181006043940],[0x181006040181006040181006040181006040181006045142],[0x4c2612c964ba5ed9092143],[0x28180a06028180a06028180a06028180a06028180a06514b],[0x2190c8442221108c46214c],[0x28180a06028180a06028180a06028180a06028180a06028180a06614e],[0xa06028180a06028180a06028180a06394f],[0x48241209140a050280482432191e0f03e2d0f8b43ea0515a],[0x1209048242412090482a150a8543ea0395b],[0x120904824361b0d86c763b1d8eca2533981,0x1209160b0a2531982],[0x4c2612c964ba5e136e2184,0x2cb080985,0x1e10078401e10078401e10078401e10398d],[0x190c86834118e,0x1e10078401e10078401e10078401e103990],[0x2190c8442221108c462199,0x1209048242412090482a150a854a052399c],[0x1209160b0a052199d,0x2116b09c6,0xae582b960ae5819cf,0x3a1d09d0,0x190c8683411db],[0x984d26134984d19de,0x190c8683411ea,0x3a1d09eb,0x3a1d0e8743a1d1a1d,0xe8743a1d122c]]
def raw19ChunkNode3399 : AssignmentTree 48 := raw19Word24Context3399.node (raw19Word24Context3399.runTrees raw19RunJobs5)
def raw19ChunkNode3398 : AssignmentTree 48 := raw19Word24Context3398.node [raw19ChunkNode3399]
def raw19ChunkNode3397 : AssignmentTree 48 := raw19Word24Context3397.node ([raw19ChunkNode3398]++(raw19Word24Context3397.runTrees raw19RunJobs4))
def raw19ChunkNode3 : AssignmentTree 48 := raw19Word24Context3.node (raw19Word24Context3.runTrees raw19RunJobs3)
def raw19ChunkNode2 : AssignmentTree 48 := raw19Word24Context2.node ([raw19ChunkNode3]++(raw19Word24Context2.runTrees raw19RunJobs2))
def raw19ChunkNode1 : AssignmentTree 48 := raw19Word24Context1.node ([raw19ChunkNode2]++(raw19Word24Context1.runTrees raw19RunJobs1))
def raw19ChunkNode0 : AssignmentTree 48 := raw19Word24Context0.node ([raw19ChunkNode1]++([raw19ChunkNode3397]++(raw19Word24Context0.runTrees raw19RunJobs0)))
theorem raw19_chunk_root_eq : raw19ChunkNode0.assignment=raw19ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel

theorem raw19_chunk_children_0 : raw19Word24Context0.c raw19ChunkNode0.children=true := by decide +kernel
theorem raw19_chunk_children_1 : raw19Word24Context1.c raw19ChunkNode1.children=true := by decide +kernel
theorem raw19_chunk_children_2 : raw19Word24Context2.c raw19ChunkNode2.children=true := by decide +kernel
theorem raw19_chunk_children_3 : raw19Word24Context3.c raw19ChunkNode3.children=true := by decide +kernel
theorem raw19_chunk_children_3397 : raw19Word24Context3397.c raw19ChunkNode3397.children=true := by decide +kernel
theorem raw19_chunk_children_3398 : raw19Word24Context3398.c raw19ChunkNode3398.children=true := by decide +kernel
theorem raw19_chunk_children_3399 : raw19Word24Context3399.c raw19ChunkNode3399.children=true := by decide +kernel
theorem raw19_run_checked_0 : ∀i : Fin 1,raw19Word24Context0.check (raw19RunJobs0 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw19_run_checked_1 : ∀i : Fin 17,raw19Word24Context1.check (raw19RunJobs1 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw19_run_checked_2 : ∀i : Fin 1,raw19Word24Context2.check (raw19RunJobs2 i)=true := by
  intro i
  fin_cases i
  decide +kernel
theorem raw19_run_checked_3 : ∀i : Fin 32,raw19Word24Context3.check (raw19RunJobs3 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw19_run_checked_4 : ∀i : Fin 9,raw19Word24Context3397.check (raw19RunJobs4 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw19_run_checked_5 : ∀i : Fin 23,raw19Word24Context3399.check (raw19RunJobs5 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw19_chunk_evidence_3399 : raw19Word24Context3399.E raw19ChunkNode3399 :=
  PatternContext.step (ctx:=raw19Word24Context3399) raw19_chunk_children_3399 (raw19Word24Context3399.runEvidence raw19_run_checked_5)
theorem raw19_chunk_evidence_3398 : raw19Word24Context3398.E raw19ChunkNode3398 :=
  PatternContext.step (ctx:=raw19Word24Context3398) raw19_chunk_children_3398 (refinementEvidence_singleton raw19_chunk_evidence_3399)
theorem raw19_chunk_evidence_3397 : raw19Word24Context3397.E raw19ChunkNode3397 :=
  PatternContext.step (ctx:=raw19Word24Context3397) raw19_chunk_children_3397 (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3398) (raw19Word24Context3397.runEvidence raw19_run_checked_4))
theorem raw19_chunk_evidence_3 : raw19Word24Context3.E raw19ChunkNode3 :=
  PatternContext.step (ctx:=raw19Word24Context3) raw19_chunk_children_3 (raw19Word24Context3.runEvidence raw19_run_checked_3)
theorem raw19_chunk_evidence_2 : raw19Word24Context2.E raw19ChunkNode2 :=
  PatternContext.step (ctx:=raw19Word24Context2) raw19_chunk_children_2 (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3) (raw19Word24Context2.runEvidence raw19_run_checked_2))
theorem raw19_chunk_evidence_1 : raw19Word24Context1.E raw19ChunkNode1 :=
  PatternContext.step (ctx:=raw19Word24Context1) raw19_chunk_children_1 (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_2) (raw19Word24Context1.runEvidence raw19_run_checked_1))
theorem raw19_chunk_evidence_0 : raw19Word24Context0.E raw19ChunkNode0 :=
  PatternContext.step (ctx:=raw19Word24Context0) raw19_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3397) (raw19Word24Context0.runEvidence raw19_run_checked_0)))
theorem raw19_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch19.target.vertexCount rawPatch19.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw19ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune raw19ChunkSupport0 raw19ChunkPlan0 raw19ChunkNode0 := raw19_chunk_evidence_0
  rw [←raw19_edge_values] at hcert
  exact rawPatch_transition_of_parityArcEvidence avoid cover rawPatch19 rawPatch19_positive
    raw19FastOracle raw19CompactLengthOracle
    raw19_fast_oracle_valid raw19_compact_length_summary
    raw19ChunkTargets raw19ChunkSupport0 raw19ChunkPlan0 raw19ChunkNode0
    raw19_chunk_root_support raw19_chunk_root_eq raw19_chunk_plan_valid raw19_chunk_plan_faces hcert f

#print axioms raw19_chunked_transition
end FullTurnCertificate
