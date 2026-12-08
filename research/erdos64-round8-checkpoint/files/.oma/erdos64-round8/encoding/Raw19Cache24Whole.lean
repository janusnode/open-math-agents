import RankInputs19
import ArcPruneLiteral
import PackedCachedHybrid

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
abbrev raw19EdgeValues : List (ℕ×ℕ) := rawPatch19.target.edges
theorem raw19_edge_values : rawPatch19.target.edges=raw19EdgeValues := rfl

def raw19ChunkTargets : List NextTarget := []
def raw19ChunkPrune : PartialState (Fin 48) → Bool :=
  literalArcPrune raw19CompactLengthOracle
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

def raw19PooledWords : List (List ℕ) := [[0xfdb72f1851030810144da358,0x3f2e181f79d7191c61440c204040c,0x3f2e181f79d71bbc61440c204040c,0x3f51369b71d7aebc61440c204040c,0x3f51369b71d7b3bc61440c204040c,0x3f2e181f79d72ebc61440c204040c,0x3f2e181f79d733bc61440c204040c,0xfdbcef1851030810144da358,0x3f51369b71de991c61440c204040c,0x3f2ca248ea39259a7a040c204040c,0xfdbbaf1851030810144da358,0xffa64718510308c3628f9358,0x3f51349140fe881c61440c204040c,0x3f51349140fe991c61440c204040c,0xffa20718510308c3628f9358,0x3f51369b71dd2ebc61440c204040c],[0x3f51369b71dd33bc61440c204040c,0xfc928b8607ded33bc61c8358,0x3f51369b7239259a7a040c204040c,0xfde76ebc61440c20402e181f3d8,0xfde773bc61440c20402e181f3d8,0x3f2e181f79d7259a7a040c204040c,0xfde92388d3020402e181f358,0x3fde234e11c,0x3f2e181f7b9e991c61440c204040c,0x3f2ca248eb99259a7a040c204040c,0xfdb9669e81030810144da358,0x3f2e181f7a39259a7a040c204040c,0xfde76388d3020402e181f358,0x3f51369b739e881c61440c204040c,0x3f51369b739e991c61440c204040c,0x3f5136aeb6caeaa67a040c204040c],[0xff4baf1851030810144da358,0xff4cef18510308c3628f5358,0xfde7659a7a040c20402e181f3d8,0x3f513491439e881c61440c204040c,0x3f513491439e991c61440c204040c,0x3f2ca2481d9e9140f38d30204040c,0x3f2ca2481d9eb992388d30204040c,0xffa64718510308c34e3d0358,0x3f51369bda39259a7a040c204040c,0x3f51369b71dbc61d961759504040c,0xff4cef1851030810144da358,0x3f4936b711c,0x3f51369b71d9259a7a040c204040c,0x3f2e181f79d71b92388d30204040c,0xff69669e81030810144da358,0xffa20718510308c362e39358],[0xffa64718510308c362e39358,0x3f4b569311c,0x3f51369b923e881c61440c204040c,0x3f513491e39e881c61440c204040c,0x3f51369be39e881c61440c204040c,0x3f51369b923e991c61440c204040c,0x3f513491e39e991c61440c204040c,0x3f51369be39e991c61440c204040c,0xff4baf18510308c3628f5358,0x3f51349140fd2ebc61440c204040c,0x3f51349140fd33bc61440c204040c,0x3f51369b71d7a59a7a040c204040c,0x3f2ca248eb9e259a7a040c204040c,0x3f2ca2481c6bd140f38d30204040c,0xfc31051afb9140f38d302358,0xfd1cef1851030810144d2358],[0xfde77788d3020402e181f358,0xfded2ebc61440c20402e181f3d8,0x3f5136a5923e881c61440c204040c,0x3f5136b7923e881c61440c204040c,0x3f5136a5939e881c61440c204040c,0x3f5134b7e39e881c61440c204040c,0x3f5136b7e39e881c61440c204040c,0x3f5136a5923e991c61440c204040c,0x3f5136b7923e991c61440c204040c,0x3f5136a5939e991c61440c204040c,0x3f5134b7e39e991c61440c204040c,0x3f5136b7e39e991c61440c204040c,0x3f51369b735d2ebc61440c204040c,0x3f51369b735d33bc61440c204040c,0x3f2ca2481c6beed2388d30204040c,0x3f2ca2481c6bf3d2388d30204040c],[0x3f51369bd2ebc61d961759504040c,0x3f2e181fd2ebc61d961759504040c,0x3f51369bd33bc61d961759504040c,0x3f2e181fd33bc61d961759504040c,0x3f2e181fe0f4191c61440c204040c,0x3f2e181f923e991c61440c204040c,0x3f2e181fe39e991c61440c204040c,0x3f2e181f7b5d2ebc61440c204040c,0x3f2e181f7b5d33bc61440c204040c,0x3f51369b7359259a7a040c204040c,0x3f2e181f7b59259a7a040c204040c,0x3f51369b7379259a7a040c204040c,0x3f2ca2481c6bee40f38d30204040c,0x3f2ca2481c6bf340f38d30204040c,0x3f2ca2481d9eb9e2388d30204040c,0x3f5565d867a8e49669e810308140c],[0xff4baf1851030810144d2358,0xfdc92388d30204051369b358,0xfdf9669e810308100b860358,0xfdcd2ebc61440c204051369b3d8,0x3fdb788d38f19c,0x3f513491435d2ebc61440c204040c,0x3f513491435d33bc61440c204040c,0x3f5134aeb6caeaa67a040c204040c,0x3f2ca2481d9eb9e0f38d30204040c,0x3f51369b71d79f92388d30204040c,0xfc928b8607de773bc61c8358,0xfc204051369bde48e234c358,0xfc20402ca248eb98e234c358,0xff4baf18510308c34e3d0358,0xff4cef18510308c34e3d0358,0xff4cef1851030810144d2358],[0xfdce991c61440c204051369b3d8,0xff5d2ebc61440c204051369b3d8,0xfdcd33bc61440c204051369b3d8,0x3fe3788d38f19c,0x3f2e1837e0f4191c61440c204040c,0x3f2e1825923e991c61440c204040c,0x3f2e1837923e991c61440c204040c,0x3f2e1825939e991c61440c204040c,0x3f2e1837e39e991c61440c204040c,0x3f2e181fda39259a7a040c204040c,0x3f2ca2481c6bdd7b538d30204040c,0x3f2ca2481c6beed3538d30204040c,0x3f2ca2481c6bf3d3538d30204040c,0x3f513491d2ebc61d961759504040c,0x3f513491d33bc61d961759504040c,0x3f2e181f79d71be9961759504040c],[0x3f51349140f38d8b9e8824a2c040c,0x3fa279a592388d38f4191c614440c,0x3fd1a5124cd,0xfd5597619e9c6da4d4001358,0xfce3628dd71b69349140f358,0xfce3628f571b69349140f358,0xfcf38d8a375c6da4d2450358,0xfdeda388d3020402e181f358,0xffa20718510308c34e3f9358,0xffa64718510308c34e3f9358,0xffa20718510308c34ee39358,0xffa64718510308c34ee39358,0xff9e991c61440c204051369b3d8,0x3f4b669311c,0x3f4b769311c,0x3f4936b611c],[0x3f476d5a4d219c,0x3fdd24da6f619c,0x3f4524dadf619c,0x3f49369bbc61d941129c,0x3f693491bc61d971b29c,0x3f5002ca248eb9e3729c,0x3f8e496084b28923a29c,0x3fe6496084b28923a29c,0x3f8e4de084b28923a29c,0x3f51369bdb79259a7a040c204040c,0x3f2ca248eb9e3740f38d30204040c,0x3f5136b3bc61d9ea388d30204040c,0x3f2ca2481c6bdd73588d30204040c,0x3f2ca2481c6bdd7b588d30204040c,0x3f2ca2481c6beed3588d30204040c,0x3f2ca2481c6bf3d3588d30204040c],[0x3f30d38f4114936b3bc61440c240c,0xfc100b8607dedb738d302358,0xfc100b8607deda388d302358,0xfc4146bf375ed8e34c083358,0xfd504051369be7a6585d6358,0xfd35002ca248ea39256da358,0xff792388d30204051369b358,0xfdc64718510308c3628dd358,0xfdf8212ca248ea392575e358,0xfddbaf18510308c34ed9e358,0xff7e0f38d3020402e181f358,0xfdedb738d3020402e181f358,0xff792388d3020402e181f358,0xff4baf18510308c34e3f5358,0xff4cef18510308c34e3f5358,0xfde76f18510308c34edb5358],[0xff4baf18510308c34edb5358,0xff4cef18510308c34edb5358,0xff4baf18510308c362db5358,0xfc928b0144da6f5d33bc61c83d8,0xff5d2ebc61440c20405134913d8,0xff5d33bc61440c20405134913d8,0xff5d2ebc61440c20402e181f3d8,0xff5d33bc61440c20402e181f3d8,0xfdeda59a7a040c20402e181f3d8,0xff9e991c61440c20405136b83d8,0x3f8b738d11c,0x3f3b788d11c,0x3fd524da6f619c,0x3f4524dadf819c,0x3f5134aaaecb6ebc61440c204040c,0x3f5134b7db5d2ebc61440c204040c],[0x3f5134b7db5d33bc61440c204040c,0x3f2e181f7b79259a7a040c204040c,0x3f51369b735da59a7a040c204040c,0x3f2e181f7b5da59a7a040c204040c,0x3f535d2eb6caeaa67a040c204040c,0x3f51369b71d79fd8f38d30204040c,0x3f51369b71d7b5d8f38d30204040c,0x3f51369b71d7b7e0f38d30204040c,0x3f2ca2481d9e9b71d88d30204040c,0x3f2ca248eb9e3792388d30204040c,0x3f2e181f79d735da388d30204040c,0x3f51369b71d7b5da388d30204040c,0x3f5134b5d2ebc61d961759504040c,0x3f5134b5d33bc61d961759504040c,0x3f51349140f3b9e9961759504040c,0x3f5565d867ae789669e810308140c],[0x3f5565d864723ae788e234c08140c,0x3fa279a592388d3b9e881c614440c,0x3fe1a5124cd,0xfca2c051369bdf8e7a209358,0xfce362d9d71b69349140f358,0xfce3628e471b69349140f358,0xfce362db571b69349140f358,0xfcf38d8b675c6da4d2450358,0xfda6eebc61c824a2c0513358,0xfd65d867ae51493500055358,0xfd35002ca248ea391c6da358,0xfd35002ca248ea3925d9a358,0xfddbaf18510308c3628dc358,0xfddcef18510308c3628dc358,0xfddbaf18510308c362d9c358,0xfddcef18510308c362d9c358],[0xfdebaf18510308c3628dd358,0xfdccef18510308c3628dd358,0xfdecef18510308c3628dd358,0xfdebaf18510308c362d9d358,0xfdccef18510308c362d9d358,0xfdecef18510308c362d9d358,0xfddbaf18510308c3628de358,0xfddcef18510308c3628de358,0xfdf8212ca248eb98a391e358,0xfddbaf18510308c362d9e358,0xfdf8212ca248ea3925d9e358,0xfdedb788d3020402e181f358,0xfde76ebc61c824a2e181f358,0xfe7a04146bdb71dda4966358,0xfe7a04146bdb6b5da4966358,0xfe7a04146bdb735da4966358],[0xfe81051afb9c75e9259a7358,0xfe81051afb9c6f69259a7358,0xfe81051afb9c7769259a7358,0xfdc76f18510308c3628f5358,0xfde76f18510308c3628f5358,0xfdc76f18510308c362db5358,0xfde76f18510308c362db5358,0xff9e991c61440c20405134913d8,0xfd65410144da6f7e39e996173d8,0xff5d2ebc61440c20405136b63d8,0xfdde7a64718510308100b8607de458,0xff8e7a64718510308100b8607de458,0xfddd74baf18510308100b8607de458,0xfddd74cef18510308100b8607de458,0x3f6b649311c,0x3f477d9a4d219c],[0x3f4b7d9b69319c,0x3f4b7e1b69319c,0x3fd924da6f519c,0x3fdd24da6f819c,0x3f435db788d38f21c,0x3f437db569349121c,0x3fdb749369b73521c,0x3fe1149369bdb721c,0x3f84b28923ae7821c,0x3f8212ca248eb9e3729c,0x3f5136aaaecb6ebc61440c204040c,0x3f51369b923d2ebc61440c204040c,0x3f5136a5923d2ebc61440c204040c,0x3f5136b7923d2ebc61440c204040c,0x3f5136a5935d2ebc61440c204040c,0x3f513491db5d2ebc61440c204040c],[0x3f51369bdb5d2ebc61440c204040c,0x3f5136b7db5d2ebc61440c204040c,0x3f51369b923d33bc61440c204040c,0x3f5136a5923d33bc61440c204040c,0x3f5136b7923d33bc61440c204040c,0x3f5136a5935d33bc61440c204040c,0x3f513491db5d33bc61440c204040c,0x3f51369bdb5d33bc61440c204040c,0x3f5136b7db5d33bc61440c204040c,0x3f2e181fdb79259a7a040c204040c,0x3f5134b5db79259a7a040c204040c,0x3f2e181f79d72aa67a040c204040c,0x3f51349140fe2aa67a040c204040c,0x3f2ca248eb9e2aa67a040c204040c,0x3f2e181fdb7e1140f38d30204040c,0x3f51369b735db7e0f38d30204040c],[0x3f2e181f7b5db7e0f38d30204040c,0x3f51369b71d79fdb738d30204040c,0x3f2e181f79d735db738d30204040c,0x3f51369b71d7b5db738d30204040c,0x3f51369b735db792388d30204040c,0x3f2e181f7b5db792388d30204040c,0x3f2e181f79d71bdb788d30204040c,0x3f51369b71d79fdb788d30204040c,0x3f2e181f79d735db788d30204040c,0x3f51369b71d7b5db788d30204040c,0x3f5136b5d2ebc61d961759504040c,0x3f5136b5d33bc61d961759504040c,0x3f513491437e39e9961759504040c,0x3f51369b737e39e9961759504040c,0x3f513491db7e39e9961759504040c,0x3f51369bdb7e39e9961759504040c],[0x3f5565d8650478aa99e810308140c,0x3f5565d867ae78aa99e810308140c,0x3f5565d867ae524503ce34c08140c,0x3f30d38fe37db5d2ebc61440c240c,0x3f30d38fe37db5d33bc61440c240c,0x3f67ae5a6dc75e7e084b28920740c,0x3fdb5d33beeb6caeaa679a592340c,0x3f51369b71d79f8212ca2481d9eb98a3935d2ebc61440c204080c,0x3f51369b71d79f8212ca2481d9eb98a3db5d2ebc61440c204080c,0x3f51369b71d79f8212ca2481d9eb9e37db5d2ebc61440c204080c,0x3f51369b71d79f8212ca2481d9eb98a3935d33bc61440c204080c,0x3f51369b71d79f8212ca2481d9eb9e37db5d33bc61440c204080c,0x3f2e181f79d71b693537e39e991c6beeb6caeaa67a040c204080c,0x3f5134b3beeb6caeaa67a041461c8eb9e37d9140f38d30204080c,0x3f2ca248eb9e37db5d33beeb6caeaa67a041461d961759504080c,0x3f51369b71d79f8212ca248eb9e37db5d2ebc61d961759504080c],[0xfc100b8607dedb788d302358,0xfc4146bf375eda234c083358,0xfe89e696471be991c6144358,0xfc928b8607dee39e991c8358,0xfc928b8607dedb78a3e88358,0xfc928b8607deda5923e88358,0xfc928b8607dedb7923e88358,0xfc928b8607deda38b9e88358,0xfc928b8607deda28f9e88358,0xfc928b8607deda48f9e88358,0xfc928b8607deda5939e88358,0xfc928b8607dedb7e39e88358,0xfc923ae7871b6935002ca358,0xfc204051369be248e234c358,0xfd24da6dc75edb7e0f411358,0xfd1aa99e81030810144d2358],[0xfda6dcbc61c8e8f411493358,0xfda6dcbc61c824a2c0513358,0xfd504051349143a6585d6358,0xfdbaa99e81030810144da358,0xfd35002ca248eb99256da358,0xfd35002ca248ea39376da358,0xfdc64718510308c362e1d358,0xfdf8212ca248eb98a375e358,0xfdf8212ca248eb992375e358,0xfdf8212ca248eb992575e358,0xfdf8212ca248ea38b775e358,0xfdf8212ca248ea393775e358,0xfc4146bf375eda49669e8358,0xfde76aa67a040c20402e181f3d8,0xff5d33bc61440c20405136b63d8,0xff6d74baf18510308100b8607de458],[0xff6d74cef18510308100b8607de458,0x3f478dda4d219c,0x3f4b6ddb69319c,0x3f6f7d924da19c,0x3f4524dadb719c,0x3f23ae7884b28921c,0x3f478df66da4d221c,0x3f476df86da4d221c,0x3fdd149369bd7621c,0x3fdb549369b73721c,0x3fd9149369be3721c,0x3f20928b878e7a21c,0x3f23ae78de084b28929c,0x3fdf84524da6dcd7629c,0x3f20928b860df8e7a29c]]
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw19_pool_checked : checkCachedPool raw19PooledWords=true := by decide +kernel
def raw19Word24Stage : HybridStage 48 := ⟨raw19EdgeValues,raw19ChunkTargets,raw19PooledWords,raw19_pool_checked,raw19ChunkPrune,9⟩
def raw19Word24Context0 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport0,raw19ChunkRefFace0,raw19ChunkPlan1,packedAssignment 0xfffffffffffffef187⟩
def raw19Word24Context1 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport1,raw19ChunkRefFace1,raw19ChunkPlan2,packedAssignment 0xfffffffffffffef187⟩
def raw19Word24Context2 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport2,raw19ChunkRefFace2,raw19ChunkPlan3,packedAssignment 0xfffffffffffffef187⟩
def raw19Word24Context3 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport3,raw19ChunkRefFace3,raw19ChunkPlan4,packedAssignment 0x67fffffffffffef187⟩
def raw19Word24Context3397 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport1,raw19ChunkRefFace1,raw19ChunkPlan2,packedAssignment 0x23fffffffffffef187⟩
def raw19Word24Context3398 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport2,raw19ChunkRefFace2,raw19ChunkPlan3,packedAssignment 0x23fffffffffffef187⟩
def raw19Word24Context3399 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport3,raw19ChunkRefFace3,raw19ChunkPlan4,packedAssignment 0x23fffffffffffef187⟩
def raw19Word24Jobs0 : List ℕ := [0x1fe]
def raw19Word24Jobs1 : List ℕ := [0x2d2bc5e0c462318d0f47a3d28bc,0x6a372411c924b190a,0x251280804062083d1ccb]
def raw19Word24Jobs2 : List ℕ := [0x251280804060c83d1d0d,0xb3da9249249248b85d214b,0x81c051c2b470ac944a214c]
def raw19Word24Jobs3 : List ℕ := [0x20100804100804020301832190b85d394e,0x2010080410080b85cb85d294f]
def raw19Word24Jobs4 : List ℕ := [0xb1d89fc8f7f23c7c3f2151,0x1f0fc7c3f1152,0x7c3f0954,0x7c3f0955]
def raw19Word24Jobs5 : List ℕ := [0x1a8d46e37241208e4724924964b3157,0xcf3c0958,0xcf2e095a,0xcf2c095b,0x723a098d,0x6c36098e]
def raw19Word24Jobs6 : List ℕ := [0x2010080410080b85c723a2990,0x2011c8e8723a1991,0xda6e0993,0xda6e0994,0xda6e0996,0x1168b0997]
def raw19Word24Jobs7 : List ℕ := [0x80c0c562b158ac944a2199,0x3e9f8fa7e119a,0xfa7e099c,0xd068099d,0x30290c06f119f,0xc06f09a2,0xc06f09a3]
def raw19Word24Jobs8 : List ℕ := [0xfa81048211a5,0x128944a0da8,0xd86c360da9,0x1a0d0680dcf,0x9048240dd0,0x804f47a3d9f0f67c21d2]
def raw19Word24Jobs9 : List ℕ := [0x15aae09d5,0x15aae09d6,0x1168b09d8,0x6c3609db,0xca6609dc,0xca6609de,0xca6609df,0x168b509e1,0x168b509e4,0x1128909e5,0x6633598cd11e7]
def raw19Word24Jobs10 : List ℕ := [0xc46c360dea,0xc448240deb,0x501c402a11f0,0x501c402a11f1,0x624d5a4d211f6,0x1893209f7]
def raw19Word24Jobs11 : List ℕ := [0x50300c08020100800000da74249c2713d3c9f4611]
def raw19Word24Jobs12 : List ℕ := [0xd068341a0d068340000068341a0d068341a0d4612,0x2a54600002bd60b11e17]
def raw19Word24Jobs13 : List ℕ := [0x2a54600002bd60b11e18,0x48241209048241a1d,0x604128944a251a1e]
def raw19Word24Jobs14 : List ℕ := [0x60462b199cce1a20,0x1eed90a23,0x112890a26,0x21f160a29,0x24048240e2c,0x2401a0d0e2d,0x11a8f46c09eed91a32]
def raw19Word24Jobs15 : List ℕ := [0x11a8f46c084e271a33,0x2814a552b1238,0x128944a251239]
def raw19Word24Jobs16 : List ℕ := [0xd068341a0d068341aab508341a0d06835760d0005c000d0b8342e0d0b85c1a0d765f]
def raw19Word24Jobs17 : List ℕ := [0x1e102894c0a060281956a10181006044985d27210bc8c2f220b85d02816a60]
def raw19Word24Jobs18 : List ℕ := [0x4e111389c4e6a1389c00001389c4e273a65,0xc0825128944a251e6b]
def raw19Word24Jobs19 : List ℕ := [0x68360a0d068341a0d226e,0x3fec8ffb453c4f521e74]
def raw19Word24Jobs20 : List ℕ := [0xac568e15c012291832f97ec02e7a,0xac568e15c012291832f97ec02e7b]
def raw19Word24Jobs21 : List ℕ := [0x542a150a8542a03c20aa089d0e8c7638140c05032a95413a71d0e8030200c089339a4c5273901ce3e7339c726734a6ad]
def raw19Word24Jobs22 : List ℕ := [0x2f57b615ed9a0e03024785307b6cc102813ebc]
def raw19Word24Jobs23 : List ℕ := [0x2ef]
def raw19Word24Jobs24 : List ℕ := [0x17cbe5f2fac81626134e26c0b0597cbe26130984c5e2f0e0423010b3d9f379d178bc4e279389e4e27cc6733b9c00]
def raw19Word24Jobs25 : List ℕ := [0x4a248f51332816c261098bcf318164b2590904824294cb0]
def raw19Word24Jobs26 : List ℕ := [0x49932281402c5226168b45a292cfe]
def raw19Word24Jobs27 : List ℕ := [0x4a64af61332c16c361898bcf418168b45a0d86c36294cbf]
def raw19Word24Jobs28 : List ℕ := [0x49e32793c82c5226349a4d2292d01]
def raw19Word24Jobs29 : List ℕ := [0x38b6,0xb85c001504]
def raw19Word24Jobs30 : List ℕ := [0x4cc5]
def raw19Word24Jobs31 : List ℕ := [0x3907]
def raw19Word24Jobs32 : List ℕ := [0x80402013b804020100804022cbc]
def raw19Word24Jobs33 : List ℕ := [0x804d601009de020100804854280804020100804024ccb]
def raw19Word24Jobs34 : List ℕ := [0x1009a802013b40402010090884010080402410d]
def raw19Word24Jobs35 : List ℕ := [0x1810060471b94060401810160b018100604018100604703886030018100604018100604813f]
def raw19Word24Jobs36 : List ℕ := [0x181006040181006040582c06040181006044140]
def raw19Word24Jobs37 : List ℕ := [0x60401810060401810160b0181006040181006040181006045942]
def raw19Word24Jobs38 : List ℕ := [0x3b1d8ea753b9dcf0782143]
def raw19Word24Jobs39 : List ℕ := [0x985026146f37c261409850160b0985026146e37460300985026140985026147145]
def raw19Word24Jobs40 : List ℕ := [0x26140582c341a0d06826142946]
def raw19Word24Jobs41 : List ℕ := [0x75d00266a74d050ea243a88175c5c1a9706a7339c60300b0582c160b058266a7148]
def raw19Word24Jobs42 : List ℕ := [0x158ac0582cc4623118826142949]
def raw19Word24Jobs43 : List ℕ := [0xa06028180a0602819e20b028180a06028180a06028180a06594b]
def raw19Word24Jobs44 : List ℕ := [0x241208e4724924964b214c]
def raw19Word24Jobs45 : List ℕ := [0x28180a066bb900a0602819e40b028180a06028180a06433850c30028180a06028180a06814e]
def raw19Word24Jobs46 : List ℕ := [0x28180a06028180a067802c0a06028180a06414f]
def raw19Word24Jobs47 : List ℕ := [0x14070501c5c2e170b814072951]
def raw19Word24Jobs48 : List ℕ := [0x501c14070501c14070501c14070501c14070501c14070501c14070501c14077154]
def raw19Word24Jobs49 : List ℕ := [0x14070501c14070501c14070501c14070501c14074955]
def raw19Word24Jobs50 : List ℕ := [0x3e9b4ca645028140a0160b0fa6c3e260f8b43e2d0f8b43f2f595a]
def raw19Word24Jobs51 : List ℕ := [0xfa6cb65b0904824120582c2a150a8543f2d415b]
def raw19Word24Jobs52 : List ℕ := [0x2894d82c10d86c361b0582c763b1d8eca2534181,0xa253160b0a2531982]
def raw19Word24Jobs53 : List ℕ := [0x3b1d8ea753b9dcf0782184]
def raw19Word24Jobs54 : List ℕ := [0x80112084416110e04438110584444111104482114987,0x2084482111188]
def raw19Word24Jobs55 : List ℕ := [0x1581105844c411310448211298a]
def raw19Word24Jobs56 : List ℕ := [0x78401e10078401e100582c1e10078401e10418d,0x1a8d46e37118e]
def raw19Word24Jobs57 : List ℕ := [0x78401e10078401e100582c1e10078401e104190,0x2a954ac561191]
def raw19Word24Jobs58 : List ℕ := [0x14c6b0582c341a0d068c6f82993,0x172b90994]
def raw19Word24Jobs59 : List ℕ := [0x8040319c8160b0e070381c0582c442211088c6724996,0xb05a86721197]
def raw19Word24Jobs60 : List ℕ := [0x241208e4724924964b2199,0x28148b65b0904824120582c2a150a854a052419c]
def raw19Word24Jobs61 : List ℕ := [0xa052160b0a052199d,0x406b100a8402a100a840f829a2,0x100a8402a11a3,0x2a954ac5611c3]
def raw19Word24Jobs62 : List ℕ := [0x301809c4,0x5b2dd6cb711c9,0x16cb709ca,0xae582b960ae5819cf,0x3c1e09d0,0x2a954ac5611d2,0x30985f8fd11d5]
def raw19Word24Jobs63 : List ℕ := [0x1488c09d6,0xb059f6fb11d8,0x1a8d46e3711db,0x984d09dc,0x984d26134984d19de,0x301809df,0x172b309e1]
def raw19Word24Jobs64 : List ℕ := [0x38b54e2b311e4,0xe2b309e5,0x1a8d46e3711ea,0x3c1e09eb,0xc06030181211,0x402010081212,0xb05abf601217]
def raw19Word24Jobs65 : List ℕ := [0xb058e0831218,0x3c1e0f0783c1e1a1d,0x582c64320fe7f1a1e,0x30180c06030181a20]
def raw19Word24Jobs66 : List ℕ := [0x46291188c1223,0x30985f4fa1226,0x85c4a21171229,0xf0783c1e122c,0x40201008122d,0x1f35e0a32,0x1f2830a33]
def raw19Word24Jobs67 : List ℕ := [0x8040e04208040201008040201008040201008465f]
def raw19Word24Jobs68 : List ℕ := [0x1008e042010080402010080402010080402014660]
def raw19Word24Jobs69 : List ℕ := [0x703838108e04222110703822111c0e0402057506704e65]
def raw19Word24Jobs70 : List ℕ := [0x120950842150a84824150a96cb64e27c6cfe7f466b]
def raw19Word24Jobs71 : List ℕ := [0x8040e04208040201008040201008040201008466e]
def raw19Word24Jobs72 : List ℕ := [0xe0421a0d06834a635d4d06702e74,0x10e8ac32270d8a42a2318267a]
def raw19Word24Jobs73 : List ℕ := [0x1008040201008040201267b]
def raw19Word24Jobs74 : List ℕ := [0xb253804020100a9d4e01008040201008e0435610804020100804020100804020100804020186ad]
def raw19Word24Jobs75 : List ℕ := [0x4020100804020100d3442010080402010080402010080402015ebc]
def raw19Word24Jobs76 : List ℕ := [0x5e0c4623104824323d20bc,0x6434219088846190a,0x2083d08cb,0xc83d090d,0xb85d094b,0x8a45094c]
def raw19Word24Jobs77 : List ℕ := [0x32190b85d114e,0x5d85cb85d114f,0x7c3f0951,0x7c3f0954,0x7c3f0955]
def raw19Word24Jobs78 : List ℕ := [0x190c868342190c8442221108c463157,0x12a950958,0xcf3d095a,0xce9a095b,0x723a098d,0x6633098e]
def raw19Word24Jobs79 : List ℕ := [0xb85c723a1190,0x1c8e8723a1191,0xda6e0993,0xda6e0996,0x1148a0997,0x8a450999,0x1349a099c,0xfa7e099d,0xc06f09a2,0xc06f09a3]
def raw19Word24Jobs80 : List ℕ := [0x4aa55048211a5,0x1148a450da8,0xcc66330da9,0x1e8f67c0dcf,0x8c46230dd0,0x127a04824f67c19d2,0x15aae09d5]
def raw19Word24Jobs81 : List ℕ := [0x1148a09d8,0x663309db,0xca6609de,0xca6609df,0x168b509e4,0x1108809e5,0xc466330dea,0xc446230deb]
def raw19Word24Jobs82 : List ℕ := [0x50300c08020100aa2000da74249c2713d3c9f4611]
def raw19Word24Jobs83 : List ℕ := [0xc06030180c06030015006030180c06030180c4612,0x2a54600002bd60b11e17]
def raw19Word24Jobs84 : List ℕ := [0x46231188c46231a1d,0x60462b19a2d11a20,0x110880a26,0x24046230e2c,0x240180c0e2d]
def raw19Word24Jobs85 : List ℕ := [0xc06030180c0603018ab50830180c06031760c002e8000c5d031740c0b85c180c765f]
def raw19Word24Jobs86 : List ℕ := [0x60320a0c06030180c226e]
def raw19Word24Jobs87 : List ℕ := [0x24120904ac81c190ca01000e0702412190c864329e4f8e0422f108f0788040341a03c1e325924e27c767f3e9c00]
def raw19Word24Jobs88 : List ℕ := [0x2412f50cb281c090c86538f317964b2590904824294cb0]
def raw19Word24Jobs89 : List ℕ := [0x2412281403812191e0b45a292cfe]
def raw19Word24Jobs90 : List ℕ := [0x2412f60cb2c1c090c8653af417968b45a0d86c36294cbf]
def raw19Word24Jobs91 : List ℕ := [0x2412793c83812191e1a4d2292d01]
def raw19Word24Jobs92 : List ℕ := [0x38b6,0x36c5c001504]
def raw19Word24Jobs93 : List ℕ := [0x4cc5]
def raw19Word24Jobs94 : List ℕ := [0x750000000003a000003907]
def raw19Word24Jobs95 : List ℕ := [0x80402013b804020100804022cbc]
def raw19Word24Jobs96 : List ℕ := [0x804d601009de020100804854280804020100804024ccb]
def raw19Word24Jobs97 : List ℕ := [0x1009a802013b40402010090884010080402410d]
def raw19Word24Jobs98 : List ℕ := [0x1810060471b940604018101c0e018100604018100604703885e2f018100604018100604813f]
def raw19Word24Jobs99 : List ℕ := [0x181006040181006043603806040181006044140]
def raw19Word24Jobs100 : List ℕ := [0x604018100604018101c0e0181006040181006040181006045942]
def raw19Word24Jobs101 : List ℕ := [0x4c2612c964ba5ed9092143]
def raw19Word24Jobs102 : List ℕ := [0x985026146f37c2614098501c0e7605026146e3745e2f09851d8140985026147145]
def raw19Word24Jobs103 : List ℕ := [0x2aa143603834a5aa06826142946]
def raw19Word24Jobs104 : List ℕ := [0x75d10274674d210ea243d1c1d4975515714a7339c5e2f0b059d0160b058274b7148]
def raw19Word24Jobs105 : List ℕ := [0xa06028180a0602819e20e028180a06028180a06028180a06594b]
def raw19Word24Jobs106 : List ℕ := [0x2190c8442221108c46214c]
def raw19Word24Jobs107 : List ℕ := [0x28180a066bb900a0602819e40e028180a06028180a06433850c2f028180a06028180a06814e]
def raw19Word24Jobs108 : List ℕ := [0x28180a06028180a06780380a06028180a06414f]
def raw19Word24Jobs109 : List ℕ := [0x14070501db62e170b814072951]
def raw19Word24Jobs110 : List ℕ := [0x501c14070501c14070501c14076c01c14070501c14070501db0070501c14077154]
def raw19Word24Jobs111 : List ℕ := [0x2b407ad81cd807ac01eae073601c14a8ac81c14074955]
def raw19Word24Jobs112 : List ℕ := [0x1209048245028140a01c0e0482432191e0f03e2d0f8b43ea0595a]
def raw19Word24Jobs113 : List ℕ := [0x48241209090482412360382a150a8543ea0415b]
def raw19Word24Jobs114 : List ℕ := [0x482412090d86c361b07038763b1d8eca2534181,0x1209160b0a2531982]
def raw19Word24Jobs115 : List ℕ := [0x4c2612c964ba5e136e2184,0x2cb080985]
def raw19Word24Jobs116 : List ℕ := [0x8011208441c110e04438110704550111104482114987,0x6d04482111188]
def raw19Word24Jobs117 : List ℕ := [0x78401e10078401e10070381e10078401e10418d,0x190c86834118e]
def raw19Word24Jobs118 : List ℕ := [0x78401e10078401e10070381e10078401e104190]
def raw19Word24Jobs119 : List ℕ := [0x14c6b070394a1a0d068c6d32993]
def raw19Word24Jobs120 : List ℕ := [0x8040319c81c0e0e070381c07039502211088c6724996]
def raw19Word24Jobs121 : List ℕ := [0x2190c8442221108c462199,0x48241209090482412070382a150a854a052419c]
def raw19Word24Jobs122 : List ℕ := [0x1209160b0a052199d,0x406b100a94a2a100a840d329a2,0x6d0a8402a11a3,0x2116b09c6]
def raw19Word24Jobs123 : List ℕ := [0xae582b960ae5819cf,0x3a1d09d0,0x30985f8fd11d5,0x190c8683411db,0x984d26134984d19de]
def raw19Word24Jobs124 : List ℕ := [0x38b54e34c11e4,0x190c8683411ea,0x3a1d09eb,0x3a1d0e8743a1d1a1d,0xe8743a1d122c]
def raw19ChunkNode3399 : AssignmentTree 48 := raw19Word24Context3399.node ((((((raw19Word24Jobs87.map raw19Word24Context3399.tree)++(raw19Word24Jobs88.map raw19Word24Context3399.tree))++((raw19Word24Jobs89.map raw19Word24Context3399.tree)++(raw19Word24Jobs90.map raw19Word24Context3399.tree)))++(((raw19Word24Jobs91.map raw19Word24Context3399.tree)++(raw19Word24Jobs92.map raw19Word24Context3399.tree))++((raw19Word24Jobs93.map raw19Word24Context3399.tree)++((raw19Word24Jobs94.map raw19Word24Context3399.tree)++(raw19Word24Jobs95.map raw19Word24Context3399.tree)))))++((((raw19Word24Jobs96.map raw19Word24Context3399.tree)++(raw19Word24Jobs97.map raw19Word24Context3399.tree))++((raw19Word24Jobs98.map raw19Word24Context3399.tree)++((raw19Word24Jobs99.map raw19Word24Context3399.tree)++(raw19Word24Jobs100.map raw19Word24Context3399.tree))))++(((raw19Word24Jobs101.map raw19Word24Context3399.tree)++(raw19Word24Jobs102.map raw19Word24Context3399.tree))++((raw19Word24Jobs103.map raw19Word24Context3399.tree)++((raw19Word24Jobs104.map raw19Word24Context3399.tree)++(raw19Word24Jobs105.map raw19Word24Context3399.tree))))))++(((((raw19Word24Jobs106.map raw19Word24Context3399.tree)++(raw19Word24Jobs107.map raw19Word24Context3399.tree))++((raw19Word24Jobs108.map raw19Word24Context3399.tree)++(raw19Word24Jobs109.map raw19Word24Context3399.tree)))++(((raw19Word24Jobs110.map raw19Word24Context3399.tree)++(raw19Word24Jobs111.map raw19Word24Context3399.tree))++((raw19Word24Jobs112.map raw19Word24Context3399.tree)++((raw19Word24Jobs113.map raw19Word24Context3399.tree)++(raw19Word24Jobs114.map raw19Word24Context3399.tree)))))++((((raw19Word24Jobs115.map raw19Word24Context3399.tree)++(raw19Word24Jobs116.map raw19Word24Context3399.tree))++((raw19Word24Jobs117.map raw19Word24Context3399.tree)++((raw19Word24Jobs118.map raw19Word24Context3399.tree)++(raw19Word24Jobs119.map raw19Word24Context3399.tree))))++(((raw19Word24Jobs120.map raw19Word24Context3399.tree)++(raw19Word24Jobs121.map raw19Word24Context3399.tree))++((raw19Word24Jobs122.map raw19Word24Context3399.tree)++((raw19Word24Jobs123.map raw19Word24Context3399.tree)++(raw19Word24Jobs124.map raw19Word24Context3399.tree)))))))
def raw19ChunkNode3398 : AssignmentTree 48 := raw19Word24Context3398.node [raw19ChunkNode3399]
def raw19ChunkNode3397 : AssignmentTree 48 := raw19Word24Context3397.node ((([raw19ChunkNode3398]++((raw19Word24Jobs76.map raw19Word24Context3397.tree)++(raw19Word24Jobs77.map raw19Word24Context3397.tree)))++((raw19Word24Jobs78.map raw19Word24Context3397.tree)++((raw19Word24Jobs79.map raw19Word24Context3397.tree)++(raw19Word24Jobs80.map raw19Word24Context3397.tree))))++(((raw19Word24Jobs81.map raw19Word24Context3397.tree)++((raw19Word24Jobs82.map raw19Word24Context3397.tree)++(raw19Word24Jobs83.map raw19Word24Context3397.tree)))++((raw19Word24Jobs84.map raw19Word24Context3397.tree)++((raw19Word24Jobs85.map raw19Word24Context3397.tree)++(raw19Word24Jobs86.map raw19Word24Context3397.tree)))))
def raw19ChunkNode3 : AssignmentTree 48 := raw19Word24Context3.node ((((((raw19Word24Jobs24.map raw19Word24Context3.tree)++((raw19Word24Jobs25.map raw19Word24Context3.tree)++(raw19Word24Jobs26.map raw19Word24Context3.tree)))++((raw19Word24Jobs27.map raw19Word24Context3.tree)++((raw19Word24Jobs28.map raw19Word24Context3.tree)++(raw19Word24Jobs29.map raw19Word24Context3.tree))))++(((raw19Word24Jobs30.map raw19Word24Context3.tree)++((raw19Word24Jobs31.map raw19Word24Context3.tree)++(raw19Word24Jobs32.map raw19Word24Context3.tree)))++(((raw19Word24Jobs33.map raw19Word24Context3.tree)++(raw19Word24Jobs34.map raw19Word24Context3.tree))++((raw19Word24Jobs35.map raw19Word24Context3.tree)++(raw19Word24Jobs36.map raw19Word24Context3.tree)))))++((((raw19Word24Jobs37.map raw19Word24Context3.tree)++((raw19Word24Jobs38.map raw19Word24Context3.tree)++(raw19Word24Jobs39.map raw19Word24Context3.tree)))++((raw19Word24Jobs40.map raw19Word24Context3.tree)++((raw19Word24Jobs41.map raw19Word24Context3.tree)++(raw19Word24Jobs42.map raw19Word24Context3.tree))))++(((raw19Word24Jobs43.map raw19Word24Context3.tree)++((raw19Word24Jobs44.map raw19Word24Context3.tree)++(raw19Word24Jobs45.map raw19Word24Context3.tree)))++(((raw19Word24Jobs46.map raw19Word24Context3.tree)++(raw19Word24Jobs47.map raw19Word24Context3.tree))++((raw19Word24Jobs48.map raw19Word24Context3.tree)++(raw19Word24Jobs49.map raw19Word24Context3.tree))))))++(((((raw19Word24Jobs50.map raw19Word24Context3.tree)++((raw19Word24Jobs51.map raw19Word24Context3.tree)++(raw19Word24Jobs52.map raw19Word24Context3.tree)))++((raw19Word24Jobs53.map raw19Word24Context3.tree)++((raw19Word24Jobs54.map raw19Word24Context3.tree)++(raw19Word24Jobs55.map raw19Word24Context3.tree))))++(((raw19Word24Jobs56.map raw19Word24Context3.tree)++((raw19Word24Jobs57.map raw19Word24Context3.tree)++(raw19Word24Jobs58.map raw19Word24Context3.tree)))++(((raw19Word24Jobs59.map raw19Word24Context3.tree)++(raw19Word24Jobs60.map raw19Word24Context3.tree))++((raw19Word24Jobs61.map raw19Word24Context3.tree)++(raw19Word24Jobs62.map raw19Word24Context3.tree)))))++((((raw19Word24Jobs63.map raw19Word24Context3.tree)++((raw19Word24Jobs64.map raw19Word24Context3.tree)++(raw19Word24Jobs65.map raw19Word24Context3.tree)))++((raw19Word24Jobs66.map raw19Word24Context3.tree)++((raw19Word24Jobs67.map raw19Word24Context3.tree)++(raw19Word24Jobs68.map raw19Word24Context3.tree))))++(((raw19Word24Jobs69.map raw19Word24Context3.tree)++((raw19Word24Jobs70.map raw19Word24Context3.tree)++(raw19Word24Jobs71.map raw19Word24Context3.tree)))++(((raw19Word24Jobs72.map raw19Word24Context3.tree)++(raw19Word24Jobs73.map raw19Word24Context3.tree))++((raw19Word24Jobs74.map raw19Word24Context3.tree)++(raw19Word24Jobs75.map raw19Word24Context3.tree)))))))
def raw19ChunkNode2 : AssignmentTree 48 := raw19Word24Context2.node ([raw19ChunkNode3]++(raw19Word24Jobs23.map raw19Word24Context2.tree))
def raw19ChunkNode1 : AssignmentTree 48 := raw19Word24Context1.node (((([raw19ChunkNode2]++(raw19Word24Jobs1.map raw19Word24Context1.tree))++((raw19Word24Jobs2.map raw19Word24Context1.tree)++((raw19Word24Jobs3.map raw19Word24Context1.tree)++(raw19Word24Jobs4.map raw19Word24Context1.tree))))++(((raw19Word24Jobs5.map raw19Word24Context1.tree)++((raw19Word24Jobs6.map raw19Word24Context1.tree)++(raw19Word24Jobs7.map raw19Word24Context1.tree)))++((raw19Word24Jobs8.map raw19Word24Context1.tree)++((raw19Word24Jobs9.map raw19Word24Context1.tree)++(raw19Word24Jobs10.map raw19Word24Context1.tree)))))++((((raw19Word24Jobs11.map raw19Word24Context1.tree)++((raw19Word24Jobs12.map raw19Word24Context1.tree)++(raw19Word24Jobs13.map raw19Word24Context1.tree)))++((raw19Word24Jobs14.map raw19Word24Context1.tree)++((raw19Word24Jobs15.map raw19Word24Context1.tree)++(raw19Word24Jobs16.map raw19Word24Context1.tree))))++(((raw19Word24Jobs17.map raw19Word24Context1.tree)++((raw19Word24Jobs18.map raw19Word24Context1.tree)++(raw19Word24Jobs19.map raw19Word24Context1.tree)))++((raw19Word24Jobs20.map raw19Word24Context1.tree)++((raw19Word24Jobs21.map raw19Word24Context1.tree)++(raw19Word24Jobs22.map raw19Word24Context1.tree))))))
def raw19ChunkNode0 : AssignmentTree 48 := raw19Word24Context0.node ([raw19ChunkNode1]++([raw19ChunkNode3397]++(raw19Word24Jobs0.map raw19Word24Context0.tree)))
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
theorem raw19_chunk_children_0 : raw19Word24Context0.c raw19ChunkNode0.children=true := by decide +kernel
theorem raw19_chunk_children_1 : raw19Word24Context1.c raw19ChunkNode1.children=true := by decide +kernel
theorem raw19_chunk_children_2 : raw19Word24Context2.c raw19ChunkNode2.children=true := by decide +kernel
theorem raw19_chunk_children_3 : raw19Word24Context3.c raw19ChunkNode3.children=true := by decide +kernel
theorem raw19_chunk_children_3397 : raw19Word24Context3397.c raw19ChunkNode3397.children=true := by decide +kernel
theorem raw19_chunk_children_3398 : raw19Word24Context3398.c raw19ChunkNode3398.children=true := by decide +kernel
theorem raw19_chunk_children_3399 : raw19Word24Context3399.c raw19ChunkNode3399.children=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw19_word_checked_0 : raw19Word24Context0.check raw19Word24Jobs0=true := by decide +kernel
theorem raw19_word_checked_1 : raw19Word24Context1.check raw19Word24Jobs1=true := by decide +kernel
theorem raw19_word_checked_2 : raw19Word24Context1.check raw19Word24Jobs2=true := by decide +kernel
theorem raw19_word_checked_3 : raw19Word24Context1.check raw19Word24Jobs3=true := by decide +kernel
theorem raw19_word_checked_4 : raw19Word24Context1.check raw19Word24Jobs4=true := by decide +kernel
theorem raw19_word_checked_5 : raw19Word24Context1.check raw19Word24Jobs5=true := by decide +kernel
theorem raw19_word_checked_6 : raw19Word24Context1.check raw19Word24Jobs6=true := by decide +kernel
theorem raw19_word_checked_7 : raw19Word24Context1.check raw19Word24Jobs7=true := by decide +kernel
theorem raw19_word_checked_8 : raw19Word24Context1.check raw19Word24Jobs8=true := by decide +kernel
theorem raw19_word_checked_9 : raw19Word24Context1.check raw19Word24Jobs9=true := by decide +kernel
theorem raw19_word_checked_10 : raw19Word24Context1.check raw19Word24Jobs10=true := by decide +kernel
theorem raw19_word_checked_11 : raw19Word24Context1.check raw19Word24Jobs11=true := by decide +kernel
theorem raw19_word_checked_12 : raw19Word24Context1.check raw19Word24Jobs12=true := by decide +kernel
theorem raw19_word_checked_13 : raw19Word24Context1.check raw19Word24Jobs13=true := by decide +kernel
theorem raw19_word_checked_14 : raw19Word24Context1.check raw19Word24Jobs14=true := by decide +kernel
theorem raw19_word_checked_15 : raw19Word24Context1.check raw19Word24Jobs15=true := by decide +kernel
theorem raw19_word_checked_16 : raw19Word24Context1.check raw19Word24Jobs16=true := by decide +kernel
theorem raw19_word_checked_17 : raw19Word24Context1.check raw19Word24Jobs17=true := by decide +kernel
theorem raw19_word_checked_18 : raw19Word24Context1.check raw19Word24Jobs18=true := by decide +kernel
theorem raw19_word_checked_19 : raw19Word24Context1.check raw19Word24Jobs19=true := by decide +kernel
theorem raw19_word_checked_20 : raw19Word24Context1.check raw19Word24Jobs20=true := by decide +kernel
theorem raw19_word_checked_21 : raw19Word24Context1.check raw19Word24Jobs21=true := by decide +kernel
theorem raw19_word_checked_22 : raw19Word24Context1.check raw19Word24Jobs22=true := by decide +kernel
theorem raw19_word_checked_23 : raw19Word24Context2.check raw19Word24Jobs23=true := by decide +kernel
theorem raw19_word_checked_24 : raw19Word24Context3.check raw19Word24Jobs24=true := by decide +kernel
theorem raw19_word_checked_25 : raw19Word24Context3.check raw19Word24Jobs25=true := by decide +kernel
theorem raw19_word_checked_26 : raw19Word24Context3.check raw19Word24Jobs26=true := by decide +kernel
theorem raw19_word_checked_27 : raw19Word24Context3.check raw19Word24Jobs27=true := by decide +kernel
theorem raw19_word_checked_28 : raw19Word24Context3.check raw19Word24Jobs28=true := by decide +kernel
theorem raw19_word_checked_29 : raw19Word24Context3.check raw19Word24Jobs29=true := by decide +kernel
theorem raw19_word_checked_30 : raw19Word24Context3.check raw19Word24Jobs30=true := by decide +kernel
theorem raw19_word_checked_31 : raw19Word24Context3.check raw19Word24Jobs31=true := by decide +kernel
theorem raw19_word_checked_32 : raw19Word24Context3.check raw19Word24Jobs32=true := by decide +kernel
theorem raw19_word_checked_33 : raw19Word24Context3.check raw19Word24Jobs33=true := by decide +kernel
theorem raw19_word_checked_34 : raw19Word24Context3.check raw19Word24Jobs34=true := by decide +kernel
theorem raw19_word_checked_35 : raw19Word24Context3.check raw19Word24Jobs35=true := by decide +kernel
theorem raw19_word_checked_36 : raw19Word24Context3.check raw19Word24Jobs36=true := by decide +kernel
theorem raw19_word_checked_37 : raw19Word24Context3.check raw19Word24Jobs37=true := by decide +kernel
theorem raw19_word_checked_38 : raw19Word24Context3.check raw19Word24Jobs38=true := by decide +kernel
theorem raw19_word_checked_39 : raw19Word24Context3.check raw19Word24Jobs39=true := by decide +kernel
theorem raw19_word_checked_40 : raw19Word24Context3.check raw19Word24Jobs40=true := by decide +kernel
theorem raw19_word_checked_41 : raw19Word24Context3.check raw19Word24Jobs41=true := by decide +kernel
theorem raw19_word_checked_42 : raw19Word24Context3.check raw19Word24Jobs42=true := by decide +kernel
theorem raw19_word_checked_43 : raw19Word24Context3.check raw19Word24Jobs43=true := by decide +kernel
theorem raw19_word_checked_44 : raw19Word24Context3.check raw19Word24Jobs44=true := by decide +kernel
theorem raw19_word_checked_45 : raw19Word24Context3.check raw19Word24Jobs45=true := by decide +kernel
theorem raw19_word_checked_46 : raw19Word24Context3.check raw19Word24Jobs46=true := by decide +kernel
theorem raw19_word_checked_47 : raw19Word24Context3.check raw19Word24Jobs47=true := by decide +kernel
theorem raw19_word_checked_48 : raw19Word24Context3.check raw19Word24Jobs48=true := by decide +kernel
theorem raw19_word_checked_49 : raw19Word24Context3.check raw19Word24Jobs49=true := by decide +kernel
theorem raw19_word_checked_50 : raw19Word24Context3.check raw19Word24Jobs50=true := by decide +kernel
theorem raw19_word_checked_51 : raw19Word24Context3.check raw19Word24Jobs51=true := by decide +kernel
theorem raw19_word_checked_52 : raw19Word24Context3.check raw19Word24Jobs52=true := by decide +kernel
theorem raw19_word_checked_53 : raw19Word24Context3.check raw19Word24Jobs53=true := by decide +kernel
theorem raw19_word_checked_54 : raw19Word24Context3.check raw19Word24Jobs54=true := by decide +kernel
theorem raw19_word_checked_55 : raw19Word24Context3.check raw19Word24Jobs55=true := by decide +kernel
theorem raw19_word_checked_56 : raw19Word24Context3.check raw19Word24Jobs56=true := by decide +kernel
theorem raw19_word_checked_57 : raw19Word24Context3.check raw19Word24Jobs57=true := by decide +kernel
theorem raw19_word_checked_58 : raw19Word24Context3.check raw19Word24Jobs58=true := by decide +kernel
theorem raw19_word_checked_59 : raw19Word24Context3.check raw19Word24Jobs59=true := by decide +kernel
theorem raw19_word_checked_60 : raw19Word24Context3.check raw19Word24Jobs60=true := by decide +kernel
theorem raw19_word_checked_61 : raw19Word24Context3.check raw19Word24Jobs61=true := by decide +kernel
theorem raw19_word_checked_62 : raw19Word24Context3.check raw19Word24Jobs62=true := by decide +kernel
theorem raw19_word_checked_63 : raw19Word24Context3.check raw19Word24Jobs63=true := by decide +kernel
theorem raw19_word_checked_64 : raw19Word24Context3.check raw19Word24Jobs64=true := by decide +kernel
theorem raw19_word_checked_65 : raw19Word24Context3.check raw19Word24Jobs65=true := by decide +kernel
theorem raw19_word_checked_66 : raw19Word24Context3.check raw19Word24Jobs66=true := by decide +kernel
theorem raw19_word_checked_67 : raw19Word24Context3.check raw19Word24Jobs67=true := by decide +kernel
theorem raw19_word_checked_68 : raw19Word24Context3.check raw19Word24Jobs68=true := by decide +kernel
theorem raw19_word_checked_69 : raw19Word24Context3.check raw19Word24Jobs69=true := by decide +kernel
theorem raw19_word_checked_70 : raw19Word24Context3.check raw19Word24Jobs70=true := by decide +kernel
theorem raw19_word_checked_71 : raw19Word24Context3.check raw19Word24Jobs71=true := by decide +kernel
theorem raw19_word_checked_72 : raw19Word24Context3.check raw19Word24Jobs72=true := by decide +kernel
theorem raw19_word_checked_73 : raw19Word24Context3.check raw19Word24Jobs73=true := by decide +kernel
theorem raw19_word_checked_74 : raw19Word24Context3.check raw19Word24Jobs74=true := by decide +kernel
theorem raw19_word_checked_75 : raw19Word24Context3.check raw19Word24Jobs75=true := by decide +kernel
theorem raw19_word_checked_76 : raw19Word24Context3397.check raw19Word24Jobs76=true := by decide +kernel
theorem raw19_word_checked_77 : raw19Word24Context3397.check raw19Word24Jobs77=true := by decide +kernel
theorem raw19_word_checked_78 : raw19Word24Context3397.check raw19Word24Jobs78=true := by decide +kernel
theorem raw19_word_checked_79 : raw19Word24Context3397.check raw19Word24Jobs79=true := by decide +kernel
theorem raw19_word_checked_80 : raw19Word24Context3397.check raw19Word24Jobs80=true := by decide +kernel
theorem raw19_word_checked_81 : raw19Word24Context3397.check raw19Word24Jobs81=true := by decide +kernel
theorem raw19_word_checked_82 : raw19Word24Context3397.check raw19Word24Jobs82=true := by decide +kernel
theorem raw19_word_checked_83 : raw19Word24Context3397.check raw19Word24Jobs83=true := by decide +kernel
theorem raw19_word_checked_84 : raw19Word24Context3397.check raw19Word24Jobs84=true := by decide +kernel
theorem raw19_word_checked_85 : raw19Word24Context3397.check raw19Word24Jobs85=true := by decide +kernel
theorem raw19_word_checked_86 : raw19Word24Context3397.check raw19Word24Jobs86=true := by decide +kernel
theorem raw19_word_checked_87 : raw19Word24Context3399.check raw19Word24Jobs87=true := by decide +kernel
theorem raw19_word_checked_88 : raw19Word24Context3399.check raw19Word24Jobs88=true := by decide +kernel
theorem raw19_word_checked_89 : raw19Word24Context3399.check raw19Word24Jobs89=true := by decide +kernel
theorem raw19_word_checked_90 : raw19Word24Context3399.check raw19Word24Jobs90=true := by decide +kernel
theorem raw19_word_checked_91 : raw19Word24Context3399.check raw19Word24Jobs91=true := by decide +kernel
theorem raw19_word_checked_92 : raw19Word24Context3399.check raw19Word24Jobs92=true := by decide +kernel
theorem raw19_word_checked_93 : raw19Word24Context3399.check raw19Word24Jobs93=true := by decide +kernel
theorem raw19_word_checked_94 : raw19Word24Context3399.check raw19Word24Jobs94=true := by decide +kernel
theorem raw19_word_checked_95 : raw19Word24Context3399.check raw19Word24Jobs95=true := by decide +kernel
theorem raw19_word_checked_96 : raw19Word24Context3399.check raw19Word24Jobs96=true := by decide +kernel
theorem raw19_word_checked_97 : raw19Word24Context3399.check raw19Word24Jobs97=true := by decide +kernel
theorem raw19_word_checked_98 : raw19Word24Context3399.check raw19Word24Jobs98=true := by decide +kernel
theorem raw19_word_checked_99 : raw19Word24Context3399.check raw19Word24Jobs99=true := by decide +kernel
theorem raw19_word_checked_100 : raw19Word24Context3399.check raw19Word24Jobs100=true := by decide +kernel
theorem raw19_word_checked_101 : raw19Word24Context3399.check raw19Word24Jobs101=true := by decide +kernel
theorem raw19_word_checked_102 : raw19Word24Context3399.check raw19Word24Jobs102=true := by decide +kernel
theorem raw19_word_checked_103 : raw19Word24Context3399.check raw19Word24Jobs103=true := by decide +kernel
theorem raw19_word_checked_104 : raw19Word24Context3399.check raw19Word24Jobs104=true := by decide +kernel
theorem raw19_word_checked_105 : raw19Word24Context3399.check raw19Word24Jobs105=true := by decide +kernel
theorem raw19_word_checked_106 : raw19Word24Context3399.check raw19Word24Jobs106=true := by decide +kernel
theorem raw19_word_checked_107 : raw19Word24Context3399.check raw19Word24Jobs107=true := by decide +kernel
theorem raw19_word_checked_108 : raw19Word24Context3399.check raw19Word24Jobs108=true := by decide +kernel
theorem raw19_word_checked_109 : raw19Word24Context3399.check raw19Word24Jobs109=true := by decide +kernel
theorem raw19_word_checked_110 : raw19Word24Context3399.check raw19Word24Jobs110=true := by decide +kernel
theorem raw19_word_checked_111 : raw19Word24Context3399.check raw19Word24Jobs111=true := by decide +kernel
theorem raw19_word_checked_112 : raw19Word24Context3399.check raw19Word24Jobs112=true := by decide +kernel
theorem raw19_word_checked_113 : raw19Word24Context3399.check raw19Word24Jobs113=true := by decide +kernel
theorem raw19_word_checked_114 : raw19Word24Context3399.check raw19Word24Jobs114=true := by decide +kernel
theorem raw19_word_checked_115 : raw19Word24Context3399.check raw19Word24Jobs115=true := by decide +kernel
theorem raw19_word_checked_116 : raw19Word24Context3399.check raw19Word24Jobs116=true := by decide +kernel
theorem raw19_word_checked_117 : raw19Word24Context3399.check raw19Word24Jobs117=true := by decide +kernel
theorem raw19_word_checked_118 : raw19Word24Context3399.check raw19Word24Jobs118=true := by decide +kernel
theorem raw19_word_checked_119 : raw19Word24Context3399.check raw19Word24Jobs119=true := by decide +kernel
theorem raw19_word_checked_120 : raw19Word24Context3399.check raw19Word24Jobs120=true := by decide +kernel
theorem raw19_word_checked_121 : raw19Word24Context3399.check raw19Word24Jobs121=true := by decide +kernel
theorem raw19_word_checked_122 : raw19Word24Context3399.check raw19Word24Jobs122=true := by decide +kernel
theorem raw19_word_checked_123 : raw19Word24Context3399.check raw19Word24Jobs123=true := by decide +kernel
theorem raw19_word_checked_124 : raw19Word24Context3399.check raw19Word24Jobs124=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw19_chunk_evidence_3399 : raw19Word24Context3399.E raw19ChunkNode3399 :=
  PatternContext.step (ctx:=raw19Word24Context3399) raw19_chunk_children_3399 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_87) (PatternContext.evidence raw19_word_checked_88)) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_89) (PatternContext.evidence raw19_word_checked_90))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_91) (PatternContext.evidence raw19_word_checked_92)) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_93) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_94) (PatternContext.evidence raw19_word_checked_95))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_96) (PatternContext.evidence raw19_word_checked_97)) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_98) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_99) (PatternContext.evidence raw19_word_checked_100)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_101) (PatternContext.evidence raw19_word_checked_102)) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_103) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_104) (PatternContext.evidence raw19_word_checked_105)))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_106) (PatternContext.evidence raw19_word_checked_107)) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_108) (PatternContext.evidence raw19_word_checked_109))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_110) (PatternContext.evidence raw19_word_checked_111)) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_112) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_113) (PatternContext.evidence raw19_word_checked_114))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_115) (PatternContext.evidence raw19_word_checked_116)) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_117) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_118) (PatternContext.evidence raw19_word_checked_119)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_120) (PatternContext.evidence raw19_word_checked_121)) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_122) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_123) (PatternContext.evidence raw19_word_checked_124)))))))
theorem raw19_chunk_evidence_3398 : raw19Word24Context3398.E raw19ChunkNode3398 :=
  PatternContext.step (ctx:=raw19Word24Context3398) raw19_chunk_children_3398 (refinementEvidence_singleton raw19_chunk_evidence_3399)
theorem raw19_chunk_evidence_3397 : raw19Word24Context3397.E raw19ChunkNode3397 :=
  PatternContext.step (ctx:=raw19Word24Context3397) raw19_chunk_children_3397 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3398) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_76) (PatternContext.evidence raw19_word_checked_77))) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_78) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_79) (PatternContext.evidence raw19_word_checked_80)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_81) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_82) (PatternContext.evidence raw19_word_checked_83))) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_84) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_85) (PatternContext.evidence raw19_word_checked_86)))))
theorem raw19_chunk_evidence_3 : raw19Word24Context3.E raw19ChunkNode3 :=
  PatternContext.step (ctx:=raw19Word24Context3) raw19_chunk_children_3 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_24) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_25) (PatternContext.evidence raw19_word_checked_26))) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_27) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_28) (PatternContext.evidence raw19_word_checked_29)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_30) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_31) (PatternContext.evidence raw19_word_checked_32))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_33) (PatternContext.evidence raw19_word_checked_34)) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_35) (PatternContext.evidence raw19_word_checked_36))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_37) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_38) (PatternContext.evidence raw19_word_checked_39))) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_40) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_41) (PatternContext.evidence raw19_word_checked_42)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_43) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_44) (PatternContext.evidence raw19_word_checked_45))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_46) (PatternContext.evidence raw19_word_checked_47)) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_48) (PatternContext.evidence raw19_word_checked_49)))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_50) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_51) (PatternContext.evidence raw19_word_checked_52))) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_53) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_54) (PatternContext.evidence raw19_word_checked_55)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_56) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_57) (PatternContext.evidence raw19_word_checked_58))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_59) (PatternContext.evidence raw19_word_checked_60)) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_61) (PatternContext.evidence raw19_word_checked_62))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_63) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_64) (PatternContext.evidence raw19_word_checked_65))) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_66) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_67) (PatternContext.evidence raw19_word_checked_68)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_69) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_70) (PatternContext.evidence raw19_word_checked_71))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_72) (PatternContext.evidence raw19_word_checked_73)) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_74) (PatternContext.evidence raw19_word_checked_75)))))))
theorem raw19_chunk_evidence_2 : raw19Word24Context2.E raw19ChunkNode2 :=
  PatternContext.step (ctx:=raw19Word24Context2) raw19_chunk_children_2 (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3) (PatternContext.evidence raw19_word_checked_23))
theorem raw19_chunk_evidence_1 : raw19Word24Context1.E raw19ChunkNode1 :=
  PatternContext.step (ctx:=raw19Word24Context1) raw19_chunk_children_1 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_2) (PatternContext.evidence raw19_word_checked_1)) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_2) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_3) (PatternContext.evidence raw19_word_checked_4)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_5) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_6) (PatternContext.evidence raw19_word_checked_7))) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_8) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_9) (PatternContext.evidence raw19_word_checked_10))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_11) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_12) (PatternContext.evidence raw19_word_checked_13))) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_14) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_15) (PatternContext.evidence raw19_word_checked_16)))) (refinementEvidence_append (refinementEvidence_append (PatternContext.evidence raw19_word_checked_17) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_18) (PatternContext.evidence raw19_word_checked_19))) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_20) (refinementEvidence_append (PatternContext.evidence raw19_word_checked_21) (PatternContext.evidence raw19_word_checked_22))))))
theorem raw19_chunk_evidence_0 : raw19Word24Context0.E raw19ChunkNode0 :=
  PatternContext.step (ctx:=raw19Word24Context0) raw19_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3397) (PatternContext.evidence raw19_word_checked_0)))
theorem raw19_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch19.target.vertexCount rawPatch19.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw19ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune raw19ChunkSupport0 raw19ChunkPlan0 raw19ChunkNode0 := raw19_chunk_evidence_0
  rw [←raw19_edge_values] at hcert
  exact rawPatch_transition_of_literalArcEvidence avoid cover rawPatch19 rawPatch19_positive
    raw19FastOracle raw19CompactLengthOracle
    raw19_fast_oracle_valid raw19_compact_length_summary
    raw19ChunkTargets raw19ChunkSupport0 raw19ChunkPlan0 raw19ChunkNode0
    raw19_chunk_root_support raw19_chunk_root_eq raw19_chunk_plan_valid raw19_chunk_plan_faces hcert f

#print axioms raw19_chunked_transition
end FullTurnCertificate
