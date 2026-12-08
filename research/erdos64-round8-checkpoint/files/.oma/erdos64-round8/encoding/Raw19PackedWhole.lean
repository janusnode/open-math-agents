import Raw19FastInputs
import Raw19CompactLengthInputs
import PackedHybrid

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def raw19ChunkTargets : List NextTarget := []
def raw19ChunkPrune : PartialState (Fin 48) → Bool :=
  lengthDegreePrune raw19FastNeighbors raw19CompactLengthOracle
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

def raw19PooledWords : List (List ℕ) := [[0xff3e251952d83164cda356db29d2,0x1fe1c760c593368d5b37a14ea55ad5ec42,0x1fe1c760c593368d5b6ca54ea55ad5ec42,0x1fe1c760c593368d5b6cd756a53a54654b,0x1fe1c760c593368d5b6ce156a53a54654b,0x1fe1c760c593368d5b6cd74ea55ad5ec42,0x1fe1c760c593368d5b6ce14ea55ad5ec42,0xff3e251952d83164cda356db3852,0x1fe1c760c593368d5b37a1dea53a54654b,0x1fe1c760c59336997263c586d7770e60c2,0xff3e251952d83164cda356db35d2,0xff3e276b56624364cda356cde877,0x1fe1c760c593368d5b3771de347912654b,0x1fe1c760c593368d5b37a1de347912654b,0xff3e276b56624364cda356cddc77,0x1fe1c760c593368d5b6cd7c6a53a54654b],[0x1fe1c760c593368d5b6ce1c6a53a54654b,0xff3e2386edb670e356b57b10a0b9,0x1fe1c760c59336997263c586d53a54654b,0x3fcf8d5abd884c18b266d1ab6d9aea55,0x3fcf8d5abd884c18b266d1ab6d9c2a55,0x1fe1c760c59336997263c54ea55ad5ec42,0xff3e256af6213062ca1c4b36b0d5,0x1fe9b48b12cf4,0x1fe1c760c593368d5b37a1dfb55ad5ec42,0x1fe1c760c59336997263c587b7770e60c2,0xff3e251952d83164cda65c98f152,0x1fe1c760c59336997263c586d55ad5ec42,0xff3e256af6213062ca1c4b36aa55,0x1fe1c760c593368d5b3771dfb53a54654b,0x1fe1c760c593368d5b37a1dfb53a54654b,0x1fe1c760c59336997266cfa34ead74654b],[0xff3e251952d83164cda356db35f1,0xff3e272b56624364cda356db3871,0x3fcf8d5abd884c18b266d32e4c78aa55,0x1fe1c760c593368d5b3771dfb47912654b,0x1fe1c760c593368d5b37a1dfb47912654b,0x1fe1c760c5943891634791de83770e60c2,0x1fe1c760c59438966d61edde83770e60c2,0xff3e2478d1624364cda356cde877,0x1fe1c760c59336997263c586d73a54654b,0x1fe1c760c664d9d3e8376db2a53a54654b,0xff3e251952d83164cda356db3871,0x1fe9b4e946549,0x1fe1c760c59336997263c586a53a54654b,0x1fe1c760c59438966d61a54ea55ad5ec42,0xff3e251952d83164cda65c98f173,0xff3e276eb6624364cda356cddc77],[0xff3e276eb6624364cda356cde877,0x1fe9b49547949,0x1fe1c760c593368d5b3771ded61a54654b,0x1fe1c760c593368d5b3771dfb75912654b,0x1fe1c760c593368d5b3771dfb75a54654b,0x1fe1c760c593368d5b37a1ded61a54654b,0x1fe1c760c593368d5b37a1dfb75912654b,0x1fe1c760c593368d5b37a1dfb75a54654b,0xff3e272b56624364cda356db35f1,0x1fe1c760c593368d5b6cd7c6347912654b,0x1fe1c760c593368d5b6ce1c6347912654b,0x1fe1c760c59336997263c556a53a54654b,0x1fe1c760c59336997263c5d7b7770e60c2,0x1fe1c760c5943891634791b1b3770e60c2,0xff3e23287122c68f235ec6cd5a33,0xff3e249952d83164cda356db3848],[0xff3e256af6213062ca1c4b3d2a55,0x3fcf8d5abd884c18b266d1ab6d9af8d5,0x1fe1c760c593368d5b3771ded61c54654b,0x1fe1c760c593368d5b3771ded61e94654b,0x1fe1c760c593368d5b3771dfb61c54654b,0x1fe1c760c593368d5b3771dfb75e92654b,0x1fe1c760c593368d5b3771dfb75e94654b,0x1fe1c760c593368d5b37a1ded61c54654b,0x1fe1c760c593368d5b37a1ded61e94654b,0x1fe1c760c593368d5b37a1dfb61c54654b,0x1fe1c760c593368d5b37a1dfb75e92654b,0x1fe1c760c593368d5b37a1dfb75e94654b,0x1fe1c760c593368d5b6cd7c7953a54654b,0x1fe1c760c593368d5b6ce1c7953a54654b,0x1fe1c760c59438966d71d7b1b3770e60c2,0x1fe1c760c59438966d71e1b1b3770e60c2],[0x1fe1c760c664d9d3e8376db35f1a54654b,0x1fe1c760c664d9d3e8376db35f1ad5ec42,0x1fe1c760c664d9d3e8376db3871a54654b,0x1fe1c760c664d9d3e8376db3871ad5ec42,0x1fe1c760c593368d5b37a11e375ad5ec42,0x1fe1c760c593368d5b37a1ded61ad5ec42,0x1fe1c760c593368d5b37a1dfb75ad5ec42,0x1fe1c760c593368d5b6cd7c7955ad5ec42,0x1fe1c760c593368d5b6ce1c7955ad5ec42,0x1fe1c760c59336997263c587953a54654b,0x1fe1c760c59336997263c587955ad5ec42,0x1fe1c760c59336997263c587a53a54654b,0x1fe1c760c59438916347d7b1b3770e60c2,0x1fe1c760c59438916347e1b1b3770e60c2,0x1fe1c760c59438966d75edde83770e60c2,0x1fe1c762c99b4cb931e2c36bbd09f3a6cc],[0xff3e249952d83164cda356db35f1,0xff3e252a32a5b062ca1c4b36b0d3,0xff3e257b10983164cda65c98f156,0x3fcf8d4a8ca96c18b266d1ab6d9af8d3,0x7fa6da3458967a73,0x1fe1c760c593368d5b6cd7c7947912654b,0x1fe1c760c593368d5b6ce1c7947912654b,0x1fe1c760c59336997266cfa34ead72654b,0x1fe1c760c59438916375edde83770e60c2,0x1fe1c760c59438966d61ad56a53a54654b,0xff3e2386edb670a956b57b10a0b9,0xff3e2438966d61e94a8ca96c18b2,0xff3e2438966d76eee1cc184c18b2,0xff3e2478d1624364cda356db35f1,0xff3e2478d1624364cda356db3871,0xff3e249952d83164cda356db3871],[0x3fcf8d4a8ca96c18b266d1ab66f43bd3,0x3fcf8d4a8ca96c18b266d1ab6d9af8f2,0x3fcf8d4a8ca96c18b266d1ab6d9c38d3,0x7fa6da3458967a75,0x1fe1c760c593368d5b37a11e375e95ec42,0x1fe1c760c593368d5b37a1ded61c55ec42,0x1fe1c760c593368d5b37a1ded61e95ec42,0x1fe1c760c593368d5b37a1dfb61c55ec42,0x1fe1c760c593368d5b37a1dfb75e95ec42,0x1fe1c760c59336997263c586d73ad5ec42,0x1fe1c760c59438917955a9b1b3770e60c2,0x1fe1c760c59438917971d7b1b3770e60c2,0x1fe1c760c59438917971e1b1b3770e60c2,0x1fe1c760c664d9d3e8376db35f1912654b,0x1fe1c760c664d9d3e8376db3871912654b,0x1fe1c760c664d9d3e877a54ea55ad5ec42],[0x1fe1c7610a0b971dfb598916347912654b,0x1fe1c768d5b37a11e3458966d61c58f265,0x1fe24a932e8f1,0xff3e231612e551a54fbd09f3a6cc,0xff3e2468f224caa34a9d4b566245,0xff3e2468f224caa34a9f2b566245,0xff3e2479126551a54ea5ab3122c6,0xff3e256af6213062ca1c4b36b9d5,0xff3e2768d1624364cda356cddc77,0xff3e2768d1624364cda356cde877,0xff3e276eb1624364cda356cddc77,0xff3e276eb1624364cda356cde877,0x3fcf8d4a8ca96c18b266d1ab66f43bf6,0x1fe9b495479c9,0x1fe9b49547a49,0x1fe9b4e746549],[0x7fa6da4caa3cb9c8,0x7fa6db9d2a32a4f4,0x7fa6db9f4a32a4c8,0x7fa706447a0ddb6ca546549,0x7fa706953a0ddb6c9126551,0x7fa707a75edddc39830984b,0x7fa707bb87306158af8b0da,0x7fa707bb87306158af8b0f6,0x7fa707bb87306158afd30da,0x1fe1c760c59336997263c587a73a54654b,0x1fe1c760c59438916347e9d7b7770e60c2,0x1fe1c760c59438966d77a0ddb6ce14654b,0x1fe1c760c59438967953a9b1b3770e60c2,0x1fe1c760c59438967955a9b1b3770e60c2,0x1fe1c760c59438967971d7b1b3770e60c2,0x1fe1c760c59438967971e1b1b3770e60c2],[0x1fe1c764cda356db385195264478d16243,0xff3e23287122f4e756b57b109831,0xff3e2328712cdae756b57b109831,0xff3e233650e245e756a70d8d9ab4,0xff3e24d9d3e877ed4a8ca96c18cc,0xff3e251a58b0daeee1cc184c25ca,0xff3e252a32a5b062ca1c4b36b0f4,0xff3e254b56624364cda356cde853,0xff3e255a98b0daeee1cc18562bd6,0xff3e255e71624364cda356db35d4,0xff3e256af6213062ca1c48b1baf4,0xff3e256af6213062ca1c48bd39d5,0xff3e256af6213062ca1c4b36b0f4,0xff3e2728d1624364cda356db35f1,0xff3e2728d1624364cda356db3871,0xff3e272e71624364cda356db2a55],[0xff3e272e71624364cda356db35f1,0xff3e272e71624364cda356db3871,0xff3e272e76624364cda356db35f1,0x3fcf8ce1bb6d9c38f2a54654b610a0b9,0x3fcf8d224ca96c18b266d1ab6d9af8f2,0x3fcf8d224ca96c18b266d1ab6d9c38f2,0x3fcf8d5abd884c18b266d1ab6d9af8f2,0x3fcf8d5abd884c18b266d1ab6d9c38f2,0x3fcf8d5abd884c18b266d32e4c78b9d5,0x3fcf8dd68ca96c18b266d1ab66f43bf6,0x1fe9b48917a59,0x1fe9b48967a45,0x7fa6db9d2a32a4f2,0x7fa6dbaf4a32a4c8,0x1fe1c760c593368d5b6cd7ab4e8cf2654b,0x1fe1c760c593368d5b6cd7c7973e92654b],[0x1fe1c760c593368d5b6ce1c7973e92654b,0x1fe1c760c59336997263c587a55ad5ec42,0x1fe1c760c59336997263c5cf953a54654b,0x1fe1c760c59336997263c5cf955ad5ec42,0x1fe1c760c59336997266cfa34ead7c794b,0x1fe1c760c59438916373ad56a53a54654b,0x1fe1c760c59438916373e556a53a54654b,0x1fe1c760c59438916375e956a53a54654b,0x1fe1c760c59438966a53a5de83770e60c2,0x1fe1c760c59438966d61e9d7b7770e60c2,0x1fe1c760c59438966d73e54ea55ad5ec42,0x1fe1c760c59438966d73e556a53a54654b,0x1fe1c760c664d9d3e8376db35f1e52654b,0x1fe1c760c664d9d3e8376db3871e52654b,0x1fe1c760c664d9d3e877ed16347912654b,0x1fe1c762c99b4cb931e2ebdbbd09f3a6cc],[0x1fe1c762ca1c4b36baf6eee1bd09f3a6cc,0x1fe1c768d5b3771dfb458966d61c58f265,0x1fe24a932e8f5,0xff3e23971dfb75e94a8ca96c2141,0xff3e2468f224caa34a9d4e766245,0xff3e2468f224caa34a9e1b566245,0xff3e2468f224caa34a9f2e766245,0xff3e2479126551a54ea73b3122c6,0xff3e24a96c214172e1bb6d9ae951,0xff3e24c62c25ca9323b77a13e74d,0xff3e251a54f0daeee1cc184c25ca,0xff3e251e78b0daeee1cc184c25ca,0xff3e253b56624364cda356db35d4,0xff3e253b56624364cda356db3854,0xff3e253e76624364cda356db35d4,0xff3e253e76624364cda356db3854],[0xff3e254b56624364cda356db35d5,0xff3e254b56624364cda356db3853,0xff3e254b56624364cda356db3855,0xff3e254e76624364cda356db35d5,0xff3e254e76624364cda356db3853,0xff3e254e76624364cda356db3855,0xff3e255b56624364cda356db35d4,0xff3e255b56624364cda356db3854,0xff3e255c36acf6eee1cc18562bd6,0xff3e255e76624364cda356db35d4,0xff3e255e78b0daeee1cc18562bd6,0xff3e256af6213062ca1c4b3d39d5,0xff3e256af6214172e1bb6d9aea55,0xff3e263c5879d4a74b6366ad32e4,0xff3e263c5879f2a34b6366ad32e4,0xff3e263c5879f2a74b6366ad32e4],[0xff3e264c78b0d5a94f5ec6cd5a65,0xff3e264c78b0f3a54f5ec6cd5a65,0xff3e264c78b0f3a94f5ec6cd5a65,0xff3e272b56624364cda356db2a53,0xff3e272b56624364cda356db2a55,0xff3e272e76624364cda356db2a53,0xff3e272e76624364cda356db2a55,0x3fcf8d224ca96c18b266d1ab66f43bf6,0x3fcf8d3a7d0efdbaf4a54654b60c664d,0x3fcf8dce8ca96c18b266d1ab6d9af8f2,0xff3e455ad5ec4260c593368d5b37a1dfb54,0xff3e455ad5ec4260c593368d5b37a1dfb75,0xff3e455ad5ec4260c593368d5b6cd7c7954,0xff3e455ad5ec4260c593368d5b6ce1c7954,0x1fe9b495279d1,0x7fa6da4caa3cfa48],[0x7fa6da551a5cfa49,0x7fa6da551a5d7a49,0x7fa6db952a32a4f3,0x7fa6dbad2a32a4f4,0x1fe9b88d16259e9cf947,0x1fe9b89126551e5cfa47,0x1fe9b8e54e9519527a73,0x1fe9b8e9ce9519526475,0x1fe9b8ebdbbb87306158,0x7fa707a75edddc39830ac57,0x1fe1c760c593368d5b6cd7ab4e8cf4654b,0x1fe1c760c593368d5b6cd7c6d61a54654b,0x1fe1c760c593368d5b6cd7c6d61c54654b,0x1fe1c760c593368d5b6cd7c6d61e94654b,0x1fe1c760c593368d5b6cd7c7961c54654b,0x1fe1c760c593368d5b6cd7c7973912654b],[0x1fe1c760c593368d5b6cd7c7973a54654b,0x1fe1c760c593368d5b6cd7c7973e94654b,0x1fe1c760c593368d5b6ce1c6d61a54654b,0x1fe1c760c593368d5b6ce1c6d61c54654b,0x1fe1c760c593368d5b6ce1c6d61e94654b,0x1fe1c760c593368d5b6ce1c7961c54654b,0x1fe1c760c593368d5b6ce1c7973912654b,0x1fe1c760c593368d5b6ce1c7973a54654b,0x1fe1c760c593368d5b6ce1c7973e94654b,0x1fe1c760c59336997263c587a73ad5ec42,0x1fe1c760c59336997263c587a73e52654b,0x1fe1c760c59336997266cf4ea55ad5ec42,0x1fe1c760c59336997266cfd6347912654b,0x1fe1c760c59336997266cfd7b7770e60c2,0x1fe1c760c5943891634791d7a73ad5ec42,0x1fe1c760c59438916375e9cf953a54654b],[0x1fe1c760c59438916375e9cf955ad5ec42,0x1fe1c760c59438917a73ad56a53a54654b,0x1fe1c760c59438917a73e54ea55ad5ec42,0x1fe1c760c59438917a73e556a53a54654b,0x1fe1c760c59438966d61e9cf953a54654b,0x1fe1c760c59438966d61e9cf955ad5ec42,0x1fe1c760c59438967a73a54ea55ad5ec42,0x1fe1c760c59438967a73ad56a53a54654b,0x1fe1c760c59438967a73e54ea55ad5ec42,0x1fe1c760c59438967a73e556a53a54654b,0x1fe1c760c664d9d3e8376db35f1e54654b,0x1fe1c760c664d9d3e8376db3871e54654b,0x1fe1c760c664d9d3e877edd7a47912654b,0x1fe1c760c664d9d3e877edd7a53a54654b,0x1fe1c760c664d9d3e877edd7a73912654b,0x1fe1c760c664d9d3e877edd7a73a54654b],[0x1fe1c762c99b4cb93367eb223d09f3a6cc,0x1fe1c762c99b4cb93367ebdbbd09f3a6cc,0x1fe1c762ca1c48b1a3c893dbbd09f3a6cc,0x1fe1c764cda356db35f1e5cfa758d16243,0x1fe1c764cda356db3871e5cfa758d16243,0x1fe1c76ee1cc18562bd6ab529d2a3dbbd0,0x1fe1c7b587163c99b3e8d3ab5ece1c7973,0x1fe1d760c593368d5b6cd7c7961b567b77a0ddc39830ac57ad56a53a54654b,0x1fe1d760c593368d5b6cd7c7973b567b77a0ddc39830ac57ad56a53a54654b,0x1fe1d760c593368d5b6cd7c7973e9d7b77a0ddc39830ac57ad56a53a54654b,0x1fe1d760c593368d5b6ce1c7961b567b77a0ddc39830ac57ad56a53a54654b,0x1fe1d760c593368d5b6ce1c7973e9d7b77a0ddc39830ac57ad56a53a54654b,0x1fe1d760c59336997266cfa34ead7b1b37a1dfb75e92e551a54ea55ad5ec42,0x1fe1d760c5943891634791cfa75edddc376cd5a65c99b3e8d3ab5ece12654b,0x1fe1d760c664d9d3e8376cd5a65c99b3e8d3ab5ece1c7973e9d7b7770e60c2,0x1fe1d760c664d9d3e8376db35f1e5cfa75edddc39830ac57ad56a53a54654b],[0xff3e2328712cf4e756b57b109831,0xff3e233650e259e756a70d8d9ab4,0xff3e2346ad9bd0ef4a9e1c58f265,0xff3e2386f43bf6eb56b57b10a0b9,0xff3e238ef6acf4e756b57b10a0b9,0xff3e238ef6b0e2e756b57b10a0b9,0xff3e238ef6b0f4e756b57b10a0b9,0xff3e238efdacdae756b57b10a0b9,0xff3e238efdad59e756b57b10a0b9,0xff3e238efdad61e756b57b10a0b9,0xff3e238efdb0e2e756b57b10a0b9,0xff3e238efdbaf4e756b57b10a0b9,0xff3e24184c25caa34a9f5edddc39,0xff3e2438966d61eb4a8ca96c18b2,0xff3e2488f1baf4e756a53a546549,0xff3e249952d83164cda65c99b3c8],[0xff3e24a93223c6eee1bb6d94e951,0xff3e24a96c214172e1bb6d94e951,0xff3e24d9d3e8778f224ca96c18cc,0xff3e251952d83164cda65c99b3d2,0xff3e251a58b0f6eee1cc184c25ca,0xff3e251a5d30daeee1cc184c25ca,0xff3e254eb6624364cda356cde853,0xff3e255a96acf6eee1cc18562bd6,0xff3e255a96b0f6eee1cc18562bd6,0xff3e255a98b0f6eee1cc18562bd6,0xff3e255a9d2cdaeee1cc18562bd6,0xff3e255a9d30daeee1cc18562bd6,0xff3e265c98f161e756a70d8d9ab4,0x3fcf8d5abd884c18b266d32e4cd9ea55,0x3fcf8dce8ca96c18b266d1ab6d9c38f2,0xff3e455ad5ec4260c593368d5b6cd7c7973],[0xff3e455ad5ec4260c593368d5b6ce1c7973,0x7fa6da4caa3d3ac8,0x7fa6da551a5d39c9,0x7fa6da8ca93cfa52,0x7fa6dba73a32a4c8,0x1fe9b87306158ebdbbb8,0x1fe9b8932a8d2e7d3ac8,0x1fe9b8932a8d2ebd39c8,0x1fe9b8e7ca9519526474,0x1fe9b8e94e9519527973,0x1fe9b8e9d69519526473,0x1fe9b8efdbad88505cb8,0x7fa705cc18562bf4ebdbbb8,0x7fa7079f2a74a8ca9323af4,0x7fa707bf6ebd2bd88505cb8]]
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw19PatternAssignment0 : Fin 12 → Option (Fin 48) := packedAssignment 0xfffffffffffffef187
def raw19PatternAssignment1 : Fin 12 → Option (Fin 48) := packedAssignment 0xfffffffffffffef187
def raw19PatternAssignment2 : Fin 12 → Option (Fin 48) := packedAssignment 0xfffffffffffffef187
def raw19PatternAssignment3 : Fin 12 → Option (Fin 48) := packedAssignment 0x67fffffffffffef187
def raw19PatternAssignment3397 : Fin 12 → Option (Fin 48) := packedAssignment 0x23fffffffffffef187
def raw19PatternAssignment3398 : Fin 12 → Option (Fin 48) := packedAssignment 0x23fffffffffffef187
def raw19PatternAssignment3399 : Fin 12 → Option (Fin 48) := packedAssignment 0x23fffffffffffef187
def raw19PatternJobs0 : List (ℕ×List ℕ) := [(510,[])]
def raw19PatternJobs1 : List (ℕ×List ℕ) := [(188,[61,61,61,282,49,49,49,188,188,361]),(266,[75,73,71,72,55,53]),(203,[61,260,24,8,8,148,148]),(269,[61,100,24,8,8,148,148])]
def raw19PatternJobs2 : List (ℕ×List ℕ) := [(331,[93,92,146,146,146,146,362,359]),(332,[74,74,43,142,43,142,257,259]),(334,[93,92,100,100,24,24,8,8,8,8,1,1,1,1]),(335,[93,92,23,23,8,8,1,1,1,1])]
def raw19PatternJobs3 : List (ℕ×List ℕ) := [(337,[63,62,143,254,143,254,354,355]),(338,[63,62,63,62]),(340,[63,62]),(341,[63,62])]
def raw19PatternJobs4 : List (ℕ×List ℕ) := [(343,[75,75,73,73,71,71,72,72,55,55,53,53]),(344,[316,103]),(346,[302,103]),(347,[300,103])]
def raw19PatternJobs5 : List (ℕ×List ℕ) := [(397,[58,57]),(398,[54,54]),(400,[58,57,23,23,8,8,1,1,1,1]),(401,[58,57,58,57,1,1])]
def raw19PatternJobs6 : List (ℕ×List ℕ) := [(403,[110,109]),(404,[110,109]),(406,[110,109]),(407,[139,139])]
def raw19PatternJobs7 : List (ℕ×List ℕ) := [(409,[74,74,43,43,43,43,259,257]),(410,[126,125,126,125]),(412,[126,125]),(413,[104,104])]
def raw19PatternJobs8 : List (ℕ×List ℕ) := [(415,[111,96,164,96]),(418,[111,96]),(419,[111,96]),(421,[130,130,160,31])]
def raw19PatternJobs9 : List (ℕ×List ℕ) := [(424,[74,74,74]),(425,[54,54,54]),(463,[104,104,104]),(464,[36,36,36])]
def raw19PatternJobs10 : List (ℕ×List ℕ) := [(466,[124,123,124,123,122,122,1,1]),(469,[174,173]),(470,[174,173]),(472,[139,139])]
def raw19PatternJobs11 : List (ℕ×List ℕ) := [(475,[54,54]),(476,[102,101]),(478,[102,101]),(479,[102,101])]
def raw19PatternJobs12 : List (ℕ×List ℕ) := [(481,[181,180]),(484,[181,180]),(485,[137,137]),(487,[205,204,205,204])]
def raw19PatternJobs13 : List (ℕ×List ℕ) := [(490,[54,54,49]),(491,[36,36,49]),(496,[42,32,7,10]),(497,[42,32,7,10])]
def raw19PatternJobs14 : List (ℕ×List ℕ) := [(502,[210,210,309,196]),(503,[306,196]),(529,[159,158,79,78,156,18,157,27,0,0,2,2,2,4,3,6,5]),(530,[13,13,13,13,13,13,13,13,0,0,13,13,13,13,13,13,13])]
def raw19PatternJobs15 : List (ℕ×List ℕ) := [(535,[177,176,175,0,0,163,169]),(536,[177,176,175,0,0,163,169]),(541,[36,36,36,36,36,36]),(542,[37,37,37,37,4,3])]
def raw19PatternJobs16 : List (ℕ×List ℕ) := [(544,[206,206,198,197,4,3]),(547,[217,247]),(550,[137,137]),(553,[278,271])]
def raw19PatternJobs17 : List (ℕ×List ℕ) := [(556,[36,36,144]),(557,[13,13,144]),(562,[217,247,258,141,143,141]),(563,[39,39,258,141,143,141])]
def raw19PatternJobs18 : List (ℕ×List ℕ) := [(568,[299,298,82,80]),(569,[37,37,37,37]),(607,[13,13,23,23,13,23,13,23,13,0,23,0,13,187,13,13,13,13,13,161,171,13,13,13,13,13,13,13,13]),(608,[129,129,23,23,290,23,291,23,289,147,23,147,4,3,4,3,161,171,6,5,6,5,83,81,16,15])]
def raw19PatternJobs19 : List (ℕ×List ℕ) := [(613,[39,39,39,39,0,0,39,39,106,39,39,39,17,39]),(619,[37,37,37,37,37,4,3]),(622,[13,13,13,13,13,261,13,13]),(628,[338,39,335,360,255,356,255])]
def raw19PatternJobs20 : List (ℕ×List ℕ) := [(634,[192,191,190,262,145,145,256,43,142,43,43]),(635,[192,191,190,262,145,145,256,43,142,43,43]),(685,[308,307,284,115,115,287,115,288,115,41,147,115,147,4,3,4,3,116,116,334,19,170,170,6,5,6,5,199,199,116,116,17,170,16,15,84,84,84,84,84,84]),(700,[129,129,304,365,263,41,286,4,3,263,358,189,353,189,189])]
def raw19PatternJobs21 : List (ℕ×List ℕ) := [(751,[])]
def raw19PatternJobs22 : List (ℕ×List ℕ) := [(0,[315,313,305,79,78,79,78,79,78,94,94,314,311,207,207,33,48,33,56,94,94,38,38,38,38,95,95,11,11,310,312,38,38,11,178,95,95,95,95]),(176,[41,18,18,18,89,89,89,48,243,94,38,194,194,11,202,38,245,292,296]),(254,[41,45,45,45,38,41,11,40,40,153,294]),(191,[41,27,27,27,90,90,90,48,244,94,38,195,195,11,203,38,246,293,297])]
def raw19PatternJobs23 : List (ℕ×List ℕ) := [(257,[41,105,105,105,38,41,11,121,121,281,295]),(182,[0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(260,[0,46,46,0,0]),(197,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])]
def raw19PatternJobs24 : List (ℕ×List ℕ) := [(263,[0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(188,[2,2,2,2,2,2,238,2,2,2,2]),(203,[2,2,2,2,2,2,2,133,133,2,2,2,2,239,2,2,214,2,2]),(269,[2,2,2,2,132,132,2,2,2,2,237,2,2,212,2,2])]
def raw19PatternJobs25 : List (ℕ×List ℕ) := [(319,[4,3,4,3,4,3,4,3,48,48,226,224,4,3,4,3,4,3,4,3,11,11,4,3,4,3,229,227,4,3,4,3]),(320,[4,3,4,3,4,3,11,11,4,3,4,3,4,3,4,3]),(322,[4,3,4,3,4,3,4,3,4,3,4,3,11,11,4,3,4,3,4,3,4,3]),(323,[120,120,119,119,117,117,118,118])]
def raw19PatternJobs26 : List (ℕ×List ℕ) := [(325,[20,19,20,19,20,19,20,19,48,48,221,220,20,19,20,19,11,11,20,19,20,19,223,222,20,19,20,19]),(326,[20,19,26,26,26,26,11,11,20,19]),(328,[106,19,22,22,22,22,22,22,48,48,231,230,106,184,106,184,348,11,162,135,162,135,321,233,106,19,320,235]),(329,[20,19,98,98,98,98,11,11,172,172])]
def raw19PatternJobs27 : List (ℕ×List ℕ) := [(331,[6,5,6,5,6,5,6,5,6,5,6,5,11,241,6,5,6,5,6,5,6,5]),(332,[75,75,73,73,71,71,72,72]),(334,[6,5,6,5,6,5,6,5,48,134,225,134,6,5,6,5,6,5,6,5,11,242,6,5,6,5,228,215,6,5,6,5]),(335,[6,5,6,5,6,5,11,240,6,5,6,5,6,5,6,5])]
def raw19PatternJobs28 : List (ℕ×List ℕ) := [(337,[7,10,46,46,46,46,7,10,7,10]),(340,[7,10,7,10,7,10,7,10,7,10,7,10,7,10,7,10,7,10,7,10,7,10,7,10,7,10,7,10]),(341,[7,10,7,10,7,10,7,10,7,10,7,10,7,10,7,10,7,10]),(346,[303,31,45,31,45,31,45,31,38,31,155,31,11,11,40,40,40,40,153,153,155,31])]
def raw19PatternJobs29 : List (ℕ×List ℕ) := [(347,[301,31,21,21,21,21,11,11,18,18,18,18,91,91,155,31]),(385,[83,81,59,59,59,59,11,11,27,27,27,27,193,193,83,81]),(386,[83,81,44,44,83,81]),(388,[120,120,119,119,117,117,118,118])]
def raw19PatternJobs30 : List (ℕ×List ℕ) := [(391,[17,65,17,34,17,34,17,11,17,28,17,28,17,11,17,65,17,64]),(392,[17,65,17,65]),(394,[17,65,17,98,17,98,17,11,17,172]),(397,[16,15,16,15,16,15,11,11,16,15,16,15,16,15,16,15])]
def raw19PatternJobs31 : List (ℕ×List ℕ) := [(398,[55,55,53,53]),(400,[16,15,16,15,16,15,11,11,16,15,16,15,16,15,16,15]),(401,[86,86,85,85]),(403,[248,99,26,26,26,26,11,11,107,166])]
def raw19PatternJobs32 : List (ℕ×List ℕ) := [(404,[185,185]),(406,[114,99,34,34,34,34,11,11,28,28,28,28,11,11,114,99,64,64]),(407,[114,323,22,22]),(409,[75,75,73,73,71,71,72,72])]
def raw19PatternJobs33 : List (ℕ×List ℕ) := [(412,[82,80,21,21,21,21,11,11,18,18,18,18,91,91,82,80]),(413,[82,80,44,44,82,80]),(418,[248,32,42,32,42,32,42,32,107,32]),(419,[42,32,42,32])]
def raw19PatternJobs34 : List (ℕ×List ℕ) := [(451,[86,86,85,85]),(452,[24,24]),(457,[183,182,183,182]),(458,[183,182])]
def raw19PatternJobs35 : List (ℕ×List ℕ) := [(463,[88,87,88,87,88,87]),(464,[30,30]),(466,[86,86,85,85]),(469,[253,252,97,97])]
def raw19PatternJobs36 : List (ℕ×List ℕ) := [(470,[140,164]),(472,[251,251,22,22]),(475,[55,55,53,53]),(476,[77,76])]
def raw19PatternJobs37 : List (ℕ×List ℕ) := [(478,[77,76,77,76,77,76]),(479,[24,24]),(481,[179,185]),(484,[179,113,213,113])]
def raw19PatternJobs38 : List (ℕ×List ℕ) := [(485,[179,113]),(490,[55,55,53,53]),(491,[30,30]),(529,[24,24,24,24])]
def raw19PatternJobs39 : List (ℕ×List ℕ) := [(530,[8,8,8,8]),(535,[352,351,22,22]),(536,[131,112,22,22]),(541,[30,30,30,30,30,30])]
def raw19PatternJobs40 : List (ℕ×List ℕ) := [(542,[127,127,200,200,44,44]),(544,[24,24,24,24,24,24]),(547,[140,140,164,140]),(550,[250,250,97,97])]
def raw19PatternJobs41 : List (ℕ×List ℕ) := [(553,[279,272,274,267]),(556,[30,30,30,30]),(557,[8,8,8,8]),(562,[350,249])]
def raw19PatternJobs42 : List (ℕ×List ℕ) := [(563,[131,249]),(607,[8,8,8,8,8,8,8,8,8,8,8,8,8,33,56,8,8]),(608,[1,1,1,1,1,1,1,1,1,1,1,1,1,33,56,1,1]),(613,[112,131,349,64,64,112,112,34,34,28,28,34,34,33,56,33,56,28,28])]
def raw19PatternJobs43 : List (ℕ×List ℕ) := [(619,[127,127,283,79,78,91,91,21,21,18,18,21,21,33,322,18,18]),(622,[8,8,8,8,8,8,8,8,8,8,8,8,8,33,56,8,8]),(628,[112,131,339,107,166,26,26,26,26,33,56]),(634,[280,273,266,276,269,275,268,277,270])]
def raw19PatternJobs44 : List (ℕ×List ℕ) := [(635,[1,1,1,1,1,1,1,1,1]),(685,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,33,342,33,56,1,1,1,1,1,1,167,167,1,1,1,1,167,178]),(700,[1,1,1,1,1,1,1,1,1,1,1,1,1,33,333,1,1,1,1,1,1,1,1])]
def raw19PatternJobs45 : List (ℕ×List ℕ) := [(188,[61,25,9,9,49,49,49,188]),(266,[70,68,66,67,52,50]),(203,[61,260]),(269,[61,100])]
def raw19PatternJobs46 : List (ℕ×List ℕ) := [(331,[93,92]),(332,[69,69]),(334,[93,92,100,100]),(335,[93,92,23,187])]
def raw19PatternJobs47 : List (ℕ×List ℕ) := [(337,[63,62]),(340,[63,62]),(341,[63,62]),(343,[70,70,68,68,66,66,67,67,52,52,50,50])]
def raw19PatternJobs48 : List (ℕ×List ℕ) := [(344,[149,149]),(346,[317,103]),(347,[154,103]),(397,[58,57])]
def raw19PatternJobs49 : List (ℕ×List ℕ) := [(398,[51,51]),(400,[58,57,23,23]),(401,[58,57,58,57]),(403,[110,109])]
def raw19PatternJobs50 : List (ℕ×List ℕ) := [(406,[110,109]),(407,[138,138]),(409,[69,69]),(412,[154,154])]
def raw19PatternJobs51 : List (ℕ×List ℕ) := [(413,[126,125]),(418,[111,96]),(419,[111,96]),(421,[130,130,149,149])]
def raw19PatternJobs52 : List (ℕ×List ℕ) := [(424,[69,69,69]),(425,[51,51,51]),(463,[124,123,122]),(464,[35,35,35])]
def raw19PatternJobs53 : List (ℕ×List ℕ) := [(466,[124,123,9,9,122,9]),(469,[174,173]),(472,[138,138]),(475,[51,51])]
def raw19PatternJobs54 : List (ℕ×List ℕ) := [(478,[102,101]),(479,[102,101]),(484,[181,180]),(485,[136,136])]
def raw19PatternJobs55 : List (ℕ×List ℕ) := [(490,[51,51,49]),(491,[35,35,49]),(529,[159,158,79,78,156,18,157,27,0,337,2,2,2,4,3,6,5]),(530,[12,12,12,12,12,12,12,12,336,0,12,12,12,12,12,12,12])]
def raw19PatternJobs56 : List (ℕ×List ℕ) := [(535,[177,176,175,0,0,163,169]),(541,[35,35,35,35,35,35]),(544,[209,209,198,197,4,3]),(550,[136,136])]
def raw19PatternJobs57 : List (ℕ×List ℕ) := [(556,[35,35,144]),(557,[12,12,144]),(607,[12,12,23,23,12,186,12,186,12,0,186,0,12,187,12,12,12,12,12,161,171,12,12,12,12,12,12,12,12]),(622,[12,12,12,12,12,261,12,12])]
def raw19PatternJobs58 : List (ℕ×List ℕ) := [(0,[318,319,285,79,78,201,201,60,60,208,208,128,128,60,60,33,47,33,56,159,158,25,25,25,25,9,9,14,14,128,128,25,25,14,178,9,9,9,9]),(176,[41,18,18,18,89,89,89,47,243,156,25,25,9,14,202,25,245,9,9]),(254,[41,45,45,60,25,9,14,40,40,9,9]),(191,[41,27,27,27,90,90,90,47,244,157,25,25,9,14,203,25,246,9,9])]
def raw19PatternJobs59 : List (ℕ×List ℕ) := [(257,[41,105,105,60,25,9,14,121,121,9,9]),(182,[0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(260,[0,46,219,0,0]),(197,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])]
def raw19PatternJobs60 : List (ℕ×List ℕ) := [(263,[0,0,232,0,0,0,0,234,0,0,0,0,0,0]),(188,[2,2,2,2,2,2,238,2,2,2,2]),(203,[2,2,2,2,2,2,2,133,133,2,2,2,2,239,2,2,214,2,2]),(269,[2,2,2,2,132,132,2,2,2,2,237,2,2,212,2,2])]
def raw19PatternJobs61 : List (ℕ×List ℕ) := [(319,[4,3,4,3,4,3,4,3,47,47,226,224,4,3,4,3,4,3,4,3,14,14,4,3,4,3,229,227,4,3,4,3]),(320,[4,3,4,3,4,3,14,108,4,3,4,3,4,3,4,3]),(322,[4,3,4,3,4,3,4,3,4,3,4,3,14,14,4,3,4,3,4,3,4,3]),(323,[265,364,151,151,150,150,152,152])]
def raw19PatternJobs62 : List (ℕ×List ℕ) := [(325,[20,19,20,19,20,236,20,19,47,47,221,220,20,19,20,236,14,14,20,19,20,19,223,222,20,19,20,19]),(326,[20,19,26,340,165,26,14,108,20,341]),(328,[331,19,22,22,22,232,22,22,47,47,231,230,330,184,325,234,329,14,327,135,162,135,328,233,326,19,324,235]),(331,[6,5,6,5,6,5,6,5,6,5,6,5,14,241,6,5,6,5,6,5,6,5])]
def raw19PatternJobs63 : List (ℕ×List ℕ) := [(332,[70,70,68,68,66,66,67,67]),(334,[6,5,6,5,6,5,6,5,47,134,225,134,6,5,6,5,6,5,6,5,14,242,6,5,6,5,228,215,6,5,6,5]),(335,[6,5,6,5,6,5,14,240,6,5,6,5,6,5,6,5]),(337,[7,10,46,46,46,219,7,10,7,10])]
def raw19PatternJobs64 : List (ℕ×List ℕ) := [(340,[7,10,7,10,7,216,7,10,7,10,7,10,7,10,7,216,7,10,7,10,7,10,7,10,7,10,7,10]),(341,[7,10,7,345,168,10,7,108,7,343,7,344,7,108,7,347,7,346]),(346,[160,31,45,31,45,31,60,60,25,25,9,9,14,14,40,40,40,40,9,9,9,9]),(347,[160,31,21,21,21,21,14,108,18,18,18,18,9,9,9,9])]
def raw19PatternJobs65 : List (ℕ×List ℕ) := [(385,[83,81,59,59,59,59,14,14,27,27,27,27,9,9,9,9]),(386,[83,81,44,44,9,9]),(388,[366,265,151,151,150,150,152,152]),(389,[264,357])]
def raw19PatternJobs66 : List (ℕ×List ℕ) := [(391,[17,65,17,34,17,168,17,14,17,28,17,28,17,14,17,65,17,64]),(392,[17,65,17,218]),(397,[16,15,16,15,16,15,14,14,16,15,16,15,16,15,16,15]),(398,[52,52,50,50])]
def raw19PatternJobs67 : List (ℕ×List ℕ) := [(400,[16,15,16,15,16,15,14,14,16,15,16,15,16,15,16,15]),(403,[211,99,26,26,26,165,14,14,107,166]),(406,[114,99,34,34,34,168,14,14,28,28,28,28,14,14,114,99,64,64]),(409,[70,70,68,68,66,66,67,67])]
def raw19PatternJobs68 : List (ℕ×List ℕ) := [(412,[82,80,21,21,21,21,14,14,18,18,18,18,9,9,9,9]),(413,[82,80,44,44,9,9]),(418,[211,32,42,32,42,165,42,32,107,32]),(419,[42,32,42,218])]
def raw19PatternJobs69 : List (ℕ×List ℕ) := [(454,[363,264]),(463,[88,87,88,87,88,87]),(464,[29,29]),(469,[253,252,97,97])]
def raw19PatternJobs70 : List (ℕ×List ℕ) := [(475,[52,52,50,50]),(478,[77,76,77,76,77,76]),(484,[332,113,213,113]),(490,[52,52,50,50])]
def raw19PatternJobs71 : List (ℕ×List ℕ) := [(491,[29,29]),(541,[29,29,29,29,29,29]),(556,[29,29,29,29])]
def raw19ChunkNode3399 : AssignmentTree 48 := .node raw19PatternAssignment3399 ((((raw19PatternJobs58.map (patternJobTree raw19PatternAssignment3399 raw19ChunkFace3))++((raw19PatternJobs59.map (patternJobTree raw19PatternAssignment3399 raw19ChunkFace3))++(raw19PatternJobs60.map (patternJobTree raw19PatternAssignment3399 raw19ChunkFace3))))++(((raw19PatternJobs61.map (patternJobTree raw19PatternAssignment3399 raw19ChunkFace3))++(raw19PatternJobs62.map (patternJobTree raw19PatternAssignment3399 raw19ChunkFace3)))++((raw19PatternJobs63.map (patternJobTree raw19PatternAssignment3399 raw19ChunkFace3))++(raw19PatternJobs64.map (patternJobTree raw19PatternAssignment3399 raw19ChunkFace3)))))++(((raw19PatternJobs65.map (patternJobTree raw19PatternAssignment3399 raw19ChunkFace3))++((raw19PatternJobs66.map (patternJobTree raw19PatternAssignment3399 raw19ChunkFace3))++(raw19PatternJobs67.map (patternJobTree raw19PatternAssignment3399 raw19ChunkFace3))))++(((raw19PatternJobs68.map (patternJobTree raw19PatternAssignment3399 raw19ChunkFace3))++(raw19PatternJobs69.map (patternJobTree raw19PatternAssignment3399 raw19ChunkFace3)))++((raw19PatternJobs70.map (patternJobTree raw19PatternAssignment3399 raw19ChunkFace3))++(raw19PatternJobs71.map (patternJobTree raw19PatternAssignment3399 raw19ChunkFace3))))))
def raw19ChunkNode3398 : AssignmentTree 48 := .node raw19PatternAssignment3398 [raw19ChunkNode3399]
def raw19ChunkNode3397 : AssignmentTree 48 := .node raw19PatternAssignment3397 ((([raw19ChunkNode3398]++((raw19PatternJobs45.map (patternJobTree raw19PatternAssignment3397 raw19ChunkFace1))++(raw19PatternJobs46.map (patternJobTree raw19PatternAssignment3397 raw19ChunkFace1))))++(((raw19PatternJobs47.map (patternJobTree raw19PatternAssignment3397 raw19ChunkFace1))++(raw19PatternJobs48.map (patternJobTree raw19PatternAssignment3397 raw19ChunkFace1)))++((raw19PatternJobs49.map (patternJobTree raw19PatternAssignment3397 raw19ChunkFace1))++(raw19PatternJobs50.map (patternJobTree raw19PatternAssignment3397 raw19ChunkFace1)))))++(((raw19PatternJobs51.map (patternJobTree raw19PatternAssignment3397 raw19ChunkFace1))++((raw19PatternJobs52.map (patternJobTree raw19PatternAssignment3397 raw19ChunkFace1))++(raw19PatternJobs53.map (patternJobTree raw19PatternAssignment3397 raw19ChunkFace1))))++(((raw19PatternJobs54.map (patternJobTree raw19PatternAssignment3397 raw19ChunkFace1))++(raw19PatternJobs55.map (patternJobTree raw19PatternAssignment3397 raw19ChunkFace1)))++((raw19PatternJobs56.map (patternJobTree raw19PatternAssignment3397 raw19ChunkFace1))++(raw19PatternJobs57.map (patternJobTree raw19PatternAssignment3397 raw19ChunkFace1))))))
def raw19ChunkNode3 : AssignmentTree 48 := .node raw19PatternAssignment3 (((((raw19PatternJobs22.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))++(raw19PatternJobs23.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3)))++((raw19PatternJobs24.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))++((raw19PatternJobs25.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))++(raw19PatternJobs26.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3)))))++(((raw19PatternJobs27.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))++((raw19PatternJobs28.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))++(raw19PatternJobs29.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))))++((raw19PatternJobs30.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))++((raw19PatternJobs31.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))++(raw19PatternJobs32.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))))))++((((raw19PatternJobs33.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))++((raw19PatternJobs34.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))++(raw19PatternJobs35.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))))++((raw19PatternJobs36.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))++((raw19PatternJobs37.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))++(raw19PatternJobs38.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3)))))++(((raw19PatternJobs39.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))++((raw19PatternJobs40.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))++(raw19PatternJobs41.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))))++((raw19PatternJobs42.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))++((raw19PatternJobs43.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3))++(raw19PatternJobs44.map (patternJobTree raw19PatternAssignment3 raw19ChunkFace3)))))))
def raw19ChunkNode2 : AssignmentTree 48 := .node raw19PatternAssignment2 ([raw19ChunkNode3]++(raw19PatternJobs21.map (patternJobTree raw19PatternAssignment2 raw19ChunkFace2)))
def raw19ChunkNode1 : AssignmentTree 48 := .node raw19PatternAssignment1 (((([raw19ChunkNode2]++(raw19PatternJobs1.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1)))++((raw19PatternJobs2.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1))++((raw19PatternJobs3.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1))++(raw19PatternJobs4.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1)))))++(((raw19PatternJobs5.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1))++(raw19PatternJobs6.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1)))++((raw19PatternJobs7.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1))++((raw19PatternJobs8.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1))++(raw19PatternJobs9.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1))))))++((((raw19PatternJobs10.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1))++(raw19PatternJobs11.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1)))++((raw19PatternJobs12.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1))++((raw19PatternJobs13.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1))++(raw19PatternJobs14.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1)))))++(((raw19PatternJobs15.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1))++((raw19PatternJobs16.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1))++(raw19PatternJobs17.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1))))++((raw19PatternJobs18.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1))++((raw19PatternJobs19.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1))++(raw19PatternJobs20.map (patternJobTree raw19PatternAssignment1 raw19ChunkFace1)))))))
def raw19ChunkNode0 : AssignmentTree 48 := .node raw19PatternAssignment0 ([raw19ChunkNode1]++([raw19ChunkNode3397]++(raw19PatternJobs0.map (patternJobTree raw19PatternAssignment0 raw19ChunkFace0))))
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
theorem raw19_chunk_children_0 :
    checkRefinementChildren raw19ChunkPrune raw19ChunkSupport0 raw19ChunkNode0.assignment
      raw19ChunkRefFace0 (candidatePatterns raw19ChunkRefFace0.face raw19ChunkNode0.assignment)
      raw19ChunkNode0.children=true := by decide +kernel
theorem raw19_chunk_children_1 :
    checkRefinementChildren raw19ChunkPrune raw19ChunkSupport1 raw19ChunkNode1.assignment
      raw19ChunkRefFace1 (candidatePatterns raw19ChunkRefFace1.face raw19ChunkNode1.assignment)
      raw19ChunkNode1.children=true := by decide +kernel
theorem raw19_chunk_children_2 :
    checkRefinementChildren raw19ChunkPrune raw19ChunkSupport2 raw19ChunkNode2.assignment
      raw19ChunkRefFace2 (candidatePatterns raw19ChunkRefFace2.face raw19ChunkNode2.assignment)
      raw19ChunkNode2.children=true := by decide +kernel
theorem raw19_chunk_children_3 :
    checkRefinementChildren raw19ChunkPrune raw19ChunkSupport3 raw19ChunkNode3.assignment
      raw19ChunkRefFace3 (candidatePatterns raw19ChunkRefFace3.face raw19ChunkNode3.assignment)
      raw19ChunkNode3.children=true := by decide +kernel
theorem raw19_chunk_children_3397 :
    checkRefinementChildren raw19ChunkPrune raw19ChunkSupport1 raw19ChunkNode3397.assignment
      raw19ChunkRefFace1 (candidatePatterns raw19ChunkRefFace1.face raw19ChunkNode3397.assignment)
      raw19ChunkNode3397.children=true := by decide +kernel
theorem raw19_chunk_children_3398 :
    checkRefinementChildren raw19ChunkPrune raw19ChunkSupport2 raw19ChunkNode3398.assignment
      raw19ChunkRefFace2 (candidatePatterns raw19ChunkRefFace2.face raw19ChunkNode3398.assignment)
      raw19ChunkNode3398.children=true := by decide +kernel
theorem raw19_chunk_children_3399 :
    checkRefinementChildren raw19ChunkPrune raw19ChunkSupport3 raw19ChunkNode3399.assignment
      raw19ChunkRefFace3 (candidatePatterns raw19ChunkRefFace3.face raw19ChunkNode3399.assignment)
      raw19ChunkNode3399.children=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw19_pattern_checked_0 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport1 raw19ChunkPlan1 raw19PatternAssignment0
      raw19ChunkFace0 raw19PatternJobs0=true := by decide +kernel
theorem raw19_pattern_checked_1 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs1=true := by decide +kernel
theorem raw19_pattern_checked_2 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs2=true := by decide +kernel
theorem raw19_pattern_checked_3 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs3=true := by decide +kernel
theorem raw19_pattern_checked_4 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs4=true := by decide +kernel
theorem raw19_pattern_checked_5 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs5=true := by decide +kernel
theorem raw19_pattern_checked_6 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs6=true := by decide +kernel
theorem raw19_pattern_checked_7 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs7=true := by decide +kernel
theorem raw19_pattern_checked_8 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs8=true := by decide +kernel
theorem raw19_pattern_checked_9 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs9=true := by decide +kernel
theorem raw19_pattern_checked_10 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs10=true := by decide +kernel
theorem raw19_pattern_checked_11 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs11=true := by decide +kernel
theorem raw19_pattern_checked_12 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs12=true := by decide +kernel
theorem raw19_pattern_checked_13 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs13=true := by decide +kernel
theorem raw19_pattern_checked_14 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs14=true := by decide +kernel
theorem raw19_pattern_checked_15 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs15=true := by decide +kernel
theorem raw19_pattern_checked_16 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs16=true := by decide +kernel
theorem raw19_pattern_checked_17 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs17=true := by decide +kernel
theorem raw19_pattern_checked_18 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs18=true := by decide +kernel
theorem raw19_pattern_checked_19 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs19=true := by decide +kernel
theorem raw19_pattern_checked_20 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment1
      raw19ChunkFace1 raw19PatternJobs20=true := by decide +kernel
theorem raw19_pattern_checked_21 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport3 raw19ChunkPlan3 raw19PatternAssignment2
      raw19ChunkFace2 raw19PatternJobs21=true := by decide +kernel
theorem raw19_pattern_checked_22 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs22=true := by decide +kernel
theorem raw19_pattern_checked_23 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs23=true := by decide +kernel
theorem raw19_pattern_checked_24 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs24=true := by decide +kernel
theorem raw19_pattern_checked_25 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs25=true := by decide +kernel
theorem raw19_pattern_checked_26 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs26=true := by decide +kernel
theorem raw19_pattern_checked_27 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs27=true := by decide +kernel
theorem raw19_pattern_checked_28 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs28=true := by decide +kernel
theorem raw19_pattern_checked_29 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs29=true := by decide +kernel
theorem raw19_pattern_checked_30 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs30=true := by decide +kernel
theorem raw19_pattern_checked_31 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs31=true := by decide +kernel
theorem raw19_pattern_checked_32 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs32=true := by decide +kernel
theorem raw19_pattern_checked_33 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs33=true := by decide +kernel
theorem raw19_pattern_checked_34 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs34=true := by decide +kernel
theorem raw19_pattern_checked_35 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs35=true := by decide +kernel
theorem raw19_pattern_checked_36 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs36=true := by decide +kernel
theorem raw19_pattern_checked_37 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs37=true := by decide +kernel
theorem raw19_pattern_checked_38 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs38=true := by decide +kernel
theorem raw19_pattern_checked_39 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs39=true := by decide +kernel
theorem raw19_pattern_checked_40 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs40=true := by decide +kernel
theorem raw19_pattern_checked_41 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs41=true := by decide +kernel
theorem raw19_pattern_checked_42 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs42=true := by decide +kernel
theorem raw19_pattern_checked_43 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs43=true := by decide +kernel
theorem raw19_pattern_checked_44 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3
      raw19ChunkFace3 raw19PatternJobs44=true := by decide +kernel
theorem raw19_pattern_checked_45 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment3397
      raw19ChunkFace1 raw19PatternJobs45=true := by decide +kernel
theorem raw19_pattern_checked_46 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment3397
      raw19ChunkFace1 raw19PatternJobs46=true := by decide +kernel
theorem raw19_pattern_checked_47 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment3397
      raw19ChunkFace1 raw19PatternJobs47=true := by decide +kernel
theorem raw19_pattern_checked_48 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment3397
      raw19ChunkFace1 raw19PatternJobs48=true := by decide +kernel
theorem raw19_pattern_checked_49 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment3397
      raw19ChunkFace1 raw19PatternJobs49=true := by decide +kernel
theorem raw19_pattern_checked_50 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment3397
      raw19ChunkFace1 raw19PatternJobs50=true := by decide +kernel
theorem raw19_pattern_checked_51 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment3397
      raw19ChunkFace1 raw19PatternJobs51=true := by decide +kernel
theorem raw19_pattern_checked_52 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment3397
      raw19ChunkFace1 raw19PatternJobs52=true := by decide +kernel
theorem raw19_pattern_checked_53 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment3397
      raw19ChunkFace1 raw19PatternJobs53=true := by decide +kernel
theorem raw19_pattern_checked_54 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment3397
      raw19ChunkFace1 raw19PatternJobs54=true := by decide +kernel
theorem raw19_pattern_checked_55 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment3397
      raw19ChunkFace1 raw19PatternJobs55=true := by decide +kernel
theorem raw19_pattern_checked_56 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment3397
      raw19ChunkFace1 raw19PatternJobs56=true := by decide +kernel
theorem raw19_pattern_checked_57 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19PatternAssignment3397
      raw19ChunkFace1 raw19PatternJobs57=true := by decide +kernel
theorem raw19_pattern_checked_58 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3399
      raw19ChunkFace3 raw19PatternJobs58=true := by decide +kernel
theorem raw19_pattern_checked_59 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3399
      raw19ChunkFace3 raw19PatternJobs59=true := by decide +kernel
theorem raw19_pattern_checked_60 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3399
      raw19ChunkFace3 raw19PatternJobs60=true := by decide +kernel
theorem raw19_pattern_checked_61 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3399
      raw19ChunkFace3 raw19PatternJobs61=true := by decide +kernel
theorem raw19_pattern_checked_62 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3399
      raw19ChunkFace3 raw19PatternJobs62=true := by decide +kernel
theorem raw19_pattern_checked_63 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3399
      raw19ChunkFace3 raw19PatternJobs63=true := by decide +kernel
theorem raw19_pattern_checked_64 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3399
      raw19ChunkFace3 raw19PatternJobs64=true := by decide +kernel
theorem raw19_pattern_checked_65 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3399
      raw19ChunkFace3 raw19PatternJobs65=true := by decide +kernel
theorem raw19_pattern_checked_66 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3399
      raw19ChunkFace3 raw19PatternJobs66=true := by decide +kernel
theorem raw19_pattern_checked_67 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3399
      raw19ChunkFace3 raw19PatternJobs67=true := by decide +kernel
theorem raw19_pattern_checked_68 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3399
      raw19ChunkFace3 raw19PatternJobs68=true := by decide +kernel
theorem raw19_pattern_checked_69 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3399
      raw19ChunkFace3 raw19PatternJobs69=true := by decide +kernel
theorem raw19_pattern_checked_70 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3399
      raw19ChunkFace3 raw19PatternJobs70=true := by decide +kernel
theorem raw19_pattern_checked_71 :
    checkPatternJobs raw19EdgeValues raw19ChunkTargets raw19PooledWords raw19ChunkPrune
      raw19ChunkSupport4 raw19ChunkPlan4 raw19PatternAssignment3399
      raw19ChunkFace3 raw19PatternJobs71=true := by decide +kernel
end FullTurnCertificate

namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw19_chunk_evidence_3399 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport3 raw19ChunkPlan3 raw19ChunkNode3399 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace3 raw19ChunkPlan4
    raw19ChunkNode3399 raw19_chunk_children_3399
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_58) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_59) (patternJobs_evidence raw19_pattern_checked_60))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_61) (patternJobs_evidence raw19_pattern_checked_62)) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_63) (patternJobs_evidence raw19_pattern_checked_64)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_65) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_66) (patternJobs_evidence raw19_pattern_checked_67))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_68) (patternJobs_evidence raw19_pattern_checked_69)) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_70) (patternJobs_evidence raw19_pattern_checked_71)))))
theorem raw19_chunk_evidence_3398 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode3398 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace2 raw19ChunkPlan3
    raw19ChunkNode3398 raw19_chunk_children_3398
  exact (refinementEvidence_singleton raw19_chunk_evidence_3399)
theorem raw19_chunk_evidence_3397 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport1 raw19ChunkPlan1 raw19ChunkNode3397 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace1 raw19ChunkPlan2
    raw19ChunkNode3397 raw19_chunk_children_3397
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3398) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_45) (patternJobs_evidence raw19_pattern_checked_46))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_47) (patternJobs_evidence raw19_pattern_checked_48)) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_49) (patternJobs_evidence raw19_pattern_checked_50)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_51) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_52) (patternJobs_evidence raw19_pattern_checked_53))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_54) (patternJobs_evidence raw19_pattern_checked_55)) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_56) (patternJobs_evidence raw19_pattern_checked_57)))))
theorem raw19_chunk_evidence_3 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport3 raw19ChunkPlan3 raw19ChunkNode3 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace3 raw19ChunkPlan4
    raw19ChunkNode3 raw19_chunk_children_3
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_22) (patternJobs_evidence raw19_pattern_checked_23)) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_24) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_25) (patternJobs_evidence raw19_pattern_checked_26)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_27) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_28) (patternJobs_evidence raw19_pattern_checked_29))) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_30) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_31) (patternJobs_evidence raw19_pattern_checked_32))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_33) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_34) (patternJobs_evidence raw19_pattern_checked_35))) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_36) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_37) (patternJobs_evidence raw19_pattern_checked_38)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_39) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_40) (patternJobs_evidence raw19_pattern_checked_41))) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_42) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_43) (patternJobs_evidence raw19_pattern_checked_44))))))
theorem raw19_chunk_evidence_2 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport2 raw19ChunkPlan2 raw19ChunkNode2 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace2 raw19ChunkPlan3
    raw19ChunkNode2 raw19_chunk_children_2
  exact (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3) (patternJobs_evidence raw19_pattern_checked_21))
theorem raw19_chunk_evidence_1 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport1 raw19ChunkPlan1 raw19ChunkNode1 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace1 raw19ChunkPlan2
    raw19ChunkNode1 raw19_chunk_children_1
  exact (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_2) (patternJobs_evidence raw19_pattern_checked_1)) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_2) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_3) (patternJobs_evidence raw19_pattern_checked_4)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_5) (patternJobs_evidence raw19_pattern_checked_6)) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_7) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_8) (patternJobs_evidence raw19_pattern_checked_9))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_10) (patternJobs_evidence raw19_pattern_checked_11)) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_12) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_13) (patternJobs_evidence raw19_pattern_checked_14)))) (refinementEvidence_append (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_15) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_16) (patternJobs_evidence raw19_pattern_checked_17))) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_18) (refinementEvidence_append (patternJobs_evidence raw19_pattern_checked_19) (patternJobs_evidence raw19_pattern_checked_20))))))
theorem raw19_chunk_evidence_0 :
    RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune
      raw19ChunkSupport0 raw19ChunkPlan0 raw19ChunkNode0 := by
  apply refinementEvidence_node _ _ _ _ raw19ChunkRefFace0 raw19ChunkPlan1
    raw19ChunkNode0 raw19_chunk_children_0
  exact (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3397) (patternJobs_evidence raw19_pattern_checked_0)))
theorem raw19_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch19.target.vertexCount rawPatch19.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw19ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert := raw19_chunk_evidence_0
  rw [←raw19_edge_values] at hcert
  exact rawPatch_transition_of_lengthEvidence avoid cover rawPatch19 rawPatch19_positive
    raw19FastNeighbors raw19FastOracle raw19CompactLengthOracle
    raw19_fast_neighbors_valid raw19_fast_oracle_valid raw19_compact_length_summary
    raw19ChunkTargets raw19ChunkSupport0 raw19ChunkPlan0 raw19ChunkNode0
    raw19_chunk_root_support raw19_chunk_root_eq raw19_chunk_plan_valid raw19_chunk_plan_faces hcert f

#print axioms raw19_chunked_transition
end FullTurnCertificate
