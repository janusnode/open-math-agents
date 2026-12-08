import PackedInputs9
import ScalarPooledCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw9NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw9PooledWords : List (List ℕ) := [[0x1fe23364d30f4,0x1fe1c760c593369cf971c7932e6cfa20c2,0x1fe1c760c593369cf971cf9b2e4c78a54b,0x1fe1c760c5933c3cf971c7932e6cfa20c2,0x1fe1c760c5933c3cf971cf9b2e4c78a54b,0x1fe1c760c594389b776fc7932e6cfa20c2,0x1fe1c760c594389b776fcf9b2e4c78a54b,0x1fe1c760c5943d9b776fc7932e6cfa20c2,0x1fe1c760c5943d9b776fcf9b2e4c78a54b,0x1fe1c7610a0b970ddb3569cf964c78a54b,0x1fe1c7610aa53a54776d8916347912654b,0xff3e268830983164cf0f3e597367,0x1fe1c7610a0e8cf9b76d8916347912654b,0x1fe1c764cda356cddc3983a33e6ddb7643,0x1fe1c766d1ab66ee1cc185529d2a3cb9e1,0x1fe1c766d39f2a3427ce9b56b57b166d61],[0x1fe1d760c593368d5b3770e60e8cf9b973c36acd8af5aacd9d3e851a54ea42,0x1fe1c760c593369cf951a1932e6cfa20c2,0x1fe1c760c593369cf971e1932e6cfa20c2,0x1fe1c760c593369cf971e19b2e4c78a54b,0x1fe1c760c5933c36acd8af932e6cfa20c2,0x1fe1c760c5933c36acd8af9b2e4c78a54b,0x1fe1c760c5933c3cf951a1932e6cfa20c2,0x1fe1c760c5933c3cf971e1932e6cfa20c2,0x1fe1c760c5933c3cf971e19b2e4c78a54b,0x1fe1c760c594389b7751a1932e6cfa20c2,0x1fe1c760c594389b776fe1932e6cfa20c2,0x1fe1c760c594389b776fe19b2e4c78a54b,0x1fe1c760c5943d9b7751a1932e6cfa20c2,0x1fe1c760c5943d9b776fe1932e6cfa20c2,0x1fe1c760c5943d9b776fe19b2e4c78a54b,0x1fe1c7610aa53a5bf76d8916347912654b],[0x1fe1c764cf0f3e5931e295264478d16243,0x1fe1c766d1ab66ee1cc1d19f365e3cb9e1,0x1fe1c787122c68f224cac58f265dfbb6ec,0x1fe1d760c664d9d3e851a54ea4283a33e6cbc797368cd9438916347912654b,0xff3e262952d83164cf0f3e5c7263,0xff3e268830983164cda73e597367,0xff3e268830983164cf0f3e5c7367,0xff3e268cf9b2f2e6d19b262c2141,0x1fe1c7610a0b970ddb3569cf971912654b,0x1fe1c7610a0b971bf76d8916347912654b,0x1fe1c766d1ab66ee1cc185529d2e3cb9e1,0x1fe1c766d39f2e3427ce9b56b57b166d61,0x1fe1d760c594389163479126562c7932e6cfa20b970ddb3569cf971a54ea42,0x1fe1d760c664d9d3e851a54ea4282e5c376cd5a33650e26dddbf2e4c78a54b,0x1fe1d760c664d9d3e871e5cf0b3650f66ddd46953a90a0e8cf9b2e4c78a54b,0x1fe1d7610aa53a54684f9d3663164cda356cddc6fddb76438916347912654b],[0x1fe1d7610aa53a54684f9d3663164cda73e59b2e4ddb76438916347912654b,0x1fe1d7610aa53a54684f9d3663164cda73e5c786fddb76438916347912654b,0x1fe1d7610aa53a54684f9d3663164cf0dab362befddb76438916347912654b,0x1fe1d7610aa53a54684f9d3663164cf0f3e5c786fddb76438916347912654b,0x1fe1d7610aa53a54684f9d36ad6af62cdac3cf971e1bf76d8916347912654b,0x1fe1d762c99b46ad9bb87307467cd97263c52a4c88f1a2c4dbbb7d7ad566cc,0x1fe1d762c99b46ad9bb87307467cd97263c52a4c8e3cb9e1b566c57ad566cc,0x3fce60c18b266d1ab66ee1cc1850e2458d1e449952e64d9d3e851a54ea55ad5ec59b587163c997367d1b776fe1c7973,0xff3e262952d83164cda73e5c7263,0xff3e262c7938f2e6d19b262c25ca,0xff3e268830983164cda73e5c7367,0xff3e268cf9b8f2e6d19b262c2141,0x1fea35610a0e8cf9b97368cd931610a0e8cf9b2e4c78a54b]]
def raw9PooledIds : List ℕ := [0,51,50,0,23,20,0,3,0,24,21,0,4,0,13,0,13,0,4,0,36,0,38,0,3,0,33,0,16,0,8,0,8,0,11,0,32,0,34,0,11,0,7,0,7,0,30,0,29,0,42,0,46,0,28,0,14,0,22,0,14,0,52,53,0,23,20,0,3,0,24,21,0,4,0,12,0,12,0,4,0,36,0,38,0,3,0,33,0,16,0,6,0,6,0,11,0,32,0,16,0,11,0,5,0,5,0,27,0,26,0,10,0,10,0,25,0,14,0,22,0,31,0,54,49,18,1,19,2,13,9,2,57,59,1,35,48,8,8,39,9,34,39,7,7,30,29,44,43,28,15,17,15,55,18,1,19,2,12,9,2,56,58,1,35,60,6,6,37,9,45,37,5,5,27,26,10,10,25,15,17,31,40,47,41]
theorem raw9_packed_checked :
    foldEnumeration (pooledFoldLeaf raw9PooledWords raw9NextTargets rawPatch9.target.edges)
      (lengthDegreePrune raw9FastNeighbors raw9CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch9 rawPatch9_positive))
      (patchRootAssignment rawPatch9 rawPatch9_positive)
      (patchFaceFunctions rawPatch9 rawPatch9_positive) raw9PooledIds=some [] := by
  decide +kernel
theorem raw9_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch9.target.vertexCount rawPatch9.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw9NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_scalarPooled avoid cover rawPatch9 rawPatch9_positive
    raw9FastNeighbors raw9FastOracle raw9CompactLengthOracle
    raw9_fast_neighbors_valid raw9_fast_oracle_valid raw9_compact_length_summary
    raw9NextTargets raw9PooledWords raw9PooledIds raw9_packed_checked f
#print axioms raw9_transition
end FullTurnCertificate
