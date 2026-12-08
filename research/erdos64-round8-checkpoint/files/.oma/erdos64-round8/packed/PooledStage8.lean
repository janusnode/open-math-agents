import PackedInputs8
import ScalarPooledCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw8NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw8PooledWords : List (List ℕ) := [[0x1fe23364d3175,0x1fe1c760c593369d39f2c997367d1a6a42,0x1fe1c760c593369d39f2d19f365c98e54b,0x1fe1c760c5933c5d39f2c997367d1a6a42,0x1fe1c760c5933c5d39f2d19f365c98e54b,0x1fe1c760c594389bb7f0c997367d1a6a42,0x1fe1c760c594389bb7f0d19f365c98e54b,0x1fe1c760c5943dbbb7f0c997367d1a6a42,0x1fe1c760c5943dbbb7f0d19f365c98e54b,0x1fe1c7610a0b970ddb3569d39e5c98e54b,0x1fe1c7610aa53a5477ee8916347912654b,0x1fe1c766d1ab66ee1cc185534e8cfcfa62,0xff3e269a90983164cf174e79b3e8,0x1fe1c7610aa69d19f7ee8916347912654b,0x1fe1c764cf174e79726395264478d16243,0x1fe1c766d1ab66ee1cc185529d2a3cfa62],[0x1fe1c768d5b3770e60c2a9a7467cdcb9f4,0x1fe1c760c593369d39f2e397367d1a6a42,0x1fe1c760c593369d39f2e39f365c98e54b,0x1fe1c760c5933c586d59b197367d1a6a42,0x1fe1c760c5933c586d59b19f365c98e54b,0x1fe1c760c5933c5d39f2e397367d1a6a42,0x1fe1c760c5933c5d39f2e39f365c98e54b,0x1fe1c760c594389bb7f0e397367d1a6a42,0x1fe1c760c594389bb7f0e39f365c98e54b,0x1fe1c760c5943dbbb7f0e397367d1a6a42,0x1fe1c760c5943dbbb7f0e39f365c98e54b,0x1fe1c7610aa53a5c37ee8916347912654b,0x1fe1d760c594389163479126563c997367d1a6a53a5479f468d5b3770e60c2,0xff3e263952d83164cf174e7cb2e4,0xff3e263c997373e8d19b262c25ca,0xff3e269a90983164cda74e79b3e8],[0xff3e269a90983164cf174e7cb3e8,0x1fe1c7610a0b970ddb3569d39f2912654b,0x1fe1c7610a0b971c37ee8916347912654b,0x1fe1c766d1ab66ee1cc185529d2e5cfa62,0x1fe1c768d5b3770e60c2a94e951a1cb9f4,0x1fe1c787122c68f224cac7932e6cfbf76d,0x1fe1c787122c68f224cac7932e6e1bf76d,0x1fe1c7993674fa1cb9f4c586d59b15eb55,0x1fe1d760c5933c586d59b15eb55993674fa146970dfbb6c38916347912654b,0x1fe1d760c594389163479126563c997367d1a6a53a5cb9f468d5b3770e60c2,0x1fe1d760c5943891634791cb9f4c4cda356cddc39830aa69d19f365c98e54b,0x1fe1d760c594389bb7e5cd9f9f468cf161b566c57ad5664d9d3e851a54ea42,0x1fe1d760c594389bb7f0b166d61c4cda356cddc39830aa69d19f365c98e54b,0x1fe1d760c594389bb7f0cd9f9f468cf161b566c57ad5664d9d3e851a54ea42,0x1fe1d760c594389bb7f0e3cb9f468cf161b566c57ad5664d9d3e851a54ea42,0x1fe1d760c594389bb7f0e3cb9f4c4cda356cddc39830aa69d19f365c98e54b],[0x1fe1d760c5943dbbb7e5cd9f9f468cf161b566c57ad5664d9d3e851a54ea42,0x1fe1d760c5943dbbb7f070ddb3568cf161b566c57ad5664d9d3e851a54ea42,0x1fe1d760c5943dbbb7f0b166d61c4cda356cddc39830aa69d19f365c98e54b,0x1fe1d760c5943dbbb7f0e3cb9f468cf161b566c57ad5664d9d3e851a54ea42,0x1fe1d760c5943dbbb7f0e3cb9f4c4cda356cddc39830aa69d19f365c98e54b,0x1fe1d7610aa53a54684f9d3663164cf174e7cb365dfbb6c38916347912654b,0xff3e263952d83164cda74e7cb2e4,0xff3e263c997973e8d19b262c25ca,0xff3e269a90983164cda74e7cb3e8,0xff3e269d19f973e8d19b262c2154,0x1fea35612e563c9977ee890d931612e563c997367d1a6a42]]
def raw8PooledIds : List ℕ := [0,52,50,0,21,19,0,3,0,22,20,0,4,0,37,0,14,0,4,0,29,0,32,0,3,0,53,0,11,0,8,0,8,0,12,0,14,0,11,0,12,0,7,0,7,0,26,0,25,0,35,0,39,0,15,0,15,0,47,44,0,21,19,0,3,0,22,20,0,4,0,13,0,13,0,4,0,29,0,32,0,3,0,58,0,11,0,6,0,6,0,12,0,14,0,11,0,12,0,5,0,5,0,24,0,23,0,10,0,10,0,15,0,27,0,42,51,17,1,18,2,16,9,2,54,56,1,16,48,8,8,31,9,38,31,7,7,26,25,41,36,28,40,46,17,1,18,2,13,9,2,55,57,1,16,43,6,6,30,9,45,30,5,5,24,23,10,10,28,27,33,49,34]
theorem raw8_packed_checked :
    foldEnumeration (pooledFoldLeaf raw8PooledWords raw8NextTargets rawPatch8.target.edges)
      (lengthDegreePrune raw8FastNeighbors raw8CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch8 rawPatch8_positive))
      (patchRootAssignment rawPatch8 rawPatch8_positive)
      (patchFaceFunctions rawPatch8 rawPatch8_positive) raw8PooledIds=some [] := by
  decide +kernel
theorem raw8_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch8.target.vertexCount rawPatch8.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw8NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_scalarPooled avoid cover rawPatch8 rawPatch8_positive
    raw8FastNeighbors raw8FastOracle raw8CompactLengthOracle
    raw8_fast_neighbors_valid raw8_fast_oracle_valid raw8_compact_length_summary
    raw8NextTargets raw8PooledWords raw8PooledIds raw8_packed_checked f
#print axioms raw8_transition
end FullTurnCertificate
