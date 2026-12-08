import PackedInputs13
import ScalarPooledCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw13NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw13PooledWords : List (List ℕ) := [[0x1fe1c760c593369b35eaad5ec59b5860c2,0x1fe1c760c593369b35eab566c57ad5654b,0x1fe1c760c5933dbb35eaad5ec59b5860c2,0x1fe1c760c5933dbb35eab566c57ad5654b,0x1fe1c760c5943899b3e8ad5ec59b5860c2,0x1fe1c760c5943899b3e8b566c57ad5654b,0x1fe1c760c5943cb9b3e8ad5ec59b5860c2,0x1fe1c760c5943cb9b3e8b566c57ad5654b,0x1fe1c7610a0b970ddb3569b35d7ad5654b,0xff3e261830983164cda6cd762cda,0x1fe1c7610a0e1b5673e68916347912654b,0x1fe1c764cda356cddc398386d59cf9b2c3,0x1fe1d760c593368d5b37a13e74d9946953a91e345890f2e6cf5ec59b5860c2,0x1fe1c760c593369b35ead35ec59b5860c2,0x1fe1c760c593369b35ead366c57ad5654b,0x1fe1c760c5933dbb35ead35ec59b5860c2],[0x1fe1c760c5933dbb35ead366c57ad5654b,0x1fe1c760c5943899b3e8d35ec59b5860c2,0x1fe1c760c5943899b3e8d366c57ad5654b,0x1fe1c760c5943cb9b3e8d35ec59b5860c2,0x1fe1c760c5943cb9b3e8d366c57ad5654b,0x1fe1c764cf6ecd75eb5595264478d16243,0x1fe1c766d1ab66ee1cc1c36acd8d5af66d,0x1fe1c787122c68f224caab5abd8d19f365,0x1fe1d760c59438916347a94e951993674fa0ddb3568cf6ecd766c57ad5654b,0x1fe1d7610a0b970de84f9d36651a54ea478d1624364cda6cd766c57ad5654b,0xff3e255952d83164cda6cd7aabd6,0xff3e256af635ecdacd931612e555,0xff3e261830983164cda6cd7aacda,0xff3e261830983164cf6ecd762cda,0x1fe1d760c593369b35ead3a33e6cb0e2458d1ea53a54664d9d3e83770e60c2,0x1fe1d760c5933dbb35ead3a33e6cb0e2458d1ea53a54664d9d3e83770e60c2],[0x1fe1d760c5943899b3e8d3ab5ecdacda356cde84f9d36651a54ea47912654b,0x1fe1d7610a0b970de84f9d36651a54ea478d1624364cda6cd7aac57ad5654b,0x1fe73460c593368d5b3770e60c287122c68f224ca97326ce9f428d2a752ad6af62cdac39b3e8d3ab5ec,0xff3e255952d83164cf6ecd7aabd6,0xff3e256afab5ecdacd931612e555,0xff3e25ab3ab5ecdacd931610a0e1,0xff3e261830983164cf6ecd7aacda]]
def raw13PooledIds : List ℕ := [31,15,2,16,3,11,11,3,35,38,2,22,12,7,7,29,21,23,29,6,6,20,19,32,15,2,16,3,10,10,3,36,37,2,22,24,5,5,27,21,24,27,4,4,18,17,30,13,0,14,1,11,8,1,26,28,0,12,12,7,7,9,8,23,9,6,6,20,19,34,13,0,14,1,10,8,1,26,28,0,33,25,5,5,9,8,25,9,4,4,18,17]
theorem raw13_packed_checked :
    foldEnumeration (pooledFoldLeaf raw13PooledWords raw13NextTargets rawPatch13.target.edges)
      (lengthDegreePrune raw13FastNeighbors raw13CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch13 rawPatch13_positive))
      (patchRootAssignment rawPatch13 rawPatch13_positive)
      (patchFaceFunctions rawPatch13 rawPatch13_positive) raw13PooledIds=some [] := by
  decide +kernel
theorem raw13_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch13.target.vertexCount rawPatch13.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw13NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_scalarPooled avoid cover rawPatch13 rawPatch13_positive
    raw13FastNeighbors raw13FastOracle raw13CompactLengthOracle
    raw13_fast_neighbors_valid raw13_fast_oracle_valid raw13_compact_length_summary
    raw13NextTargets raw13PooledWords raw13PooledIds raw13_packed_checked f
#print axioms raw13_transition
end FullTurnCertificate
