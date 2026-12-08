import PackedInputs3
import ScalarPooledCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw3NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw3PooledWords : List (List ℕ) := [[0x1fe2426106a6d,0x1fe1c764cda356cddc3983b35d8b36b0c3,0x1fe1c764cda356cddc3983b35eab36b0c3,0x1fe1c7830aa53a54684f9d36ad6afab5ec,0x1fe1c787122c68f224ca9797367b166d61,0x1fe1c764cda356cddc3983b35ea8d16243,0x1fe1c764cda356da33e695264478d16243,0x1fe1c787122c68f224ca9797367d166d61,0x1fe1c787122c68f224cacd9f457b166d61,0x1fe1c79b3a7d0a34a9d4d9af559b15eb55,0x1fe1d760c664d9d3e851a54ea4282e5c376cd5a33650f0dab362be8cf9b2cb,0x1fe1d760c664dab5abd8b36b0c364cda356cddc39830aa53a546868cf9a54b,0x1fe1d760c664dab5abd8b36b0c364cda356cddc39830aa53a546868cf9b2cb,0x1fe1d760c664dab5abd8b36b0c364cda356cddc39830aa6cd7aa347912654b,0x1fe1d760c664dab5abd8b36b0c364cda356cddc39830aa6cd7ab4e8cf9a54b,0x1fe1d760c664dab5abd8b36b0c364cda356cddc39830aa6cd7ab4e8cf9b2cb],[0x1fe1d764cda356cddc39830aa53a54684f9d36ad6af633e695264478d16243,0x1fe1d7830aa53a54684f9d36ad6af62cdac30e2458d1e449959b3e8d3ab5ec,0xff3993062c99b46ad9bb873061438916347912654b993674fa146953a956b57b166d61cb9b3e8d3ab5ec,0x1fea3364c584282e5c376cd5a3364c5842a9b35d8b36b0c3,0x1fea3364c584bcb9b3e86cd5a3364c584b95264478d16243]]
def raw3PooledIds : List ℕ := [0,0,0,0,0,15,4,4,7,10,12,0,0,0,0,0,14,16,9,19,8,11,0,13,18,3,2,1,1,17,3,2,1,1,5,20,6]
theorem raw3_packed_checked :
    foldEnumeration (pooledFoldLeaf raw3PooledWords raw3NextTargets rawPatch3.target.edges)
      (lengthDegreePrune raw3FastNeighbors raw3CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch3 rawPatch3_positive))
      (patchRootAssignment rawPatch3 rawPatch3_positive)
      (patchFaceFunctions rawPatch3 rawPatch3_positive) raw3PooledIds=some [] := by
  decide +kernel
theorem raw3_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch3.target.vertexCount rawPatch3.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw3NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_scalarPooled avoid cover rawPatch3 rawPatch3_positive
    raw3FastNeighbors raw3FastOracle raw3CompactLengthOracle
    raw3_fast_neighbors_valid raw3_fast_oracle_valid raw3_compact_length_summary
    raw3NextTargets raw3PooledWords raw3PooledIds raw3_packed_checked f
#print axioms raw3_transition
end FullTurnCertificate
