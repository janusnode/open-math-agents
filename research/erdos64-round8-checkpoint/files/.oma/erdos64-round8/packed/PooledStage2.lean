import PackedInputs2
import ScalarPooledCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw2NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw2PooledWords : List (List ℕ) := [[0x1fe2426106a6e,0x1fe1c764cda356cddc3983b7659b587143,0x1fe1c787122c68f224ca979b3e8b36b0e2,0x1fe1c764cda356cddc3983b766bb587143,0x1fe1c7993674fa146953a9b7659b15eb55,0x1fe1c764cda356cddc3983b766b8d16243,0x1fe1c764cda356da746795264478d16243,0x1fe1c787122c68f224ca979b3e8d36b0e2,0x1fe1c787122c68f224cacfa34d8b36b0e2,0x1fe1c7993674fa146953a9b766bb15eb55,0x1fe1d760c5943c586d59b15eb55993674fa146953a90a0b970ddb69d19f34b,0x1fe1d760c5943c586d59b15eb55993674fa146953a90a0edd9af569d19e54b,0x1fe1d760c5943c586d59b15eb55993674fa146953a90a0edd9af569d19f34b,0x1fe1d760c6655ad5ec59b58714364cda356cddc39830aa53a546869d19e54b,0x1fe1d760c6655ad5ec59b58714364cda356cddc39830aa53a546869d19f34b,0x1fe1d760c6655ad5ec59b58714364cda356cddc39830aa6dd9ae347912654b],[0x1fe1d760c6655ad5ec59b58714364cda356cddc39830aa6dd9af569d19e54b,0x1fe1d760c6655ad5ec59b58714364cda356cddc39830aa6dd9af569d19f34b,0x1fe1d760c6655ad5ec59b5af66da90a0b970ddb3568cd9438916347912654b,0x1fea3362c214172e1bb66ad19b262c2141dbb35d8af5aacc]]
def raw2PooledIds : List ℕ := [0,0,0,0,0,17,2,2,7,4,14,0,0,0,0,0,16,9,18,4,8,13,0,15,12,2,3,1,1,11,19,3,1,1,5,10,6]
theorem raw2_packed_checked :
    foldEnumeration (pooledFoldLeaf raw2PooledWords raw2NextTargets rawPatch2.target.edges)
      (lengthDegreePrune raw2FastNeighbors raw2CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch2 rawPatch2_positive))
      (patchRootAssignment rawPatch2 rawPatch2_positive)
      (patchFaceFunctions rawPatch2 rawPatch2_positive) raw2PooledIds=some [] := by
  decide +kernel
theorem raw2_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch2.target.vertexCount rawPatch2.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw2NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_scalarPooled avoid cover rawPatch2 rawPatch2_positive
    raw2FastNeighbors raw2FastOracle raw2CompactLengthOracle
    raw2_fast_neighbors_valid raw2_fast_oracle_valid raw2_compact_length_summary
    raw2NextTargets raw2PooledWords raw2PooledIds raw2_packed_checked f
#print axioms raw2_transition
end FullTurnCertificate
