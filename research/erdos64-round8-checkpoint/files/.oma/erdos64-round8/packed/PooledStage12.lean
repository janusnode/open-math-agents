import PackedInputs12
import ScalarPooledCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw12NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw12PooledWords : List (List ℕ) := [[0x1fe1c760c593369a33e6a54ea55ad5e0c2,0x1fe1c760c593369a33e6ad56a53a54654b,0x1fe1c760c5933d3a33e6a54ea55ad5e0c2,0x1fe1c760c5933d3a33e6ad56a53a54654b,0x1fe1c760c5943898b1e4a54ea55ad5e0c2,0x1fe1c760c5943898b1e4ad56a53a54654b,0x1fe1c760c5943c38b1e4a54ea55ad5e0c2,0x1fe1c760c5943c38b1e4ad56a53a54654b,0x1fe1c7610a0b970ddb3569a33d3a54654b,0xff3e251a54ea63c5121b262c25ca,0x1fe1c7610a0d7ad571e28916347912654b,0x1fe1c764cda356cddc39835eb55c78b0c3,0x1fe1c760c593369a33e6cb4ea55ad5e0c2,0x1fe1c760c593369a33e6cb56a53a54654b,0x1fe1c760c5933d3a33e6cb4ea55ad5e0c2,0x1fe1c760c5933d3a33e6cb56a53a54654b],[0x1fe1c760c5943898b1e4cb4ea55ad5e0c2,0x1fe1c760c5943898b1e4cb56a53a54654b,0x1fe1c760c5943c38b1e4cb4ea55ad5e0c2,0x1fe1c760c5943c38b1e4cb56a53a54654b,0x1fe1c764cf4e8cf4e95195264478d16243,0x1fe1c766d1ab66ee1cc1af5aad4cd9f469,0x1fe1c787122c68f224caa34a9d4c98f161,0xff3e251a54f263c5121b262c25ca,0xff3e257830983164cda68cf52ad6,0xff3e257830983164cf4e8cf52ad6,0xff3e257ad57263c5121b262c2141,0x1fea3362c2141af5aae7d0d19b262c214172e1bd09f3a6cc,0x1fe1c7610a0b970ddb3569a33e6912654b,0x1fe1d7610a0b970de84f9d3663164cda68cf56a53c78b0c38916347912654b,0x1fe1d7610a0b970de84f9d3663164cda68cf9aa53c78b0c38916347912654b,0x1fe1d7610a0b970de84f9d3663164cda68cf9b2e4c78b0c38916347912654b],[0x1fe1d7610a0b970de84f9d3663164cf4e8cf56a53c78b0c38916347912654b,0x1fe1d7610a0b970de84f9d3663164cf4e8cf9b2e4c78b0c38916347912654b,0x1fe1d7610a0d7ad573e8d2cda356cde84f9d36631650e262c792a53a54654b,0xff3993062c99b46ad9bb873061438916347912654b993674fa146953a956b57c58f265cd9f469,0x1fe73360c593368d5b3770e60c287122c68f224ca97326ce9f428d2a752ad6af8b1e4cb9b3e8,0xff3e251952d83164cda68cf9a9d2,0xff3e251952d83164cf4e8cf9a9d2,0xff3e257830983164cda68cf9aad6,0xff3e257830983164cf4e8cf9aad6,0x1fea3360c593368d5b3770e60c260c5933d3a33e6912654b,0x1fea35612e551a54f1e2890d931612e551a54ea55ad5e0c2,0x1fea3566c98b08505cb86ed9ab466c98b08506bd6ab9f469]]
def raw12PooledIds : List ℕ := [33,14,2,15,3,11,11,3,38,40,2,21,32,7,7,25,20,22,25,6,6,19,18,35,14,2,15,3,10,10,3,9,9,2,21,43,5,5,26,20,34,23,4,4,17,16,41,31,12,0,13,1,11,8,1,37,39,0,30,29,7,7,24,8,22,24,6,6,19,18,36,12,0,13,1,10,8,1,9,9,0,42,27,5,5,26,8,27,23,4,4,17,16,28]
theorem raw12_packed_checked :
    foldEnumeration (pooledFoldLeaf raw12PooledWords raw12NextTargets rawPatch12.target.edges)
      (lengthDegreePrune raw12FastNeighbors raw12CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch12 rawPatch12_positive))
      (patchRootAssignment rawPatch12 rawPatch12_positive)
      (patchFaceFunctions rawPatch12 rawPatch12_positive) raw12PooledIds=some [] := by
  decide +kernel
theorem raw12_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch12.target.vertexCount rawPatch12.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw12NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_scalarPooled avoid cover rawPatch12 rawPatch12_positive
    raw12FastNeighbors raw12FastOracle raw12CompactLengthOracle
    raw12_fast_neighbors_valid raw12_fast_oracle_valid raw12_compact_length_summary
    raw12NextTargets raw12PooledWords raw12PooledIds raw12_packed_checked f
#print axioms raw12_transition
end FullTurnCertificate
