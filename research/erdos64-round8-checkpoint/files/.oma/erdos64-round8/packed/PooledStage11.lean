import PackedInputs11
import ScalarPooledCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw11NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw11PooledWords : List (List ℕ) := [[0x1fe1c760c593369a7467a54ea55ad5ec42,0x1fe1c760c593369a7467ad56a53a54654b,0x1fe1c760c5933d5a7467a54ea55ad5ec42,0x1fe1c760c5933d5a7467ad56a53a54654b,0x1fe1c760c5943898f265a54ea55ad5ec42,0x1fe1c760c5943898f265ad56a53a54654b,0x1fe1c760c5943c58f265a54ea55ad5ec42,0x1fe1c760c5943c58f265ad56a53a54654b,0x1fe1c7610a0b970ddb3569a7453a54654b,0x1fe1c766d1ab66ee1cc18562bd6aba34ea,0xff3e257b10983164cda69d152ad6,0x1fe1c7610ac57ad572638916347912654b,0x1fe1c764cf569d14e95195264478d16243,0x1fe1c768d5b3770e60c2b15eb55a99f469,0x1fe1c760c593369a7467cd4ea55ad5ec42,0x1fe1c760c593369a7467cd56a53a54654b],[0x1fe1c760c5933d5a7467cd4ea55ad5ec42,0x1fe1c760c5933d5a7467cd56a53a54654b,0x1fe1c760c5943898f265cd4ea55ad5ec42,0x1fe1c760c5943898f265cd56a53a54654b,0x1fe1c760c5943c58f265cd4ea55ad5ec42,0x1fe1c760c5943c58f265cd56a53a54654b,0x1fe1d760c664d9d3e83770e60c2b15eb55a99f469d4cd9438916347912654b,0xff3e251952d83164cda69d19e9d2,0xff3e252a753469d4cd931612e551,0xff3e257b10983164cda69d19ead6,0xff3e257b10983164cf569d152ad6,0x1fe1c7610a0b970ddb3569a7467912654b,0x1fe1c787122c68f224caa34a9d4ab931e2,0x1fe1c787122c68f224caa34a9d4cb931e2,0x1fe1d760c59438916347919f469d4cda356cddc39830ac57ad56a53a54654b,0x1fe1d760c5943898f265cd9f469d4cda356cddc39830ac57ad56a53a54654b],[0x1fe1d760c5943c58f265cd9f469d4cda356cddc39830ac57ad56a53a54654b,0x1fe1d760c664d9d3e83770e60c2b15eb55d1a5a33650e263c996a53a54654b,0x1fe1d7610a0b970de84f9d3663164cda69d156a53c98f1438916347912654b,0x1fe1d7610a0b970de84f9d3663164cda69d19f365c98f1438916347912654b,0xff398b062c99b46ad9bb873061438916347912654b993674fa146953a956b57b18f265cd9f469,0xff3e251952d83164cf569d19e9d2,0xff3e252a79f469d4cd931612e551,0xff3e256ab9f469d4cd931610ac57,0xff3e257b10983164cf569d19ead6,0x1fea3568cd931610a0b970ddb3568cd931610ac57ad57469]]
def raw11PooledIds : List ℕ := [32,16,2,17,3,28,12,3,38,39,2,22,9,7,7,24,12,9,24,6,6,21,20,31,16,2,17,3,11,11,3,37,40,2,22,9,5,5,26,12,9,26,4,4,19,18,30,35,14,0,15,1,13,8,1,23,25,0,13,34,7,7,10,8,29,10,6,6,21,20,36,14,0,15,1,11,8,1,23,25,0,13,41,5,5,10,8,33,10,4,4,19,18,27]
theorem raw11_packed_checked :
    foldEnumeration (pooledFoldLeaf raw11PooledWords raw11NextTargets rawPatch11.target.edges)
      (lengthDegreePrune raw11FastNeighbors raw11CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch11 rawPatch11_positive))
      (patchRootAssignment rawPatch11 rawPatch11_positive)
      (patchFaceFunctions rawPatch11 rawPatch11_positive) raw11PooledIds=some [] := by
  decide +kernel
theorem raw11_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch11.target.vertexCount rawPatch11.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw11NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_scalarPooled avoid cover rawPatch11 rawPatch11_positive
    raw11FastNeighbors raw11FastOracle raw11CompactLengthOracle
    raw11_fast_neighbors_valid raw11_fast_oracle_valid raw11_compact_length_summary
    raw11NextTargets raw11PooledWords raw11PooledIds raw11_packed_checked f
#print axioms raw11_transition
end FullTurnCertificate
