import PackedInputs10
import ScalarPooledCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw10NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw10PooledWords : List (List ℕ) := [[0x1fe241730b4f5,0x1fe1c760c5943c36acd8af5b86fdd4ea42,0x1fe1c760c5943c36acd8af5b86fddb6a42,0x1fe1c760c5943c36acd8af5b973e8e60c2,0x1fe1c760c5943c36acd8af5b973e9a60c2,0x1fe1c760c664dab5abd8b36b86fdd4ea42,0x1fe1c760c664dab5abd8b36b86fddb6a42,0x1fe1c760c664dab5abd8b36b973e8e60c2,0x1fe1c760c664dab5abd8b36b973e9a60c2,0x1fe1c762c99b46ad9bb873d39d7ad566cc,0x1fe1c762ca1c48b1b7eea74a8d09f3a6cc,0x1fe1c764cda356cddc3983a7a73b36b0c3,0xff3e274730613062ca1e1b566c73,0xff3e274d30613062ca1e1b566c73,0x1fe1c762ca1e1b5677eea74a8d09f3a6cc,0x1fe1c764cda356cddc3983a7a738d16243],[0x1fe1c764cda356cddc39e9cf958b36b0c3,0x1fe1c7830aa53a54684f9d36ad6afcfa69,0x1fe1c760c5943c36acd8af97367d1a60c2,0x1fe1c760c5943c36acd8afc786fdd4ea42,0x1fe1c760c5943c36acd8afc786fddb6a42,0x1fe1c760c5943c36acd8afc7973e8e60c2,0x1fe1c760c5943c36acd8afc7973e9a60c2,0x1fe1c760c664dab5abd8b397367d1a60c2,0x1fe1c760c664dab5abd8b3c786fdd4ea42,0x1fe1c760c664dab5abd8b3c786fddb6a42,0x1fe1c760c664dab5abd8b3c7973e8e60c2,0x1fe1c760c664dab5abd8b3c7973e9a60c2,0x1fe1c762ca1c48bc37eea74a8d09f3a6cc,0x1fe1d760c593368d5b3770e7a738d16243c36acd8af5aacd9d3e851a54ea42,0xff3e26ea75213062ca1e1b566c6f,0xff3e26edb5213062ca1e1b566c6f],[0xff3e274730613062ca1e1b567973,0xff3e274d30613062ca1e1b567973,0x1fe1c762c99b46ad9bb873d39f29f3a6cc,0x1fe1c762c99b46bc37eea74a8d09f3a6cc,0x1fe1c764cda356cddc3983a7a73e516243,0x1fe1c764cda356cddc39e9cf9478d16243,0x1fe1c78f224ca978b1e4cb9b3e8d3d39f2,0x1fe1c79b3a7d0a34a9d4dbbb7d9b15eb55,0x1fe1c79b3a7d0a34a9d4dbbb7f0b15eb55,0x1fe1d760c593368d5b3770e60e9d19f365c98f14b95264478d1786fddb6a42,0x1fe1d760c593368d5b3770e7a73e516243c36acd8af5aacd9d3e851a54ea42,0x1fe1d760c59438916347912654bc58f265cd9f46982e5c376cd786fddb6a42,0x1fe1d760c59438916347912654bc58f265cd9f46982e7a73b362befdd4ea42,0x1fe1d760c59438916347912654bc58f265cd9f46982e7a73b362befddb6a42,0x1fe1d760c59438916347912654bc58f265cd9f46982e7a73b36386fdd4ea42,0x1fe1d760c59438916347912654bc58f265cd9f46982e7a73e5c786fdd4ea42],[0x1fe1d760c59438916347912654bc58f265cd9f46982e7a73e5c786fddb6a42,0x1fe1d760c664dab5abd8b36b0c364cda356cddc39830aa53ddbf865c98f14b,0x1fe1d760c664dab5abd8b36b0c364cda356cddc39830aa6dddbf865c98f14b,0x1fe1d760c664dab5abd8b36b0c364cda356cddc3983a7a73e53e851a54ea42,0x1fe1d760c664dab5abd8b36b0c364cda356cddc3983a7a73e5c786fdd4ea42,0x1fe1d760c664dab5abd8b36b0c364cda356cddc3983a7a73e5c786fddb6a42,0x1fe1d7610a0e9e9cf958afbf76da94e951a13e74d98c59438916347912654b,0x1fea3563326d5ad5f7eea75213063326d5ad5ec59b5861b2]]
def raw10PooledIds : List ℕ := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,53,22,4,27,8,39,17,8,31,33,4,54,11,6,6,13,17,11,13,2,2,25,20,50,18,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,52,22,4,27,8,14,14,8,30,33,4,55,11,5,5,13,17,11,13,1,1,24,19,49,18,23,0,51,0,38,0,10,0,36,0,10,0,15,0,28,0,15,0,15,48,21,3,26,7,16,9,7,31,32,3,16,45,6,6,12,9,40,12,2,2,25,20,47,21,3,26,7,14,9,7,30,32,3,16,44,5,5,12,9,46,12,1,1,24,19,34,37,10,42,10,41,28,29,29,43,35]
theorem raw10_packed_checked :
    foldEnumeration (pooledFoldLeaf raw10PooledWords raw10NextTargets rawPatch10.target.edges)
      (lengthDegreePrune raw10FastNeighbors raw10CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch10 rawPatch10_positive))
      (patchRootAssignment rawPatch10 rawPatch10_positive)
      (patchFaceFunctions rawPatch10 rawPatch10_positive) raw10PooledIds=some [] := by
  decide +kernel
theorem raw10_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch10.target.vertexCount rawPatch10.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw10NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_scalarPooled avoid cover rawPatch10 rawPatch10_positive
    raw10FastNeighbors raw10FastOracle raw10CompactLengthOracle
    raw10_fast_neighbors_valid raw10_fast_oracle_valid raw10_compact_length_summary
    raw10NextTargets raw10PooledWords raw10PooledIds raw10_packed_checked f
#print axioms raw10_transition
end FullTurnCertificate
