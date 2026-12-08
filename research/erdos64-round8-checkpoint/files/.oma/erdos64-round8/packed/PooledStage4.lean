import PackedInputs4
import ScalarPooledCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw4NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw4PooledWords : List (List ℕ) := [[0x1fe2426106a6a,0x1fe1c764cda356d9726395264478d16243,0x1fe1c78f224cac7932d09f3a6ccab5abd8,0x1fe1d760c59438916347b15eb55993674fa146953a90a0b970ddb65c98f14b,0x1fe1d760c59438916347b15eb55993674fa146953a90a0e9d19f365c98e54b,0x1fe1d760c59438916347b15eb55993674fa146953a90a0e9d19f365c98f14b,0x1fe1d760c6655ad5ec478d1624364cda356cddc39830aa53a546865c98f14b,0x1fe1d760c6655ad5ec478d1624364cda356cddc39830aa69d19f365c98e54b,0x1fe1d760c6655ad5ec478d1624364cda356cddc39830aa69d19f365c98f14b]]
def raw4PooledIds : List ℕ := [0,8,6,0,7,2,5,4,3,1]
theorem raw4_packed_checked :
    foldEnumeration (pooledFoldLeaf raw4PooledWords raw4NextTargets rawPatch4.target.edges)
      (lengthDegreePrune raw4FastNeighbors raw4CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch4 rawPatch4_positive))
      (patchRootAssignment rawPatch4 rawPatch4_positive)
      (patchFaceFunctions rawPatch4 rawPatch4_positive) raw4PooledIds=some [] := by
  decide +kernel
theorem raw4_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch4.target.vertexCount rawPatch4.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw4NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_scalarPooled avoid cover rawPatch4 rawPatch4_positive
    raw4FastNeighbors raw4FastOracle raw4CompactLengthOracle
    raw4_fast_neighbors_valid raw4_fast_oracle_valid raw4_compact_length_summary
    raw4NextTargets raw4PooledWords raw4PooledIds raw4_packed_checked f
#print axioms raw4_transition
end FullTurnCertificate
