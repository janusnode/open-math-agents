import PackedInputs6
import ScalarPooledCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw6NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw6PooledWords : List (List ℕ) := [[0x1fe2436512c62,0x1fe1c7610a0b970ddb3569a7467912654b,0x1fe1c768d5b37a13e74d9946953a99f469,0x1fe1d760c593369a7467cd97263890ec57ad56a53a54664d9d3e83770e60c2,0x1fe1d760c5933d5a7467911e345890ec57ad56a53a54664d9d3e83770e60c2,0x1fe1d760c5933d5a7467cd97263890ec57ad56a53a54664d9d3e83770e60c2,0x1fe1d7610a0b970de84f9d3663164cda69d19f365c98ec438916347912654b,0x1fe1d7610a0b970de84f9d3663164cf569d19ea55ad5ec438916347912654b,0x1fe1d7610a0b970de84f9d3663164cf569d19f365c98ec438916347912654b]]
def raw6PooledIds : List ℕ := [0,8,7,5,4,0,6,2,3,1]
theorem raw6_packed_checked :
    foldEnumeration (pooledFoldLeaf raw6PooledWords raw6NextTargets rawPatch6.target.edges)
      (lengthDegreePrune raw6FastNeighbors raw6CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch6 rawPatch6_positive))
      (patchRootAssignment rawPatch6 rawPatch6_positive)
      (patchFaceFunctions rawPatch6 rawPatch6_positive) raw6PooledIds=some [] := by
  decide +kernel
theorem raw6_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch6.target.vertexCount rawPatch6.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw6NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_scalarPooled avoid cover rawPatch6 rawPatch6_positive
    raw6FastNeighbors raw6FastOracle raw6CompactLengthOracle
    raw6_fast_neighbors_valid raw6_fast_oracle_valid raw6_compact_length_summary
    raw6NextTargets raw6PooledWords raw6PooledIds raw6_packed_checked f
#print axioms raw6_transition
end FullTurnCertificate
