import PackedInputs5
import ScalarPooledCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw5NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw5PooledWords : List (List ℕ) := [[0x1fe1c764cda356cddc398386d598d16243,0x1fe1d760c664d9d3e8376cd5a33650e2458d1e449952ea55ad5ec59b5860c2,0x1fe1d760c664d9d3e8376cd5a33650e2458d1e449952ea55ad5ec59b587142,0x7f9ccd83164cda356cddc39830a1c48b1a3c8932a5cc9b3a7d0ab5abd8b36b0e2,0xff39a3062c99b46ad9bb873061438916347912654b993674fa156b57b166d61,0x1fea3364c584282e5c376cd5a3364c5842c586d598d16243]]
def raw5PooledIds : List ℕ := [2,3,5,1,4,0]
theorem raw5_packed_checked :
    foldEnumeration (pooledFoldLeaf raw5PooledWords raw5NextTargets rawPatch5.target.edges)
      (lengthDegreePrune raw5FastNeighbors raw5CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch5 rawPatch5_positive))
      (patchRootAssignment rawPatch5 rawPatch5_positive)
      (patchFaceFunctions rawPatch5 rawPatch5_positive) raw5PooledIds=some [] := by
  decide +kernel
theorem raw5_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch5.target.vertexCount rawPatch5.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw5NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_scalarPooled avoid cover rawPatch5 rawPatch5_positive
    raw5FastNeighbors raw5FastOracle raw5CompactLengthOracle
    raw5_fast_neighbors_valid raw5_fast_oracle_valid raw5_compact_length_summary
    raw5NextTargets raw5PooledWords raw5PooledIds raw5_packed_checked f
#print axioms raw5_transition
end FullTurnCertificate
