import PackedInputs7
import ScalarPooledCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw7NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw7PooledWords : List (List ℕ) := [[0x1fe1d760c593368d5b37a13e74d9946953a91e449952ec59b587163c9960c2,0x1fe1d760c593368d5b37a13e74d9946953a91e449952ec59b587163c997342,0x1fe1d760c59438916347a94e951993674fa0ddc39830b365c98f161b56654b,0xff39ab062c99b46ad9bb873061438916347912654b993674fa146953a966d61c58f265]]
def raw7PooledIds : List ℕ := [1,2,0,3]
theorem raw7_packed_checked :
    foldEnumeration (pooledFoldLeaf raw7PooledWords raw7NextTargets rawPatch7.target.edges)
      (lengthDegreePrune raw7FastNeighbors raw7CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch7 rawPatch7_positive))
      (patchRootAssignment rawPatch7 rawPatch7_positive)
      (patchFaceFunctions rawPatch7 rawPatch7_positive) raw7PooledIds=some [] := by
  decide +kernel
theorem raw7_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch7.target.vertexCount rawPatch7.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw7NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_scalarPooled avoid cover rawPatch7 rawPatch7_positive
    raw7FastNeighbors raw7FastOracle raw7CompactLengthOracle
    raw7_fast_neighbors_valid raw7_fast_oracle_valid raw7_compact_length_summary
    raw7NextTargets raw7PooledWords raw7PooledIds raw7_packed_checked f
#print axioms raw7_transition
end FullTurnCertificate
