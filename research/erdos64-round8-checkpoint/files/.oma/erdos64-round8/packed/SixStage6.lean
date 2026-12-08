import CompactInputs6
import PooledSixCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw6NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw6PooledWords : List (List ℕ) := [[0x3f34c08d865,0x3f31000b28920718512caea4524d4,0x3f3101051876585d655a6dc76aaec,0x3f32000108312caeaa689e634c8607de75c6da5565d864720928b,0x3f320001083b6caea4503ce34c8607de75c6da5565d864720928b,0x3f320001083b6caeaa689e634c8607de75c6da5565d864720928b,0x3f32000b2892076585d654108312caeaa689e684c34e3d04524d4,0x3f32000b2892076585d6541083b6caea75e7e084c34e3d04524d4,0x3f32000b2892076585d6541083b6caeaa689e684c34e3d04524d4]]
def raw6PooledIds : List ℕ := unpackIds 10 4 0x1326045780
theorem raw6_packed_checked :
    foldEnumeration (sixFoldLeaf raw6PooledWords raw6NextTargets rawPatch6.target.edges)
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
  rawPatch_transition_of_six avoid cover rawPatch6 rawPatch6_positive
    raw6FastNeighbors raw6FastOracle raw6CompactLengthOracle
    raw6_fast_neighbors_valid raw6_fast_oracle_valid raw6_compact_length_summary
    raw6NextTargets raw6PooledWords raw6PooledIds raw6_packed_checked f
#print axioms raw6_transition
end FullTurnCertificate
