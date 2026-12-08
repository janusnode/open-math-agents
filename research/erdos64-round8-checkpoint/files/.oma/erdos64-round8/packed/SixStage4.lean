import CompactInputs4
import PooledSixCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw4NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw4PooledWords : List (List ℕ) := [[0x3f34b00a76d,0x3f3100831051a89e64d24503ce34c,0x3f3104114939a7a1961759579f821,0x3f32000108c34e3d08607de5565d865a6dc74b2892071a89e6954,0x3f32000108c34e3d08607de5565d865a6dc74b2acaeaa689e64d4,0x3f32000108c34e3d08607de5565d865a6dc74b2acaeaa689e6954,0x3f32000155e7e08503ce34c08310518720928b75c6da6689e6954,0x3f32000155e7e08503ce34c08310518720928b76caeaa689e64d4,0x3f32000155e7e08503ce34c08310518720928b76caeaa689e6954]]
def raw4PooledIds : List ℕ := unpackIds 10 4 0x1345270680
theorem raw4_packed_checked :
    foldEnumeration (sixFoldLeaf raw4PooledWords raw4NextTargets rawPatch4.target.edges)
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
  rawPatch_transition_of_six avoid cover rawPatch4 rawPatch4_positive
    raw4FastNeighbors raw4FastOracle raw4CompactLengthOracle
    raw4_fast_neighbors_valid raw4_fast_oracle_valid raw4_compact_length_summary
    raw4NextTargets raw4PooledWords raw4PooledIds raw4_packed_checked f
#print axioms raw4_transition
end FullTurnCertificate
