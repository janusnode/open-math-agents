import CompactInputs2
import PooledSixCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw2NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw2PooledWords : List (List ℕ) := [[0x3f34b00a771,0x3f3100831051872092b0be28e494c,0x3f31030d38f411493529aab8a3925,0x3f3100831051872092b0bee8e494c,0x3f3105565d865a6dc770be28607de,0x3f3100831051872092b0bee3ce34c,0x3f3100831051acaea4d24503ce34c,0x3f31030d38f411493529aabb23925,0x3f31030d38f411493aabb218a3925,0x3f3105565d865a6dc770bee8607de,0x3f32000108c9648e28607de5565d865a6dc74b2892071acaeaa54,0x3f32000108c9648e28607de5565d865a6dc74b2b0beeb6caea4d4,0x3f32000108c9648e28607de5565d865a6dc74b2b0beeb6caeaa54,0x3f32000155e7e08628e494c08310518720928b75c6da66caea4d4,0x3f32000155e7e08628e494c08310518720928b75c6da66caeaa54,0x3f32000155e7e08628e494c08310518720928b770bee3d04524d4],[0x3f32000155e7e08628e494c08310518720928b770beeb6caea4d4,0x3f32000155e7e08628e494c08310518720928b770beeb6caeaa54,0x3f32000155e7e08628eebf074b28920718510308c34e3d04524d4,0x3f7430402ca2481c61440c20402cac2fba181f795]]
def raw2PooledIds : List ℕ := unpackIds 37 5 0x6514211cd6108c4c781a824930000000388710a2000000
theorem raw2_packed_checked :
    foldEnumeration (sixFoldLeaf raw2PooledWords raw2NextTargets rawPatch2.target.edges)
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
  rawPatch_transition_of_six avoid cover rawPatch2 rawPatch2_positive
    raw2FastNeighbors raw2FastOracle raw2CompactLengthOracle
    raw2_fast_neighbors_valid raw2_fast_oracle_valid raw2_compact_length_summary
    raw2NextTargets raw2PooledWords raw2PooledIds raw2_packed_checked f
#print axioms raw2_transition
end FullTurnCertificate
