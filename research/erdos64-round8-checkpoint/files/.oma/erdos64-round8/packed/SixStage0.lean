import CompactInputs0
import PooledSixCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw0NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw0PooledWords : List (List ℕ) := [[0x3f34b00a771,0x3f3100839648e2aea4d24503ce34c,0x3f3100c41461c824a2ddc2f8a3925,0x3f3100839648ecaea4d24503ce34c,0x3f7450c20402ca2481c61440c20402cac2f8a3925,0x3f3100831051872092b0bee3ce34c,0x3f3100831051acaea4d24503ce34c,0x3f3100c41461c824a2ddc2fba3925,0x3f3100c41461c824ac2fba18a3925,0x3f3105565d865a6dc770bee8607de,0x3f32000108310518720928b75c6da6585d655e7e08628ecaeaa54,0x3f3200010839648e28607de5565d865a6dc74b2892071acaeaa54,0x3f3200010839648e28607de5565d865a6dc74b2b0beeb6caea4d4,0x3f3200010839648e28607de5565d865a6dc74b2b0beeb6caeaa54,0x3f32000155e7e08628e494308c34e3d04524d4a6aaec65a6dc74b,0x3f32000155e7e08628e494308c34e3d04524d4a6aaecb6ebf074b],[0xfd70000420c41461c824a2cc34e3d04524d45565d865a6dc75e7e08628e496aaecb6ebf0,0x3f74300108310518720928b0010839648e2aeaa54,0x3f74304051349140f38d302040513aabb19617595,0x3f74308100b28920718510308100b770bee3ce34c]]
def raw0PooledIds : List ℕ := unpackIds 37 5 0x659483085845450d982421843000000038423a5e000000
theorem raw0_packed_checked :
    foldEnumeration (sixFoldLeaf raw0PooledWords raw0NextTargets rawPatch0.target.edges)
      (lengthDegreePrune raw0FastNeighbors raw0CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch0 rawPatch0_positive))
      (patchRootAssignment rawPatch0 rawPatch0_positive)
      (patchFaceFunctions rawPatch0 rawPatch0_positive) raw0PooledIds=some [] := by
  decide +kernel
theorem raw0_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch0.target.vertexCount rawPatch0.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw0NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_six avoid cover rawPatch0 rawPatch0_positive
    raw0FastNeighbors raw0FastOracle raw0CompactLengthOracle
    raw0_fast_neighbors_valid raw0_fast_oracle_valid raw0_compact_length_summary
    raw0NextTargets raw0PooledWords raw0PooledIds raw0_packed_checked f
#print axioms raw0_transition
end FullTurnCertificate
