import CompactInputs5
import PooledSixCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw5NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw5PooledWords : List (List ℕ) := [[0x3f3100831051872092a48e23ce34c,0x3f3200015565d864718510308c34e3d04524d475e7e08628e428b,0x3f3200015565d864718510308c34e3d04524d475e7e08628e494b,0x3f5c300108310518720928b30d38f41149351559761979f8218a3925,0xfd71000420c41461c824a2cc34e3d04524d45565d865e7e08628e4,0x3f74308100b28920718510308100b9648e23ce34c]]
def raw5PooledIds : List ℕ := unpackIds 6 3 0x435a
theorem raw5_packed_checked :
    foldEnumeration (sixFoldLeaf raw5PooledWords raw5NextTargets rawPatch5.target.edges)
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
  rawPatch_transition_of_six avoid cover rawPatch5 rawPatch5_positive
    raw5FastNeighbors raw5FastOracle raw5CompactLengthOracle
    raw5_fast_neighbors_valid raw5_fast_oracle_valid raw5_compact_length_summary
    raw5NextTargets raw5PooledWords raw5PooledIds raw5_packed_checked f
#print axioms raw5_transition
end FullTurnCertificate
