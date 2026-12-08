import CompactInputs13
import PooledSixCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw13NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw13PooledWords : List (List ℕ) := [[0x3f31000108312fbad7e08628e428b,0x3f31000108312fbad8e28607de4d4,0x3f310001083c2fbad7e08628e428b,0x3f310001083c2fbad8e28607de4d4,0x3f31000108c369aab7e08628e428b,0x3f31000108c369aab8e28607de4d4,0x3f31000108ca29aab7e08628e428b,0x3f31000108ca29aab8e28607de4d4,0x3f31000b28920718512fba07de4d4,0xfd836428b00108312fba18a3,0x3f31000b2a48e2aa934e3d04524d4,0x3f3100831051872092a48e2aa9a0c,0x3f3200010831051876585d655a6dc7503ce34ca29aa08628e428b,0x3f31000108312fbadb208628e428b,0x3f31000108312fbadb228607de4d4,0x3f310001083c2fbadb208628e428b],[0x3f310001083c2fbadb228607de4d4,0x3f31000108c369aabb208628e428b,0x3f31000108c369aabb228607de4d4,0x3f31000108ca29aabb208628e428b,0x3f31000108ca29aabb228607de4d4,0x3f310083c2fba07de4d24503ce34c,0x3f3100c41461c824a9238a1b6ebf0,0x3f31030d38f41149379f821aeaa68,0x3f32000108c34e3d075c6da5565d8647185103c2fba28607de4d4,0x3f32000b2892076585d655a6dc7503ce34c08312fba28607de4d4,0xfd835e4d400108312fbad81f,0xfd835f821bafc030810144de,0xfd836428b00108312fbad8a3,0xfd836428b001083c2fba18a3,0x3f32000108312fbadb2baa9a0c34e3d075c6da5565d864720928b,0x3f320001083c2fbadb2baa9a0c34e3d075c6da5565d864720928b],[0x3f32000108c369aabb2dbafc031051876585d655a6dc7504524d4,0x3f32000b2892076585d655a6dc7503ce34c08312fbad8607de4d4,0x3f5c400108310518720928b30d38f41149351559761969b71d79f8218a3929aabb2dbaf,0xfd835e4d4001083c2fbad81f,0xfd835f82dbafc030810144de,0xfd83638adbafc0308100b2a4,0xfd836428b001083c2fbad8a3]]
def raw13PooledIds : List ℕ := unpackIds 92 6 0x45210425920914566101c68120a04e00d8935061895c82471cc30071a0482c138035e4521046d855b1456160a590328a0d008f81350619d5d57471cc5829a30cb2c34023df
theorem raw13_packed_checked :
    foldEnumeration (sixFoldLeaf raw13PooledWords raw13NextTargets rawPatch13.target.edges)
      (lengthDegreePrune raw13FastNeighbors raw13CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch13 rawPatch13_positive))
      (patchRootAssignment rawPatch13 rawPatch13_positive)
      (patchFaceFunctions rawPatch13 rawPatch13_positive) raw13PooledIds=some [] := by
  decide +kernel
theorem raw13_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch13.target.vertexCount rawPatch13.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw13NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_six avoid cover rawPatch13 rawPatch13_positive
    raw13FastNeighbors raw13FastOracle raw13CompactLengthOracle
    raw13_fast_neighbors_valid raw13_fast_oracle_valid raw13_compact_length_summary
    raw13NextTargets raw13PooledWords raw13PooledIds raw13_packed_checked f
#print axioms raw13_transition
end FullTurnCertificate
