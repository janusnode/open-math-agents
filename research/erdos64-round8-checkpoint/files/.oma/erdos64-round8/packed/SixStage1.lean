import CompactInputs1
import PooledSixCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw1NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw1PooledWords : List (List ℕ) := [[0x3f34b00a770,0x3f3100839238a1aa94d24503ce34c,0x3f3100c41461c824a2ddbee8628e4,0x3f31028b75c6da6585d679f821baf,0x3f3100839238abaa94d24503ce34c,0x3f74300108310518720928b0010839238a1aa9a14,0x3f3100831051872092afbad3ce34c,0x3f3100831051abaa94d24503ce34c,0x3f3100c41461c824a2ddbeeb628e4,0x3f3100c41461c824abeeb608628e4,0x3f32000155679f8218a390308c34e3d04524d4a29aab18720928b,0x3f32000155679f8218a390308c34e3d04524d4a29aab65a6dc74b,0x3f32000155679f8218a390308c34e3d04524d4a29aabb2dbaf28b,0x3f32000155679f8218a390308c34e3d04524d4a29aabb2dbaf74b,0x3f3200839238a181f7965d865a6dc76fbadb2baa94d24503ce34c,0x3f5c100108310518720928b30d38f41149351559761969b71d79f8218a3929aabb2dbaf],[0x3f74304051349140f38d302040513a6aad9617595,0x3f74308100b28920718510308100b76fbad3ce34c]]
def raw1PooledIds : List ℕ := unpackIds 37 5 0x751864085e31952c882022042e0000002c42415a000000
theorem raw1_packed_checked :
    foldEnumeration (sixFoldLeaf raw1PooledWords raw1NextTargets rawPatch1.target.edges)
      (lengthDegreePrune raw1FastNeighbors raw1CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch1 rawPatch1_positive))
      (patchRootAssignment rawPatch1 rawPatch1_positive)
      (patchFaceFunctions rawPatch1 rawPatch1_positive) raw1PooledIds=some [] := by
  decide +kernel
theorem raw1_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch1.target.vertexCount rawPatch1.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw1NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_six avoid cover rawPatch1 rawPatch1_positive
    raw1FastNeighbors raw1FastOracle raw1CompactLengthOracle
    raw1_fast_neighbors_valid raw1_fast_oracle_valid raw1_compact_length_summary
    raw1NextTargets raw1PooledWords raw1PooledIds raw1_packed_checked f
#print axioms raw1_transition
end FullTurnCertificate
