import CompactInputs3
import PooledSixCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw3NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw3PooledWords : List (List ℕ) := [[0x3f34b00a770,0x3f3100831051872092afba18a390c,0x3f3100831051872092afbad8a390c,0x3f31028b75c6da6585d679f82dbaf,0x3f31030d38f411493528a6a8628e4,0x3f3100831051872092afbad3ce34c,0x3f3100831051abaa94d24503ce34c,0x3f31030d38f411493528a6aae28e4,0x3f31030d38f411493a6aae08628e4,0x3f31059761969b71dbeeb628607de,0x3f3200015565d865a6dc74b28920718510308c9238a182baa9a14,0x3f32000155679f8218a390c08310518720928b75c6da66baa94d4,0x3f32000155679f8218a390c08310518720928b75c6da66baa9a14,0x3f32000155679f8218a390c08310518720928b76fbad3d04524d4,0x3f32000155679f8218a390c08310518720928b76fbadb2baa94d4,0x3f32000155679f8218a390c08310518720928b76fbadb2baa9a14],[0x3f32008310518720928b75c6da6585d679f821aa94d24503ce34c,0x3f32028b75c6da6585d679f8218a390c34e3d04524e9aabb2dbaf,0xfd70800420c41461c824a2cc34e3d04524d45565d865a6dc75e7e08628e4a29aabb2dbaf,0x3f74308100b28920718510308100b76fba18a390c,0x3f743081014a29aab1851030810144d24503ce34c]]
def raw3PooledIds : List ℕ := unpackIds 37 5 0x6a142110e2108872681689a60e0000003147211e000000
theorem raw3_packed_checked :
    foldEnumeration (sixFoldLeaf raw3PooledWords raw3NextTargets rawPatch3.target.edges)
      (lengthDegreePrune raw3FastNeighbors raw3CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch3 rawPatch3_positive))
      (patchRootAssignment rawPatch3 rawPatch3_positive)
      (patchFaceFunctions rawPatch3 rawPatch3_positive) raw3PooledIds=some [] := by
  decide +kernel
theorem raw3_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch3.target.vertexCount rawPatch3.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw3NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_six avoid cover rawPatch3 rawPatch3_positive
    raw3FastNeighbors raw3FastOracle raw3CompactLengthOracle
    raw3_fast_neighbors_valid raw3_fast_oracle_valid raw3_compact_length_summary
    raw3NextTargets raw3PooledWords raw3PooledIds raw3_packed_checked f
#print axioms raw3_transition
end FullTurnCertificate
