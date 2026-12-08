import CompactInputs11
import PooledSixCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw11NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw11PooledWords : List (List ℕ) := [[0x3f31000108312caea6dc75e7e084b,0x3f31000108312caea7de75c6da4d4,0x3f310001083b6caea6dc75e7e084b,0x3f310001083b6caea7de75c6da4d4,0x3f31000108c3669e86dc75e7e084b,0x3f31000108c3669e87de75c6da4d4,0x3f31000108c9669e86dc75e7e084b,0x3f31000108c9669e87de75c6da4d4,0x3f31000b28920718512cadc6da4d4,0x3f3100c41461c824a2e181f7abb2d,0xfd836084b00108312cadd79f,0x3f31000b8607de9e634e3d04524d4,0x3f310083b6cadc6da4d24503ce34c,0x3f31010518720928b8607de76aaec,0x3f31000108312caeaa5c75e7e084b,0x3f31000108312caeaa5e75c6da4d4],[0x3f310001083b6caeaa5c75e7e084b,0x3f310001083b6caeaa5e75c6da4d4,0x3f31000108c3669e8a5c75e7e084b,0x3f31000108c3669e8a5e75c6da4d4,0x3f31000108c9669e8a5c75e7e084b,0x3f31000108c9669e8a5e75c6da4d4,0x3f3200015565d864720928b8607de76aaecb4308c34e3d04524d4,0xfd835a4d400108312caea71b,0xfd835b71daecb430810144da,0xfd836084b00108312caea79f,0xfd836084b001083b6cadd79f,0x3f31000b28920718512caea4524d4,0x3f31030d38f41149369b71d7a79a5,0x3f31030d38f41149369b71da279a5,0x3f32000108c34e3d046aaecb4310518720928b8607de75c6da4d4,0x3f32000108c3669e8a6aaecb4310518720928b8607de75c6da4d4],[0x3f32000108c9669e8a6aaecb4310518720928b8607de75c6da4d4,0x3f3200015565d864720928b8607deaec10308c3669e875c6da4d4,0x3f32000b2892076585d654108312cade75c9e694c34e3d04524d4,0x3f32000b2892076585d654108312caeaa689e694c34e3d04524d4,0xfd70400420c41461c824a2cc34e3d04524d45565d865a6dc75e7e08669e8a6aaec,0xfd835a4d4001083b6caea71b,0xfd835b72aaecb430810144da,0xfd835f7aaaecb4308100b860,0xfd836084b001083b6caea79f,0x3f74510308100b28920718510308100b8607deaec]]
def raw11PooledIds : List ℕ := unpackIds 94 6 0x6d24c410a8482851693406570482c13c03a451518629d20a1c788d0195c120d04f00e8de49310468931a1452560a89432cb0d10907d454619824c6071c95829e60cc703442420
theorem raw11_packed_checked :
    foldEnumeration (sixFoldLeaf raw11PooledWords raw11NextTargets rawPatch11.target.edges)
      (lengthDegreePrune raw11FastNeighbors raw11CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch11 rawPatch11_positive))
      (patchRootAssignment rawPatch11 rawPatch11_positive)
      (patchFaceFunctions rawPatch11 rawPatch11_positive) raw11PooledIds=some [] := by
  decide +kernel
theorem raw11_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch11.target.vertexCount rawPatch11.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw11NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_six avoid cover rawPatch11 rawPatch11_positive
    raw11FastNeighbors raw11FastOracle raw11CompactLengthOracle
    raw11_fast_neighbors_valid raw11_fast_oracle_valid raw11_compact_length_summary
    raw11NextTargets raw11PooledWords raw11PooledIds raw11_packed_checked f
#print axioms raw11_transition
end FullTurnCertificate
