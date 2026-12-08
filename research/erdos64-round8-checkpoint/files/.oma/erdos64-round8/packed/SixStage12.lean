import CompactInputs12
import PooledSixCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw12NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw12PooledWords : List (List ℕ) := [[0x3f31000108312baa96dc75e7e028b,0x3f31000108312baa97de75c6da4d4,0x3f310001083b2baa96dc75e7e028b,0x3f310001083b2baa97de75c6da4d4,0x3f31000108c3659a76dc75e7e028b,0x3f31000108c3659a77de75c6da4d4,0x3f31000108c9259a76dc75e7e028b,0x3f31000108c9259a77de75c6da4d4,0x3f31000b28920718512ba9c6da4d4,0xfd835a6dc76694d302040513,0x3f31000b2a07de9a534e3d04524d4,0x3f3100831051872092a07de9a590c,0x3f31000108312baa9a1c75e7e028b,0x3f31000108312baa9a1e75c6da4d4,0x3f310001083b2baa9a1c75e7e028b,0x3f310001083b2baa9a1e75c6da4d4],[0x3f31000108c3659a7a1c75e7e028b,0x3f31000108c3659a7a1e75c6da4d4,0x3f31000108c9259a7a1c75e7e028b,0x3f31000108c9259a7a1e75c6da4d4,0x3f310083b2ba9c6da4d24503ce34c,0x3f3100c41461c824a81f79da6aaec,0x3f31030d38f41149369b71d9e6964,0xfd835a6dc9e694d302040513,0xfd836028b00108312ba9d79f,0xfd836028b001083b2ba9d79f,0xfd83607de9e694d3020402ca,0x3f7430402ca81f7aaac40c20402ca2481d9617595,0x3f31000b28920718512baa94524d4,0x3f32000b2892076585d654108312ba9e75c9a590c34e3d04524d4,0x3f32000b2892076585d654108312baa975c9a590c34e3d04524d4,0x3f32000b2892076585d654108312baa9a279a590c34e3d04524d4],[0x3f32000b2892076585d6541083b2ba9e75c9a590c34e3d04524d4,0x3f32000b2892076585d6541083b2baa9a279a590c34e3d04524d4,0x3f32000b2a07deaabb031051876585d654108c3659a775c6da4d4,0xfd70800420c41461c824a2cc34e3d04524d45565d865a6dc75e7e09669e8a6aaec,0x3f5c300108310518720928b30d38f41149351559761969b71d79f8259a7a29aab,0xfd835a4d400108312baa971b,0xfd835a4d4001083b2baa971b,0xfd836028b00108312baa979f,0xfd836028b001083b2baa979f,0x3f74300108310518720928b001083b2baa94524d4,0x3f7450144da6dc9a534c0810144da6dc75e7e028b,0x3f7450c20402ca2481c61440c20402ca81f7aaaec]]
def raw12PooledIds : List ℕ := unpackIds 94 6 0x7104441176c868515ba802490482813403244931866162181c775e02794120b04d00c7e94111045e251a145ad508924328a0cf08e8d24c61995946471e0542a260cb2c33c23a1
theorem raw12_packed_checked :
    foldEnumeration (sixFoldLeaf raw12PooledWords raw12NextTargets rawPatch12.target.edges)
      (lengthDegreePrune raw12FastNeighbors raw12CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch12 rawPatch12_positive))
      (patchRootAssignment rawPatch12 rawPatch12_positive)
      (patchFaceFunctions rawPatch12 rawPatch12_positive) raw12PooledIds=some [] := by
  decide +kernel
theorem raw12_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch12.target.vertexCount rawPatch12.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw12NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_six avoid cover rawPatch12 rawPatch12_positive
    raw12FastNeighbors raw12FastOracle raw12CompactLengthOracle
    raw12_fast_neighbors_valid raw12_fast_oracle_valid raw12_compact_length_summary
    raw12NextTargets raw12PooledWords raw12PooledIds raw12_packed_checked f
#print axioms raw12_transition
end FullTurnCertificate
