import PackedInputs1
import ScalarPooledCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw1NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw1PooledWords : List (List ℕ) := [[0x1fe2426106a6d,0x1fe1c764cf0dab3633e695264478d16243,0x1fe1c766d1ab66ee1cc1855366bb166d61,0x1fe1c7830aa53a54684f9d36ad6af635ec,0x1fe1c764cf0dab3a33e695264478d16243,0x1fea3360c593368d5b3770e60c260c5933c36acd8cf9b2cb,0x1fe1c764cda356cddc3983b35ea8d16243,0x1fe1c764cda356da33e695264478d16243,0x1fe1c766d1ab66ee1cc1855366bd566d61,0x1fe1c766d1ab66ee1cc1d9af557b166d61,0x1fe1d760c664dab5abd8b36b0b3650e2458d1e449952f2e6cfa1b3770e60c2,0x1fe1d760c664dab5abd8b36b0b3650e2458d1e449952f2e6cfa2851a54ea42,0x1fe1d760c664dab5abd8b36b0b3650e2458d1e449952f2e6cfa34ead7b20c2,0x1fe1d760c664dab5abd8b36b0b3650e2458d1e449952f2e6cfa34ead7b2a42,0x1fe1d764cf0dab362bd6ab3674fa146953a9b35ead3a33e695264478d16243,0x1fe73160c593368d5b3770e60c287122c68f224ca97326ce9f428d2a752ad6af62cdac39b3e8d3ab5ec],[0x1fea3362c25ca93223c68b121b262c25cacd9f4509f3a6cc,0x1fea3364c584282e5c376cd5a3364c5842a9b35ea8d16243]]
def raw1PooledIds : List ℕ := [0,0,0,0,0,13,5,8,2,2,11,0,0,0,0,0,14,1,1,4,2,16,0,17,12,9,5,3,3,15,1,1,4,3,6,10,7]
theorem raw1_packed_checked :
    foldEnumeration (pooledFoldLeaf raw1PooledWords raw1NextTargets rawPatch1.target.edges)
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
  rawPatch_transition_of_scalarPooled avoid cover rawPatch1 rawPatch1_positive
    raw1FastNeighbors raw1FastOracle raw1CompactLengthOracle
    raw1_fast_neighbors_valid raw1_fast_oracle_valid raw1_compact_length_summary
    raw1NextTargets raw1PooledWords raw1PooledIds raw1_packed_checked f
#print axioms raw1_transition
end FullTurnCertificate
