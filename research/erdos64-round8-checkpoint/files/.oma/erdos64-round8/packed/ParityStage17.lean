import RankInputs17
import PoolInputs17
import ParityCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw17NextTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw17PooledIds : List ℕ := unpackIds 307 7 0x44891b48912e5cba348943c822443c8139a8d1a952b56ad3a7d0af5ebce9f428d1927204092786cda952e5c9b3712201029660000973810204081060e8d10204183060c9ba0810f203c801830810204162c7901831d3a162e1fd081060c183123b49a1830870d8b1162dbeb629d827cdb398000000112246d3870cd9b38d2250f204dc0f204cace9c54ab264c8e9f42d1a343a7d0927849e02044931c3854acf9e70e458a081254d66c80000002599730642850a14280815bbf8c102051e4cb8f265a850142a64c1830204142a850183050a4e6860c1c39e407905ec4142870e18365dc1c38d1a3c86dd438750a0346ddc21c38e1c387247691db56adf8366c346b7d2d93b54fbf8f2
theorem raw17_packed_checked :
    foldSetCompatible (cachedFoldLeaf raw17PooledWords raw17NextTargets rawPatch17.target.edges)
      (parityArcPrune (patchParityAnchor rawPatch17 rawPatch17_positive) raw17CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch17 rawPatch17_positive))
      (patchRootAssignment rawPatch17 rawPatch17_positive)
      (patchFaceFunctions rawPatch17 rawPatch17_positive) raw17PooledIds=some [] := by
  decide +kernel
theorem raw17_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch17.target.vertexCount rawPatch17.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw17NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch17 rawPatch17_positive
    raw17FastOracle raw17CompactLengthOracle
    raw17_fast_oracle_valid raw17_compact_length_summary
    raw17NextTargets raw17PooledWords raw17PooledIds raw17_pool_checked raw17_packed_checked f
#print axioms raw17_transition
end FullTurnCertificate
