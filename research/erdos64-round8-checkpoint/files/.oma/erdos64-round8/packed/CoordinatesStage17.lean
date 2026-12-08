import RankInputs17
import PoolInputs17
import CoordinatesCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw17NextTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw17PooledIds : List ℕ := unpackIds 406 7 0x89123691225cb9746912879044887902735ebd468d4a9a6f56ad5a74fa15ebd79d3e851a324e408124f16745950d9b52a5cb9366e24402052cc00012e702040810305f8307468aa5404083060c1937469f1aaa1021e407902a550ab830610204082c58f2028b8aaa28b8c18e9d0b1664c19310fe84083060c1891da4d0c18091024409110e1b1622c5b7d6c53b04f9b673000000022448da70e19b3671a44a1e409b81e40995810274e2a569c064c991d3e85a346874fa124f093c040892659e56543870a959f3ce1c8b141024a9acd900000004b32e60c850a1428501022c5addfc608102ee58b47932e3c99705fc17ea14050a9937cf4ad5860c081050a5bafbeca14060c142939a69f1a7c6ab060c1c39e4079042a4ad5c2af7b1050a1c3d8f1629060d977070e3468f2028b8a2e2ab0a2fb750e1d4280d1a64c193064c5dc21c38e1c387247691db56a24409102440910df8366c346b7d2d93b54fbf8f2
theorem raw17_packed_checked :
    foldFastCoordinates (cachedFoldLeaf raw17PooledWords raw17NextTargets rawPatch17.target.edges)
      (literalArcPrune raw17CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch17 rawPatch17_positive))
      (patchRootAssignment rawPatch17 rawPatch17_positive)
      (patchFaceFunctions rawPatch17 rawPatch17_positive) raw17PooledIds=some [] := by
  decide +kernel
theorem raw17_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch17.target.vertexCount rawPatch17.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw17NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_coordsCached avoid cover rawPatch17 rawPatch17_positive
    raw17FastOracle raw17CompactLengthOracle
    raw17_fast_oracle_valid raw17_compact_length_summary
    raw17NextTargets raw17PooledWords raw17PooledIds raw17_pool_checked raw17_packed_checked f
#print axioms raw17_transition
end FullTurnCertificate
