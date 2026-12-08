import RankInputs8
import PoolInputs8
import ParityCachedCore
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw8NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw8PooledIds : List ℕ := unpackIds 149 6 0x22c616dc28a5d8145b49186ad004224d092051ba8724a596871e6248230401089402481473a806c03c02802805c06001401402c03801801802c0e800c0100340340100516003013540b2f00f00f02702301901a00700700b00e00800800b03500300400e0250040145800c04d5032d00
theorem raw8_packed_checked :
    foldSetCompatible (cachedFoldLeaf raw8PooledWords raw8NextTargets rawPatch8.target.edges)
      (parityArcPrune (patchParityAnchor rawPatch8 rawPatch8_positive) raw8CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch8 rawPatch8_positive))
      (patchRootAssignment rawPatch8 rawPatch8_positive)
      (patchFaceFunctions rawPatch8 rawPatch8_positive) raw8PooledIds=some [] := by
  decide +kernel
theorem raw8_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch8.target.vertexCount rawPatch8.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw8NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch8 rawPatch8_positive
    raw8FastOracle raw8CompactLengthOracle
    raw8_fast_oracle_valid raw8_compact_length_summary
    raw8NextTargets raw8PooledWords raw8PooledIds raw8_pool_checked raw8_packed_checked f
#print axioms raw8_transition
end FullTurnCertificate
