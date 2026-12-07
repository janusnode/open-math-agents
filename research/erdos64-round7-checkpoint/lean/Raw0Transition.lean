import Raw0FastChecked
import GenericHopOracleSound
namespace FullTurnCertificate
open SimpleGraph
theorem raw0_fast_oracle_valid :
    OracleValid (natEdgeGraph rawPatch0.target.vertexCount rawPatch0.target.edges)
      raw0FastOracle := by
  change OracleValid (natEdgeGraph 38 rawPatch0.target.edges)
    (hintOracle (hintedHopRows raw0HopRows))
  rw [raw0_edge_values]
  exact hintOracle_valid_of_adjacent_hops (hintedHopRows raw0HopRows)
    (natEdgeGraph 38 raw0EdgeValues) raw0_hop_rows_adjacent

theorem raw0_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch0.target.vertexCount rawPatch0.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw0NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transitionWith_of_checked avoid cover rawPatch0 rawPatch0_positive
    raw0FastNeighbors raw0FastOracle raw0_fast_neighbors_valid raw0_fast_oracle_valid
    raw0NextTargets raw0CertificateChars raw0_fast_checked f

#print axioms raw0_fast_oracle_valid
#print axioms raw0_transition
end FullTurnCertificate
