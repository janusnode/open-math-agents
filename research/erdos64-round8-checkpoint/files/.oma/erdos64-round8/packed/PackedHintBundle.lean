import PackedHintCore
namespace FullTurnCertificate
open SimpleGraph
structure HintBundle where
  hops : Array ℕ
  neighbors : ℕ
  ranks : Array ℕ
def HintBundleValid (n : ℕ) (edges : List (ℕ×ℕ)) (data : HintBundle) : Prop :=
  neighborHintsValid (natEdgeGraph n edges) (packedNeighbors data.neighbors) ∧
  (∀u v : Fin n, HopEntryAdjacent (natEdgeGraph n edges) (packedHop data.hops) u v) ∧
  HopRankValid (packedHop (n:=n) data.hops) (packedRanks data.ranks)
instance (n : ℕ) (edges : List (ℕ×ℕ)) (data : HintBundle) :
    Decidable (HintBundleValid n edges data) := by
  unfold HintBundleValid
  infer_instance
theorem bundle_oracle_valid {n : ℕ} {edges : List (ℕ×ℕ)} {data : HintBundle}
    (h : HintBundleValid n edges data) :
    OracleValid (natEdgeGraph n edges) (hintOracle (packedHop data.hops)) :=
  hintOracle_valid_of_adjacent_hops (packedHop data.hops) (natEdgeGraph n edges)
    (adjacent_hops_of_entries _ _ h.2.1)
theorem bundle_length_summary {n : ℕ} {edges : List (ℕ×ℕ)} {data : HintBundle}
    (h : HintBundleValid n edges data) :
    LengthSummaryValid (hintOracle (packedHop (n:=n) data.hops)) (packedRanks data.ranks) :=
  hintOracle_length_of_valid_rank _ _ h.2.2
end FullTurnCertificate
