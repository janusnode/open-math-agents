import PackedHintCore
namespace FullTurnCertificate
open SimpleGraph
def rankHintHop {U : Type*} [DecidableEq U] (neighbors : U → List U)
    (ranks : U → U → Option ℕ) (u v : U) : Option U :=
  match ranks u v with
  | none => none
  | some 0 => none
  | some (d+1) => (neighbors u).find? (fun w => decide (ranks w v=some d))
theorem rankHintHop_adjacent {U : Type*} [DecidableEq U]
    (H : SimpleGraph U) (neighbors : U → List U)
    (hn : ∀u w,w∈neighbors u → H.Adj u w) (ranks : U → U → Option ℕ) :
    ∀u v w,u≠v → rankHintHop neighbors ranks u v=some w → H.Adj u w := by
  intro u v w _ hw
  unfold rankHintHop at hw
  cases hr : ranks u v with
  | none => simp only [hr] at hw; cases hw
  | some d =>
    cases d with
    | zero => simp only [hr] at hw; cases hw
    | succ d =>
      simp only [hr] at hw
      exact hn u w (List.mem_of_find?_eq_some hw)
def packedNeighborList {n : ℕ} (word : ℕ) (u : Fin n) : List (Fin n) :=
  (List.finRange 3).filterMap (fun j =>
    let v := word.shiftRight (6*(3*u.val+j.val)) % 64
    if h : v<n then some ⟨v,h⟩ else none)
structure RankBundle where
  neighbors : ℕ
  ranks : Array ℕ
def RankBundleValid (n : ℕ) (edges : List (ℕ×ℕ)) (data : RankBundle) : Prop :=
  (∀u w : Fin n,w∈packedNeighborList data.neighbors u → (natEdgeGraph n edges).Adj u w) ∧
  HopRankValid (rankHintHop (packedNeighborList data.neighbors) (packedRanks data.ranks))
    (packedRanks (n:=n) data.ranks)
instance (n : ℕ) (edges : List (ℕ×ℕ)) (data : RankBundle) :
    Decidable (RankBundleValid n edges data) := by
  unfold RankBundleValid
  infer_instance
def rankBundleOracle {n : ℕ} (data : RankBundle) : Fin n → Fin n → Option (List (Fin n)) :=
  hintOracle (rankHintHop (packedNeighborList data.neighbors) (packedRanks data.ranks))
theorem rankBundle_oracle_valid {n : ℕ} {edges : List (ℕ×ℕ)} {data : RankBundle}
    (h : RankBundleValid n edges data) : OracleValid (natEdgeGraph n edges) (rankBundleOracle data) :=
  hintOracle_valid_of_adjacent_hops _ _
    (rankHintHop_adjacent _ (packedNeighborList data.neighbors) h.1 (packedRanks data.ranks))
theorem rankBundle_length_summary {n : ℕ} {edges : List (ℕ×ℕ)} {data : RankBundle}
    (h : RankBundleValid n edges data) :
    LengthSummaryValid (rankBundleOracle data) (packedRanks (n:=n) data.ranks) :=
  hintOracle_length_of_valid_rank _ _ h.2
#print axioms rankBundle_oracle_valid
#print axioms rankBundle_length_summary
end FullTurnCertificate
