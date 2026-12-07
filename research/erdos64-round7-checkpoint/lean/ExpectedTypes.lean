import PureThetaTwoStatement

/-! This module checks only the already accepted statement interface.
It does not import or credit the pending full-stage assembly proof. -/
namespace FullTurnFinalAudit
open SimpleGraph

/-- No certificate, oracle, stage, coverage alias, or clean-theta alias occurs
in this expected public graph proposition. It intentionally quantifies Type0. -/
def ExpectedCoverageStatement : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v=3) → G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 10 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y) →
    (∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2) ∧
      (∀ i : Fin 12, i.val≤2 → A i=B i)) →
    (¬ ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤3) ∧
      (∀ i : Fin 12, i.val≤3 → A i=B i)) →
    (¬ ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤5) ∧
      (∀ i : Fin 12, i.val≤5 → A i=B i)) →
    cycleGraph 32 ⊑ G

theorem expected_statement_is_exact :
    FullTurnCertificate.PureThetaTwoCoverageStatement=ExpectedCoverageStatement := rfl

theorem coverage_alias_is_exact {V : Type*} (G : SimpleGraph V) :
    FullTurnCertificate.FullTurnCoverage G ↔
      ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
        ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y := Iff.rfl

theorem clean_theta_alias_is_exact {V : Type*} (G : SimpleGraph V) (length : ℕ) :
    DodecagonTheta.CleanTheta G length ↔
      ∃ A B : (cycleGraph 12).Copy G,
        (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤length) ∧
        (∀ i : Fin 12, i.val≤length → A i=B i) := Iff.rfl

#print axioms expected_statement_is_exact
#print axioms coverage_alias_is_exact
#print axioms clean_theta_alias_is_exact
end FullTurnFinalAudit
