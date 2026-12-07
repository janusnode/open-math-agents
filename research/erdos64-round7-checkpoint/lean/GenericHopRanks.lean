import FullTurnExecutablePrune

/-! A partial rank table certifies successful first-hit trace lengths using
only local rank/hop equations. No shortestness or ambient graph premise is
required. Unknown ranks supply no information and never justify rejection. -/

namespace FullTurnCertificate

section Ranks
variable {U : Type*} [DecidableEq U]

def HopRankEntryValid (hop : U → U → Option U) (rank : U → U → Option ℕ)
    (u v : U) : Prop :=
  match rank u v with
  | none => True
  | some 0 => u=v
  | some (d+1) => d+1≤11 ∧ u≠v ∧
      match hop u v with
      | none => False
      | some w => rank w v=some d

instance (hop : U → U → Option U) (rank : U → U → Option ℕ) (u v : U) :
    Decidable (HopRankEntryValid hop rank u v) := by
  unfold HopRankEntryValid
  cases rank u v with
  | none => infer_instance
  | some d =>
    cases d with
    | zero => infer_instance
    | succ d => cases hop u v <;> infer_instance

def HopRankValid (hop : U → U → Option U) (rank : U → U → Option ℕ) : Prop :=
  ∀ u v, HopRankEntryValid hop rank u v

instance [Fintype U] (hop : U → U → Option U) (rank : U → U → Option ℕ) :
    Decidable (HopRankValid hop rank) := by
  unfold HopRankValid
  infer_instance

omit [DecidableEq U] in
theorem valid_rank_zero {hop : U → U → Option U} {rank : U → U → Option ℕ}
    (h : HopRankValid hop rank) {u v : U} (hr : rank u v=some 0) : u=v := by
  have hh := h u v
  simpa only [HopRankEntryValid,hr] using hh

omit [DecidableEq U] in
theorem valid_rank_succ {hop : U → U → Option U} {rank : U → U → Option ℕ}
    (h : HopRankValid hop rank) {u v : U} {d : ℕ}
    (hr : rank u v=some (d+1)) :
    d+1≤11 ∧ u≠v ∧ ∃ w, hop u v=some w ∧ rank w v=some d := by
  have hh := h u v
  simp only [HopRankEntryValid,hr] at hh
  refine ⟨hh.1,hh.2.1,?_⟩
  cases hw : hop u v with
  | none => simp only [hw] at hh; exact False.elim hh.2.2
  | some w => exact ⟨w,rfl,by simpa only [hw] using hh.2.2⟩

/-- A certified rank d gives a successful trace of exactly d edges for any
fuel at least d. This is proved by rank induction, not by tracing n² paths. -/
theorem traceOldPath_of_valid_rank (hop : U → U → Option U) (rank : U → U → Option ℕ)
    (h : HopRankValid hop rank) :
    ∀ d : ℕ, ∀ u v : U, ∀ fuel : ℕ, rank u v=some d → d≤fuel →
      ∃ p, traceOldPath hop v fuel u=some p ∧ p.length=d+1 := by
  intro d
  induction d with
  | zero =>
    intro u v fuel hr _
    have huv := valid_rank_zero h hr
    subst v
    refine ⟨[u],?_,rfl⟩
    cases fuel <;> simp [traceOldPath]
  | succ d ih =>
    intro u v fuel hr hf
    obtain ⟨_,hne,w,hw,hrw⟩ := valid_rank_succ h hr
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨p,hp,hlen⟩ := ih w v fuel hrw (by omega)
      refine ⟨u::p,?_,?_⟩
      · simp [traceOldPath,hne,hw,hp]
      · simp only [List.length_cons,hlen]

/-- One-way compatibility with the existing eleven-step path oracle.
An unknown rank is permitted even when the oracle has a successful path. -/
theorem hintOracle_length_of_valid_rank (hop : U → U → Option U)
    (rank : U → U → Option ℕ) (h : HopRankValid hop rank)
    (u v : U) (d : ℕ) (hr : rank u v=some d) :
    ∃ p, hintOracle hop u v=some p ∧ p.length-1=d := by
  have hd : d≤11 := by
    cases d with
    | zero => omega
    | succ d => exact (valid_rank_succ h hr).1
  obtain ⟨p,hp,hlen⟩ := traceOldPath_of_valid_rank hop rank h d u v 11 hr hd
  exact ⟨p,hp,by omega⟩

#print axioms traceOldPath_of_valid_rank
#print axioms hintOracle_length_of_valid_rank
end Ranks
end FullTurnCertificate
