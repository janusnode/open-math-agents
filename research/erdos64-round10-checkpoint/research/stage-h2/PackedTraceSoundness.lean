import OddPackedPathOracle

/-! Soundness of positive next-hop traces from a decreasing natural potential.
No finite path enumeration, shortestness claim, or graph-specific oracle is assumed. -/
namespace OddContact
open SimpleGraph

theorem traceOldPath_of_decreasing {U : Type*} [DecidableEq U]
    (H : SimpleGraph U) (target : U) (next : U → U → U) (d : U → ℕ)
    (hzero : ∀ u, d u = 0 ↔ u = target)
    (hadj : ∀ u, u ≠ target → H.Adj u (next u target))
    (hdrop : ∀ u, u ≠ target → d (next u target)+1=d u) :
    ∀ fuel u, d u ≤ fuel → ∃ p,
      traceOldPath (fun x y => some (next x y)) target fuel u = some p ∧
      OldPathValid H u target p ∧ p.length-1=d u ∧
      ∀ z ∈ p, d z ≤ d u := by
  have hd : d target=0 := (hzero target).mpr rfl
  have terminal (fuel : ℕ) : ∃ p,
      traceOldPath (fun x y => some (next x y)) target fuel target=some p ∧
      OldPathValid H target target p ∧ p.length-1=d target ∧
      ∀ z ∈ p, d z ≤ d target := by
    refine ⟨[target], ?_, ?_, ?_, ?_⟩
    · cases fuel <;> simp [traceOldPath]
    · simp [OldPathValid]
    · simp [hd]
    · intro z hz
      have hz' : z=target := by simpa using hz
      subst z
      exact le_rfl
  intro fuel
  induction fuel with
  | zero =>
    intro u hu
    have hu0 : d u=0 := by omega
    have h := (hzero u).mp hu0
    subst u
    exact terminal 0
  | succ fuel ih =>
    intro u hu
    by_cases he : u=target
    · subst u
      exact terminal (fuel+1)
    have hdu := hdrop u he
    have hchild : d (next u target) ≤ fuel := by omega
    obtain ⟨p,htrace,hvalid,hlen,hpot⟩ := ih (next u target) hchild
    cases p with
    | nil => simp [OldPathValid] at hvalid
    | cons w tail =>
      have hw : w=next u target := by simpa using hvalid.1
      subst w
      have hnot : u ∉ next u target :: tail := by
        intro hm
        have hle := hpot u hm
        omega
      refine ⟨u :: next u target :: tail, ?_, ?_, ?_, ?_⟩
      · simp [traceOldPath,he,htrace]
      · refine ⟨rfl, ?_, List.nodup_cons.mpr ⟨hnot,hvalid.2.2.1⟩, ?_⟩
        · simpa only [List.getLast?_cons_cons] using hvalid.2.1
        · exact hvalid.2.2.2.cons_cons (hadj u he)
      · simp only [List.length_cons] at hlen ⊢
        omega
      · intro z hz
        rcases List.mem_cons.mp hz with hz | hz
        · subst z
          exact le_rfl
        · have hle := hpot z hz
          omega

#print axioms traceOldPath_of_decreasing
end OddContact
