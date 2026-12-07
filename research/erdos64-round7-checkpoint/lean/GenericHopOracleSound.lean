import FullTurnExecutablePrune

/-! Deterministic first-hit traces are automatically simple when they succeed.
Only positive local hop adjacency is needed to validate the bounded oracle;
no rank, distance, shortestness, or acyclicity premise is required. -/

namespace FullTurnCertificate
open SimpleGraph

section DeterministicTrace
variable {U : Type*} [DecidableEq U]
variable (hop : U → U → Option U) (target : U)

theorem traceOldPath_at_target (fuel : ℕ) :
    traceOldPath hop target fuel target=some [target] := by
  cases fuel <;> simp [traceOldPath]

theorem traceOldPath_success_step {fuel : ℕ} {u : U} {p : List U}
    (hne : u≠target) (h : traceOldPath hop target fuel u=some p) :
    ∃ n w tail, fuel=n+1 ∧ hop u target=some w ∧
      traceOldPath hop target n w=some tail ∧ p=u::tail := by
  cases fuel with
  | zero => simp [traceOldPath,hne] at h
  | succ n =>
    rw [traceOldPath] at h
    simp only [if_neg hne] at h
    cases hw : hop u target with
    | none => simp [hw] at h
    | some w =>
      cases ht : traceOldPath hop target n w with
      | none => simp [hw,ht] at h
      | some tail =>
        have hp : u::tail=p := by simpa [hw,ht] using h
        exact ⟨n,w,tail,rfl,rfl,ht,hp.symm⟩

/-- Successful fixed-target traces have the same entire output regardless
of their fuel bounds. This follows from deterministic hops and immediate
termination at the first target visit. -/
theorem traceOldPath_success_unique {fuel other : ℕ} {u : U} {p q : List U}
    (hp : traceOldPath hop target fuel u=some p)
    (hq : traceOldPath hop target other u=some q) : p=q := by
  induction fuel generalizing other u p q with
  | zero =>
    by_cases hu : u=target
    · subst u
      have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target 0).symm.trans hp)
      have hq' : [target]=q := Option.some.inj ((traceOldPath_at_target hop target other).symm.trans hq)
      exact hp'.symm.trans hq'
    · simp [traceOldPath,hu] at hp
  | succ fuel ih =>
    by_cases hu : u=target
    · subst u
      have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target (fuel+1)).symm.trans hp)
      have hq' : [target]=q := Option.some.inj ((traceOldPath_at_target hop target other).symm.trans hq)
      exact hp'.symm.trans hq'
    · obtain ⟨n,w,tail,hn,hw,ht,rfl⟩ := traceOldPath_success_step hop target hu hp
      have hn' : n=fuel := by omega
      subst n
      obtain ⟨m,z,rest,_,hz,hr,rfl⟩ := traceOldPath_success_step hop target hu hq
      have hwz : w=z := Option.some.inj (hw.symm.trans hz)
      subst z
      rw [ih ht hr]

/-- Every state appearing in a successful trace has its own successful
trace whose output is no longer than that containing trace. -/
theorem traceOldPath_member_success {fuel : ℕ} {u x : U} {p : List U}
    (hp : traceOldPath hop target fuel u=some p) (hx : x∈p) :
    ∃ n q, traceOldPath hop target n x=some q ∧ q.length≤p.length := by
  induction fuel generalizing u p x with
  | zero =>
    by_cases hu : u=target
    · subst u
      have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target 0).symm.trans hp)
      subst p
      have hx' : x=target := by simpa using hx
      subst x
      exact ⟨0,[target],traceOldPath_at_target hop target 0,le_rfl⟩
    · simp [traceOldPath,hu] at hp
  | succ fuel ih =>
    by_cases hu : u=target
    · subst u
      have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target (fuel+1)).symm.trans hp)
      subst p
      have hx' : x=target := by simpa using hx
      subst x
      exact ⟨0,[target],traceOldPath_at_target hop target 0,le_rfl⟩
    · obtain ⟨n,w,tail,hn,_,ht,rfl⟩ := traceOldPath_success_step hop target hu hp
      have hn' : n=fuel := by omega
      subst n
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨fuel+1,x::tail,hp,le_rfl⟩
      · obtain ⟨m,q,hq,hlen⟩ := ih ht hx
        exact ⟨m,q,hq,by simp only [List.length_cons]; omega⟩

/-- A repeated state would have two identical deterministic successful
suffixes, one strictly shorter than the other. -/
theorem traceOldPath_success_nodup {fuel : ℕ} {u : U} {p : List U}
    (hp : traceOldPath hop target fuel u=some p) : p.Nodup := by
  induction fuel generalizing u p with
  | zero =>
    by_cases hu : u=target
    · subst u
      have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target 0).symm.trans hp)
      subst p
      simp
    · simp [traceOldPath,hu] at hp
  | succ fuel ih =>
    by_cases hu : u=target
    · subst u
      have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target (fuel+1)).symm.trans hp)
      subst p
      simp
    · obtain ⟨n,w,tail,hn,_,ht,rfl⟩ := traceOldPath_success_step hop target hu hp
      have hn' : n=fuel := by omega
      subst n
      apply List.nodup_cons.mpr
      refine ⟨?_,ih ht⟩
      intro huMem
      obtain ⟨m,q,hq,hlen⟩ := traceOldPath_member_success hop target ht huMem
      have he : u::tail=q := traceOldPath_success_unique hop target hp hq
      have hlen' := congrArg List.length he
      simp only [List.length_cons] at hlen'
      omega

/-- Every successful trace begins at its supplied state. -/
theorem traceOldPath_success_head {fuel : ℕ} {u : U} {p : List U}
    (hp : traceOldPath hop target fuel u=some p) : p.head?=some u := by
  by_cases hu : u=target
  · subst u
    have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target fuel).symm.trans hp)
    subst p
    rfl
  · obtain ⟨_,_,_,_,_,_,rfl⟩ := traceOldPath_success_step hop target hu hp
    rfl

/-- Positive local hops are enough to make every successful trace a valid
simple old path. The no-repetition conclusion uses no graph hypothesis. -/
theorem traceOldPath_valid_of_adjacent_hops (H : SimpleGraph U)
    (hadj : ∀ u v w, u≠v → hop u v=some w → H.Adj u w)
    {fuel : ℕ} {u : U} {p : List U}
    (hp : traceOldPath hop target fuel u=some p) : OldPathValid H u target p := by
  have hnodup : p.Nodup := traceOldPath_success_nodup hop target hp
  induction fuel generalizing u p with
  | zero =>
    by_cases hu : u=target
    · subst u
      have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target 0).symm.trans hp)
      subst p
      simp [OldPathValid]
    · simp [traceOldPath,hu] at hp
  | succ fuel ih =>
    by_cases hu : u=target
    · subst u
      have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target (fuel+1)).symm.trans hp)
      subst p
      simp [OldPathValid]
    · obtain ⟨n,w,tail,hn,hw,ht,rfl⟩ := traceOldPath_success_step hop target hu hp
      have hn' : n=fuel := by omega
      subst n
      have htail : OldPathValid H w target tail := ih ht (traceOldPath_success_nodup hop target ht)
      refine ⟨rfl,?_,hnodup,?_⟩
      · simp only [List.getLast?_cons,htail.2.1,Option.getD_some]
      · apply htail.2.2.2.cons
        intro y hy
        have hy' : w=y := by simpa only [htail.1,Option.mem_some_iff] using hy
        subst y
        exact hadj u target w hu hw

/-- A deterministic first-hit hop oracle is valid whenever each positive
hop before the target is a genuine graph edge. Fuel exhaustion returns none
and needs no path witness. -/
theorem hintOracle_valid_of_adjacent_hops (H : SimpleGraph U)
    (hadj : ∀ u v w, u≠v → hop u v=some w → H.Adj u w) :
    OracleValid H (hintOracle hop) := by
  intro u v
  cases hp : hintOracle hop u v with
  | none => trivial
  | some p =>
    exact traceOldPath_valid_of_adjacent_hops hop v H hadj hp

#print axioms traceOldPath_success_unique
#print axioms traceOldPath_member_success
#print axioms traceOldPath_success_nodup
#print axioms traceOldPath_valid_of_adjacent_hops
#print axioms hintOracle_valid_of_adjacent_hops
end DeterministicTrace
end FullTurnCertificate
