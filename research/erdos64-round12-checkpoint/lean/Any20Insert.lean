import Any20Trace
/-!
# Attaching one 20-cycle to a simple closed route

Replace an exposed edge of the route by the other nineteen edges of
a face. If the new face meets the route only at the two ends of this
edge, the resulting closed route is simple. All other boundary edges
remain exposed, so insertions can branch as well as extend a chain.
-/
open SimpleGraph
open Fin.NatCast
namespace Twenty.Any
variable {V : Type} {G : SimpleGraph V}

def Route.edge (P : Route G) (x y : V) : Prop :=
  ∃ i, i < P.n ∧ (P.v i=x ∧ P.v (i+1)=y ∨ P.v i=y ∧ P.v (i+1)=x)

lemma Route.edge_symm {P : Route G} {x y : V} (h : P.edge x y) : P.edge y x := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨i,hi,e.symm⟩

/-- Pairwise equality in either orientation. -/
def Same (x y a b : V) := (x=a ∧ y=b) ∨ (x=b ∧ y=a)

private theorem attach (P : Route G) (hp : P.last=P.v 0) (A : Face G)
    (i : ℕ) (hi : i < P.n) (h0 : P.v i=A.c 0) (h1 : P.v (i+1)=A.c 1)
    (sep : ∀ x, P.sees x → x ∈ A.car → x=A.c 0 ∨ x=A.c 1) :
    ∃ Q : Route G, Q.n=P.n+18 ∧ Q.last=Q.v 0 ∧
      (∀ x, Q.sees x → P.sees x ∨ x ∈ A.car) ∧
      (∀ x y, P.edge x y → ¬Same x y (A.c 0) (A.c 1) → Q.edge x y) ∧
      ∀ k : Fin 20, k ≠ 0 → Q.edge (A.c k) (A.c (k+1)) := by
  let f := fun j => if j ≤ i then P.v j else if j < i+19 then A.c (-↑(j-i : ℕ)) else P.v (j-18)
  have left (j : ℕ) (hj : j ≤ i) : f j=P.v j := if_pos hj
  have right (j : ℕ) (hj : i+19 ≤ j) : f j=P.v (j-18) := by
    simp [f,show ¬ j ≤ i by omega,not_lt.mpr hj]
  have mid (j : ℕ) (hj : i ≤ j) (hj' : j ≤ i+19) : f j=A.c (-↑(j-i : ℕ)) := by
    by_cases h : j=i
    · rw [h,left i le_rfl,h0,Nat.sub_self,Nat.cast_zero,neg_zero]
    by_cases h' : j=i+19
    · rw [h',right _ le_rfl,show i+19-18=i+1 by omega,h1,Nat.add_sub_cancel_left]
      rfl
    simp [f,show ¬j ≤ i by omega,show j < i+19 by omega]
  have steps (j : ℕ) (hj : j < P.n+18) : G.Adj (f j) (f (j+1)) := by
    by_cases h : j < i
    · rw [left _ h.le,left _ h]
      exact P.step _ (by omega)
    by_cases h' : i+19 ≤ j
    · rw [right _ h',right _ (by omega),show j+1-18=j-18+1 by omega]
      exact P.step _ (by omega)
    rw [mid _ (by omega) (by omega),mid _ (by omega) (by omega),
      show j+1-i=j-i+1 by omega,Nat.cast_succ]
    exact A.ok.flip.step _
  have privatePt (j : ℕ) (hj : i<j) (hj' : j < i+19) : ¬ P.sees (f j) := by
    rw [mid _ hj.le hj'.le]
    intro h
    have avoid : ∀ k : Fin 20, 1 ≤ k.val → k.val ≤ 18 → -k ≠ 0 ∧ -k ≠ 1 := by decide
    have hval : ((↑(j-i:ℕ) : Fin 20)).val=j-i := by
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    have hh := avoid (↑(j-i:ℕ)) (by omega) (by omega)
    rcases sep _ h (A.mem _) with e|e
    · exact hh.1 (A.ok.inj e)
    · exact hh.2 (A.ok.inj e)
  have diff (j k : ℕ) (hj : j<k) (hk : k<P.n+18) : f j ≠ f k := by
    intro e
    by_cases h : j ≤ i
    · rw [left _ h] at e
      by_cases h' : k ≤ i
      · rw [left _ h'] at e
        exact hj.ne (P.inj _ _ (by omega) (by omega) e)
      by_cases h'' : k < i+19
      · exact privatePt k (by omega) h'' ⟨j,by omega,e⟩
      rw [right _ (by omega)] at e
      have := P.inj _ _ (by omega) (by omega) e
      omega
    by_cases h' : i+19 ≤ k
    · rw [right _ h'] at e
      by_cases h'' : j < i+19
      · exact privatePt j (by omega) h'' ⟨k-18,by omega,e.symm⟩
      rw [right _ (by omega)] at e
      have := P.inj _ _ (by omega) (by omega) e
      omega
    rw [mid _ (by omega) (by omega),mid _ (by omega) (by omega)] at e
    have hh := congrArg Fin.val (neg_injective (A.ok.inj e))
    rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : j-i < 20),
      Nat.mod_eq_of_lt (by omega : k-i < 20)] at hh
    omega
  have hinj (j k : ℕ) (hj : j<P.n+18) (hk : k<P.n+18) (e : f j=f k) : j=k := by
    rcases lt_trichotomy j k with h|h|h
    · exact (diff j k h hk e).elim
    · exact h
    · exact (diff k j h hj e.symm).elim
  let Q : Route G := ⟨P.n+18,f,by omega,steps,hinj⟩
  refine ⟨Q,rfl,?_,?_,?_,?_⟩
  · change f (P.n+18) = f 0
    rw [right _ (by omega),Nat.add_sub_cancel,left _ (by omega)]
    exact hp
  · rintro _ ⟨j,hj,rfl⟩
    change j<P.n+18 at hj
    change P.sees (f j) ∨ f j ∈ A.car
    by_cases h : j ≤ i
    · exact Or.inl ⟨j,by omega,(left j h).symm⟩
    by_cases h' : i+19 ≤ j
    · exact Or.inl ⟨j-18,by omega,(right j h').symm⟩
    rw [mid _ (by omega) (by omega)]
    exact Or.inr (A.mem _)
  · rintro x y ⟨j,hj,hxy⟩ hn
    rcases lt_trichotomy j i with h|h|h
    · refine ⟨j,show j<P.n+18 by omega,?_⟩
      change f j=x ∧ f (j+1)=y ∨ f j=y ∧ f (j+1)=x
      rwa [left _ h.le,left _ h]
    · rw [h,h0,h1] at hxy
      exact (hn (by unfold Same;tauto)).elim
    · refine ⟨j+18,show j+18<P.n+18 by omega,?_⟩
      change f (j+18)=x ∧ f (j+18+1)=y ∨ f (j+18)=y ∧ f (j+18+1)=x
      rwa [right _ (by omega),right _ (by omega),Nat.add_sub_cancel,show j+18+1-18=j+1 by omega]
  · intro k hk
    let t := 19-k.val
    have ht : t ≤ 18 := by unfold t; omega
    have he : -(↑t:Fin 20)=k+1 ∧ -(↑(t+1):Fin 20)=k :=
      (by decide : ∀ k : Fin 20, k≠0 →
        -(↑(19-k.val:ℕ):Fin 20)=k+1 ∧ -(↑(19-k.val+1:ℕ):Fin 20)=k) k hk
    refine ⟨i+t,show i+t<P.n+18 by omega,Or.inr ?_⟩
    change f (i+t)=A.c (k+1) ∧ f (i+t+1)=A.c k
    rw [mid _ (by omega) (by omega),mid _ (by omega) (by omega),Nat.add_sub_cancel_left,
      show i+t+1-i=t+1 by omega,he.1,he.2]
    exact ⟨rfl,rfl⟩

theorem Route.attach (P : Route G) (hp : P.last=P.v 0) (A : Face G)
    (e : P.edge (A.c 0) (A.c 1))
    (sep : ∀ x, P.sees x → x ∈ A.car → x=A.c 0 ∨ x=A.c 1) :
    ∃ Q : Route G, Q.n=P.n+18 ∧ Q.last=Q.v 0 ∧
      (∀ x, Q.sees x → P.sees x ∨ x ∈ A.car) ∧
      (∀ x y, P.edge x y → ¬Same x y (A.c 0) (A.c 1) → Q.edge x y) ∧
      ∀ k : Fin 20, k ≠ 0 → Q.edge (A.c k) (A.c (k+1)) := by
  obtain ⟨i,hi,⟨h0,h1⟩|⟨h0,h1⟩⟩ := e
  · exact Twenty.Any.attach P hp A i hi h0 h1 sep
  let B : Face G := ⟨_, A.ok.rev⟩
  have car (x : V) (hx : x ∈ B.car) : x ∈ A.car := by
    obtain ⟨j,rfl⟩ := hx
    exact A.mem (1-j)
  obtain ⟨Q,hQ,hc,hv,ho,hn⟩ := Twenty.Any.attach P hp B i hi h0 h1
    (fun x h h' => (sep x h (car x h')).symm)
  refine ⟨Q,hQ,hc,fun x h => (hv x h).imp_right (car x),?_,?_⟩
  · intro x y exy h
    exact ho x y exy (fun e => h (Or.symm e))
  · intro k hk
    have h := Route.edge_symm (hn (-k) (neg_ne_zero.mpr hk))
    change Q.edge (A.c (1-(-k+1))) (A.c (1- -k)) at h
    simpa [add_comm] using h

end Twenty.Any
#print axioms Twenty.Any.Route.attach
