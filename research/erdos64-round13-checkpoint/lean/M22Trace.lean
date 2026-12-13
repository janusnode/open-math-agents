import M22Chain
/-!
# Gluing half-open simple paths

Every route owns its initial vertex and omits its terminal vertex from its
support. A circular list of routes with disjoint supports therefore yields
a simple cycle, whether or not a junction traverses a matching edge.
-/
open SimpleGraph Function Finset
open scoped Classical
namespace TwentyTwo.ZigRoute
variable {V : Type} {G : SimpleGraph V}

structure Route (G : SimpleGraph V) where
  n : ℕ
  v : ℕ → V
  pos : 1 ≤ n
  step : ∀ i, i < n → G.Adj (v i) (v (i+1))
  inj : ∀ i j, i < n → j < n → v i = v j → i = j

def Route.sees (P : Route G) (x : V) : Prop := ∃ i, i < P.n ∧ P.v i = x
def Route.last (P : Route G) := P.v P.n

lemma Route.first (P : Route G) : P.sees (P.v 0) := ⟨0,P.pos,rfl⟩

lemma two_routes (A B : Route G) (h : A.last = B.v 0)
    (apart : ∀ x, A.sees x → ¬ B.sees x) :
    ∃ P : Route G, P.n = A.n+B.n ∧ P.v 0 = A.v 0 ∧ P.v 1 = A.v 1 ∧
      P.last = B.last ∧ P.v (P.n-1) = B.v (B.n-1) ∧ ∀ x, P.sees x ↔ A.sees x ∨ B.sees x := by
  let v := fun i => if i < A.n then A.v i else B.v (i-A.n)
  have ha (i : ℕ) (hi : i ≤ A.n) : v i = A.v i := by
    rcases hi.eq_or_lt with rfl|hlt
    · simp [v,← h,Route.last]
    · simp [v,hlt]
  have hb (i : ℕ) (hi : A.n ≤ i) : v i = B.v (i-A.n) :=
    if_neg (not_lt.mpr hi)
  have hA := A.pos
  have hB := B.pos
  have hs (i : ℕ) (hi : i < A.n+B.n) : G.Adj (v i) (v (i+1)) := by
    by_cases h' : i < A.n
    · rw [ha i h'.le,ha _ h']
      exact A.step i h'
    rw [hb i (by omega),hb _ (by omega),show i+1-A.n=i-A.n+1 by omega]
    exact B.step _ (by omega)
  have hmix (i j : ℕ) (hi : i < A.n) (hj : A.n ≤ j) (he : j < A.n+B.n) : v i ≠ v j := by
    rw [ha _ hi.le,hb _ hj]
    exact fun eq => apart (A.v i) ⟨i,hi,rfl⟩ ⟨j-A.n,by omega,eq.symm⟩
  have hinj (i j : ℕ) (hi : i < A.n+B.n) (hj : j < A.n+B.n) (he : v i = v j) : i = j := by
    by_cases h1 : i < A.n <;> by_cases h2 : j < A.n
    · rw [ha _ h1.le,ha _ h2.le] at he
      exact A.inj i j h1 h2 he
    · exact (hmix i j h1 (by omega) hj he).elim
    · exact (hmix j i h2 (by omega) hi he.symm).elim
    · rw [hb i (by omega),hb j (by omega)] at he
      have := B.inj _ _ (by omega) (by omega) he
      omega
  let P : Route G := ⟨A.n+B.n,v,by omega,hs,hinj⟩
  refine ⟨P,rfl,ha 0 (by omega),ha 1 hA,?_,?_,?_⟩
  · change v (A.n+B.n) = B.v B.n
    rw [hb _ (by omega),Nat.add_sub_cancel_left]
  · change v (A.n+B.n-1) = B.v (B.n-1)
    rw [hb _ (by omega),show A.n+B.n-1-A.n=B.n-1 by omega]
  · intro x
    change (∃ i, i < A.n+B.n ∧ v i = x) ↔ _
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases he : i < A.n
      · exact Or.inl ⟨i,he,(ha i he.le).symm⟩
      · exact Or.inr ⟨i-A.n,by omega,(hb i (by omega)).symm⟩
    · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
      · exact ⟨i,by omega,ha i hi.le⟩
      · exact ⟨A.n+i,by omega,by rw [hb _ (by omega),Nat.add_sub_cancel_left]⟩

lemma join_routes (f : ℕ → Route G) (n : ℕ)
    (next : ∀ i, i < n → (f i).last = (f (i+1)).v 0)
    (apart : ∀ i j, i < j → j ≤ n → ∀ x, (f i).sees x → ¬ (f j).sees x) :
    ∃ P : Route G, P.n = ∑ i ∈ range (n+1), (f i).n ∧ P.v 0 = (f 0).v 0 ∧
      P.v 1 = (f 0).v 1 ∧ P.last = (f n).last ∧ P.v (P.n-1) = (f n).v ((f n).n-1) ∧
      ∀ x, P.sees x ↔ ∃ i, i ≤ n ∧ (f i).sees x := by
  induction n with
  | zero => exact ⟨f 0,by simp,rfl,rfl,rfl,rfl,fun x => by simp⟩
  | succ n ih =>
    obtain ⟨A,hn,h0,h1,he,_,hv⟩ := ih (fun i hi => next i (by omega))
      (fun i j hij hj => apart i j hij (by omega))
    have hd (x : V) (hx : A.sees x) : ¬ (f (n+1)).sees x := by
      obtain ⟨i,hi,hx⟩ := (hv x).mp hx
      exact apart i _ (by omega) le_rfl x hx
    obtain ⟨P,hP,hP0,hP1,hPe,hPt,hPv⟩ :=
      two_routes A (f (n+1)) (he.trans (next n (Nat.lt_succ_self n))) hd
    refine ⟨P,by rw [sum_range_succ,hP,hn],hP0.trans h0,hP1.trans h1,hPe,hPt,?_⟩
    intro x
    rw [hPv,hv]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n+1,le_rfl,h⟩
    · rintro ⟨i,hi,h⟩
      rcases hi.eq_or_lt with rfl|hl
      · exact Or.inr h
      · exact Or.inl ⟨i,by omega,h⟩

lemma Route.wrap (P : Route G) (h : P.last = P.v 0) {n : ℕ} [NeZero n]
    (eq : P.n = n) (hn : 2 ≤ n) :
    ∃ c : Fin n → V, Injective c ∧ (∀ i, G.Adj (c i) (c (i+1))) ∧
      c 0 = P.v 0 ∧ c 1 = P.v 1 ∧ c ⟨n-1,by omega⟩=P.v (P.n-1) ∧ ∀ x, P.sees x → x ∈ Set.range c := by
  refine ⟨fun i => P.v i.val,?_,?_,rfl,?_,?_,?_⟩
  · intro i j he
    exact Fin.ext (P.inj i.val j.val (by omega) (by omega) he)
  · intro i
    have hi := P.step i.val (by omega)
    change G.Adj (P.v i.val) (P.v (i+1).val)
    rw [Fin.val_add, show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt hn]
    by_cases hc : i.val+1 < n
    · rwa [Nat.mod_eq_of_lt hc]
    · rw [show i.val+1 = n by omega,Nat.mod_self]
      rw [show i.val+1 = P.n by omega] at hi
      exact (show P.v P.n = P.v 0 from h) ▸ hi
  · exact congrArg P.v (show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt hn)
  · rw [eq]
  · rintro x ⟨i,hi,rfl⟩
    exact ⟨⟨i,by omega⟩,rfl⟩

lemma Route.cycle (P : Route G) (h : P.last = P.v 0) (hn : 3 ≤ P.n) :
    cycleGraph P.n ⊑ G := by
  let : NeZero P.n := ⟨by omega⟩
  obtain ⟨c,hi,hs,_⟩ := P.wrap h rfl (by omega)
  exact makeCycle c hi hs

end TwentyTwo.ZigRoute
