import ContactLine
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Star
variable {V : Type} {G : SimpleGraph V}
variable {A B C P Q : Ring V} {i j : Fin 22} {x y d L N p q t : ℕ}

structure Run (P Q : Ring V) (L N p q t : ℕ) : Prop where
  bounds : 0<p ∧ 0<q ∧ 0<t ∧ p+t<L ∧ q+t<N
  together : ∀ k : ℕ, k ≤ t → P (↑p+↑k) = Q (↑q+↑k)
  lo : P (↑p-1) ≠ Q (↑q-1)
  hi : P (↑p+↑t+1) ≠ Q (↑q+↑t+1)

lemma Run.size (h : Run P Q L N p q t) (a : OuterArc G A P L) (b : OuterArc G A Q N)
    (hg : Girth G) (no : ¬cycleGraph 32 ⊑ G) : t ≤ 11 ∧ t ≠ 6 := by
  have r := h.bounds
  have s := a.small
  have left : atIndex P ↑p 21 ≠ atIndex Q ↑q 21 := by
    simpa only [atIndex,sub_eq_add_neg,show (-1 : Fin 22) = 21 by decide,add_comm] using h.lo
  have eq (k : ℕ) (hk : k ≤ t) : atIndex P ↑p ↑k = atIndex Q ↑q ↑k := by
    simpa only [atIndex,add_comm] using h.together k hk
  constructor
  · by_contra! big
    have v : (↑(22-t) : Fin 22).val = 22-t := Nat.mod_eq_of_lt (show 22-t<22 by omega)
    apply (a.good.atIndex ↑p).flip.apart (b.good.atIndex ↑q).flip hg
      (by simpa [TwentyTwo.flip] using eq 0 (by omega))
      (by simpa [TwentyTwo.flip,show (-1 : Fin 22) = 21 by decide] using left)
      ↑(22-t) ↑(22-t) (by omega) (by omega) (by omega)
    simpa [TwentyTwo.flip,castDiff (show t≤22 by omega)] using eq t le_rfl
  intro e
  subst t
  have hh := (a.good.atIndex ↑p).hover (b.good.atIndex ↑q) hg no
    (eq 0 (by decide)) (eq 1 (by decide)) (eq 2 (by decide)) (eq 3 (by decide))
    (eq 4 (by decide)) (eq 5 (by decide)) (eq 6 (by decide))
  have hh' := hh.resolve_right left
  apply h.hi
  rw [add_assoc,add_assoc (↑q : Fin 22)]
  simpa only [atIndex,add_comm, show (↑(6:ℕ) : Fin 22) + 1 = 7 by decide] using hh'

/-- Extend a common oriented edge up to the first disagreement. The run
stops strictly before either exterior path reaches the central cycle. -/
lemma extend (a : OuterArc G A P L) (b : OuterArc G A Q N)
    (hp : 0<p ∧ p<L) (hq : 0<q ∧ q<N) (e : P ↑p = Q ↑q)
    (l : P (↑p-1) ≠ Q (↑q-1)) (r : P (↑p+1) = Q (↑q+1))
    (sep : P ↑L ≠ Q ↑N) : ∃ t : ℕ, Run P Q L N p q t := by
  classical
  have m : ∃ k : ℕ, k ≤ L-p ∧ k ≤ N-q ∧ P (↑p+↑k) ≠ Q (↑q+↑k) := by
    rcases lt_trichotomy (L-p) (N-q) with lt|eq|gt
    · refine ⟨L-p,le_rfl,lt.le,?_⟩
      rw [← Nat.cast_add,← Nat.cast_add,Nat.add_sub_of_le hp.2.le]
      exact fun z => b.inner (q+(L-p)) (by omega) (by omega) (z ▸ a.dst)
    · refine ⟨L-p,le_rfl,eq.le,?_⟩
      rw [← Nat.cast_add,← Nat.cast_add,Nat.add_sub_of_le hp.2.le,eq,Nat.add_sub_of_le hq.2.le]
      exact sep
    refine ⟨N-q,gt.le,le_rfl,?_⟩
    rw [← Nat.cast_add,← Nat.cast_add,Nat.add_sub_of_le hq.2.le]
    exact fun z => a.inner (p+(N-q)) (by omega) (by omega) (z.symm ▸ b.dst)
  obtain ⟨u,v,w⟩ := Nat.find_spec m
  have z : 1 < Nat.find m := by
    by_contra! n
    rcases show Nat.find m = 0 ∨ Nat.find m = 1 by omega with h|h
    · simp [h,e] at w
    · simp [h,r] at w
  refine ⟨Nat.find m - 1,⟨by omega,by omega,by omega,by omega,by omega⟩,?_,l,?_⟩
  · intro k hk
    by_contra ne
    exact Nat.find_min m (show k<Nat.find m by omega) ⟨by omega,by omega,ne⟩
  · rw [add_assoc,add_assoc (↑q : Fin 22),← Nat.cast_succ,
      show (Nat.find m - 1).succ = Nat.find m by omega]
    exact w

lemma stepSplit (h : Good G P) (i : Fin 22) :
    G.Adj (P i) (P (i-1)) ∧ G.Adj (P i) (P (i+1)) ∧ P (i-1) ≠ P (i+1) :=
  ⟨by simpa using (h.step (i-1)).symm,h.step i,fun e => by have := h.inj e; omega⟩

lemma firstRun [Fintype V] [DecidableRel G.Adj] (hd : ∀ v, G.degree v = 3)
    (a : OuterArc G A P L) (b : OuterArc G A Q N)
    (sep : P ↑L ≠ Q ↑N ∧ P ↑L ≠ Q 0) (sep0 : P 0 ≠ Q 0 ∧ P 0 ≠ Q ↑N)
    (hit : ∃ a b : ℕ, 0<a ∧ a<L ∧ 0<b ∧ b<N ∧ P ↑a=Q ↑b) :
    ∃ p q t : ℕ, Run P Q L N p q t ∨ Run P (mirror Q N) L N p q t := by
  classical
  let p := Nat.find hit
  obtain ⟨q,hp,hl,hq,hn,e⟩ := Nat.find_spec hit
  change 0<p at hp
  change p<L at hl
  change P ↑p=Q ↑q at e
  have away (k : ℕ) (hk : k ≤ N) (bad : P (↑p-1) = Q ↑k) : False := by
    rw [← Nat.cast_one (R:=Fin 22),← castDiff hp] at bad
    by_cases hp' : p=1
    · have : Q ↑k ∈ Set.range A := by
        rw [← bad,hp',Nat.sub_self,Nat.cast_zero]
        exact a.src
      have k' : k=0 ∨ k=N := by
        by_contra! ne
        exact b.inner k (by omega) (by omega) this
      rw [hp',Nat.sub_self,Nat.cast_zero] at bad
      rcases k' with h|h
      · rw [h,Nat.cast_zero] at bad; exact sep0.1 bad
      · rw [h] at bad; exact sep0.2 bad
    have mem := a.inner (p-1) (by omega) (by omega)
    have k0 : k ≠ 0 := by
      rintro rfl
      apply mem
      rw [bad,Nat.cast_zero]
      exact b.src
    have kn : k ≠ N := by
      rintro rfl
      exact mem (bad.symm ▸ b.dst)
    exact Nat.find_min hit (show p-1 < p by omega) ⟨k,by omega,by omega,by omega,by omega,bad⟩
  have ll : P (↑p-1) ≠ Q (↑q-1) := by
    simpa only [castDiff hq,Nat.cast_one] using away (q-1) (by omega)
  have lr : P (↑p-1) ≠ Q (↑q+1) := by
    simpa only [Nat.cast_succ] using away (q+1) hn
  obtain ⟨r,s,u⟩ := stepSplit a.good p
  obtain ⟨f,g,z⟩ := stepSplit b.good q
  rw [← e] at f g
  rcases three hd r f g s ll lr z with eq|eq|eq
  · exact (u eq.symm).elim
  · have k : (↑(N-q) : Fin 22) = ↑N-↑q := castDiff hn.le
    obtain ⟨t,d⟩ := extend a b.backwards (p:=p) (q:=N-q) ⟨hp,hl⟩ ⟨by omega,by omega⟩
      (by rw [mir (show N-q ≤ N by omega),show N-(N-q)=q by omega]; exact e)
      (by convert lr using 2; simp only [mirror,TwentyTwo.flip,atIndex,k]; congr 1; abel)
      (by convert eq using 2; simp only [mirror,TwentyTwo.flip,atIndex,k]; congr 1; abel)
      (by simpa [mirror,TwentyTwo.flip,atIndex] using sep.2)
    exact ⟨_,_,_,Or.inr d⟩
  · obtain ⟨t,d⟩ := extend a b ⟨hp,hl⟩ ⟨hq,hn⟩ e ll eq sep.1
    exact ⟨_,_,_,Or.inl d⟩
end TwentyTwo.Star
