import NoTheta
/-!
# Distinct faces linked by a private edge are disjoint

Take a first contact off the antipode on one face, and orient each
face towards the contact along a shorter arc. Girth forces the two
arcs to have lengths nine and ten. The latter arc, its complement,
and the former arc preceded by the linking edge form a forbidden theta.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b : Ring V}

private lemma orient (ha : Good G a) (i : Fin 20) :
    ∃ c : Ring V, Good G c ∧ c 0=a 0 ∧
      (c 1=a 1 ∧ c 19=a 19 ∨ c 1=a 19 ∧ c 19=a 1) ∧
      ∃ n : ℕ, n ≤ 10 ∧ (i ≠ 10 → n < 10) ∧ c ↑n=a i := by
  by_cases h : i.val ≤ 10
  · exact ⟨_,ha,rfl,Or.inl ⟨rfl,rfl⟩,i.val,h,by omega,by simp⟩
  · refine ⟨_,ha.flip,rfl,Or.inr ⟨rfl,rfl⟩,(-i).val,?_,?_,by simp [flip]⟩
    · exact (by decide : ∀ i : Fin 20, ¬ i.val ≤ 10 → (-i).val ≤ 10) i h
    · exact (by decide : ∀ i : Fin 20, ¬ i.val ≤ 10 → i≠10 → (-i).val < 10) i h


variable [Fintype V] [DecidableRel G.Adj] (S : Setting G M) (H : Hits G M)
include S H

private lemma missShort (ha : Good G a) {q : ℕ → V} {n : ℕ}
    (hq : Path G q n) (h0 : q 0=a 0) (h1 : q 1≠a 1) (h19 : q 1≠a 19)
    (hn : 1 ≤ n) (hn' : n ≤ 10) (i : Fin 20) : a i ≠ q n := by
  obtain ⟨c,hc,hc0,ht,m,hm,_,e⟩ := orient ha i
  rw [← e]
  have s := hc0.trans h0.symm
  have d : c 1 ≠ q 1 := by
    rcases ht with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> exact Ne.symm (by assumption)
  by_cases z : m=0
  · rw [z,Nat.cast_zero,s]
    exact hq.ne S.hg hn (by omega)
  by_cases short : m+n<20
  · exact Path.fork S.hg (hc.path m) hq (by simpa using s)
      (by simpa using d) (by omega) hn short
  obtain rfl : m=10 := by omega
  obtain rfl : n=10 := by omega
  have d' : c 19 ≠ q 1 := by
    rcases ht with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> exact Ne.symm (by assumption)
  intro f
  exact noTheta S H (hc.path 10) (hc.flip.path 10) hq rfl s rfl f
    (hc.inj.ne (by decide)) d d'

private lemma nearEnd (ha : Good G a) (hb : Good G b)
    (link : G.Adj (a 0) (b 0))
    (a1 : b 0≠a 1) (a19 : b 0≠a 19) (b1 : a 0≠b 1) (b19 : a 0≠b 19)
    (i j : Fin 20) (hj : j≠10) : a i ≠ b j := by
  obtain ⟨c,hc,c0,ht,m,_,hs,e⟩ := orient hb j
  have sm := hs hj
  let q : ℕ → V := fun n => match n with
    | 0 => a 0
    | n+1 => c ↑n
  have path : Path G q (m+1) := by
    constructor
    · intro n hn
      cases n with
      | zero =>
        change G.Adj (a 0) (c 0)
        rwa [c0]
      | succ k => exact (hc.path m).step k (by omega)
    · intro n hn
      cases n with
      | zero =>
        change a 0 ≠ c 1
        rcases ht with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> assumption
      | succ k => exact (hc.path m).nb k (by omega)
  rw [← e]
  exact missShort S H ha path rfl ((show q 1=b 0 from c0).symm ▸ a1)
    ((show q 1=b 0 from c0).symm ▸ a19) (by omega) (by omega) i

theorem remote (ha : Good G a) (hb : Good G b) (link : G.Adj (a 0) (b 0))
    (a1 : b 0≠a 1) (a19 : b 0≠a 19) (b1 : a 0≠b 1) (b19 : a 0≠b 19) :
    Disjoint (Set.range a) (Set.range b) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,e⟩
  have T := nearEnd S H ha hb link a1 a19 b1 b19
  by_cases q : j≠10
  · exact T i j q e.symm
  by_cases r : i≠10
  · exact nearEnd S H hb ha link.symm b1 b19 a1 a19 j i r e
  push Not at q r
  subst i
  subst j
  have b9 : G.Adj (a 10) (b 9) := e ▸ (hb.step 9).symm
  have b11 : G.Adj (a 10) (b 11) := e ▸ hb.step 10
  have a9 : G.Adj (a 10) (a 9) := (ha.step 9).symm
  have a11 : G.Adj (a 10) (a 11) := ha.step 10
  rcases three S.hd a9 a11 b9 b11 (ha.inj.ne (by decide)) (T 9 9 (by decide))
      (T 11 9 (by decide)) with h|h|h
  · exact T 9 11 (by decide) h.symm
  · exact T 11 11 (by decide) h.symm
  · exact hb.inj.ne (by decide : (11:Fin 20) ≠ 9) h

end Twenty.Ports.Run
#print axioms Twenty.Ports.Run.remote
