import Sparse22
import Contact22
/-!
At the two opposite ends of a pair of meeting exterior arcs we get
paths whose lengths add up to at most 36. Each path closes along
seven edges of the original cycle. A length of 15 violates uniqueness,
a length of 17 creates a 32-cycle, and parity excludes 16 and 18.
-/
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Star
variable {V : Type} {G : SimpleGraph V}
variable {A B C P Q : Ring V} {i j : Fin 22} {p q t d : ℕ}

private lemma sevenPath (S : Sparse G) (a : Good G A) (T : Trail G)
    (f : T.front=A 0) (g : T.back=A 7)
    (o : T.next ∉ Set.range A) (e : T.prev ∉ Set.range A) :
    16 ≤ T.n := by
  by_contra! bad
  have ne (x : Fin 22) : T.v 1 ≠ A x := fun h => o ⟨_,h.symm⟩
  have n := T.big
  exact S.distinct a T.path f (ne 1) (ne 21) (m:=7) (by decide) n (by omega)
    (fun h => e ⟨_,h⟩) g.symm

private lemma sevenRun (S : Sparse G) (a : Good G A)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (no : ¬cycleGraph 32 ⊑ G)
    (w : Run P Q 18 18 p q t) (h : OuterArc G A P 18) (k : OuterArc G A Q 18)
    (r s : Bool) (f : endPt P 18 r=A i) (g : endPt Q 18 s=A (i+↑d))
    (dist : d=7 ∨ d=15) :
    19 ≤ depth 18 (pivot p t r) r + depth 18 (pivot q t r) s := by
  have z := w.bounds
  obtain ⟨R,nR,fR,oR,pR,bR⟩ := h.into (pivot p t r) (by unfold pivot;split <;> omega) r
  obtain ⟨T,nT,bT,pT,oT,fT⟩ := k.fromPt (pivot q t r) (by unfold pivot;split <;> omega) s
  obtain ⟨eq,ne⟩ := w.corner h r s
  have st : R.Fits T := ⟨by rw [bR,fT,eq],by rw [pR,oT];exact ne⟩
  obtain ⟨U,nU,fU,oU,pU,bU⟩ := R.join T st
  have first := fU.trans (fR.trans f)
  have last := bU.trans (bT.trans g)
  have all := w.test h k S.hg odd no a r s f g (by omega)
  have lo : 16 ≤ U.n := by
    rcases dist with rfl|rfl
    · apply sevenPath S (a.atIndex i) U
      · simpa [atIndex] using first
      · simpa [atIndex,add_comm] using last
      · rw [oU]
        exact fun ⟨_,hh⟩ => oR ⟨_,hh⟩
      · rw [pU]
        exact fun ⟨_,hh⟩ => pT ⟨_,hh⟩
    apply sevenPath S (a.atIndex i).flip U
    · simpa [atIndex,TwentyTwo.flip] using first
    · rw [last]
      change A (i+15)=A (-7+i)
      rw [add_comm,show (-7:Fin 22)=15 by decide]
    · rw [oU]
      exact fun ⟨_,hh⟩ => oR ⟨_,hh⟩
    · rw [pU]
      exact fun ⟨_,hh⟩ => pT ⟨_,hh⟩
  rw [nU,nR,nT] at lo
  unfold valid at all
  rcases dist with rfl|rfl <;> omega

theorem Petal.seven [Fintype V] [DecidableRel G.Adj] (h : Petal G A i 4 B)
    (k : Petal G A j 4 C) (S : Sparse G) (hd : ∀ x, G.degree x=3)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (no32 : ¬cycleGraph 32 ⊑ G)
    (gap : j=i+11) : ∀ v w, B v ≠ C w := by
  intro v w meet
  have hg := S.hg
  have a := h.lineA hg
  have b := k.lineB hg
  have sep : 0<(7:ℕ) ∧ 4+4+7<(22:ℕ) := by decide
  have g : j=i+↑((4:ℕ)+7) := gap
  have f := ends_distinct h.a g sep
  have z := f 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have u := f 4 0 le_rfl (Nat.zero_le _)
  have y := f 0 4 (Nat.zero_le _) le_rfl
  have l := f 4 4 le_rfl le_rfl
  have dst : outA B 4 ↑(22-4:ℕ) ≠ outB C ↑(22-4:ℕ) ∧ outA B 4 ↑(22-4:ℕ) ≠ outB C 0 := by
    rw [h.ends.2.1,k.ends.2.2.1,k.ends.2.2.2]
    simpa using And.intro y z
  have src : outA B 4 0 ≠ outB C 0 ∧ outA B 4 0 ≠ outB C ↑(22-4:ℕ) := by
    rw [h.ends.1,k.ends.2.2.1,k.ends.2.2.2]
    simpa using And.intro u l
  obtain ⟨p,q,t,c|c⟩ := firstRun hd a b dst src (h.inside k hg g sep ⟨_,_,meet⟩)
  · have r := sevenRun S h.a odd no32 c a b false false (h.first false)
      (k.second g false false) (.inl rfl)
    have s := sevenRun S h.a odd no32 c a b true true (h.first true)
      (k.second g true true) (.inr rfl)
    have bd := c.bounds
    simp [depth,pivot] at r s
    omega
  have r := sevenRun S h.a odd no32 c a b.backwards false true (h.first false)
    (k.second' g false false) (.inl rfl)
  have s := sevenRun S h.a odd no32 c a b.backwards true false (h.first true)
    (k.second' g true true) (.inr rfl)
  have bd := c.bounds
  simp [depth,pivot] at r s
  omega
end TwentyTwo.Star
#print axioms TwentyTwo.Star.Petal.seven
