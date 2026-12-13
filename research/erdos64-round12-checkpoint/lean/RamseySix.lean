import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.Ring.Fin
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Tauto
/-!
# Six disjoint choices from twenty

The classical triangle-free Ramsey recurrence. The improvement at
nine vertices uses that an odd order graph has an even-degree vertex.
-/
open SimpleGraph Function
namespace Twenty.Twin

private def Bound (n k : ℕ) :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    n ≤ Fintype.card V →
    (∀ i j l, G.Adj i j → G.Adj i l → G.Adj j l → False) →
    ∃ f : Fin k → V, Injective f ∧ ∀ i j, i≠j → ¬G.Adj (f i) (f j)

private theorem step {n k m : ℕ} (prev : Bound n k) (hm : 0 < m)
    (enough : n+k+1 ≤ m ∨ (n+k=m ∧ Odd m ∧ Odd k)) : Bound m (k+1) := by
  classical
  intro V _ G size free
  have pick : ∃ x : V, G.degree x ≥ k+1 ∨ n ≤ Gᶜ.degree x := by
    by_contra! h
    have card : m=Fintype.card V ∧ Odd m ∧ Odd k := by
      obtain ⟨x⟩ := Fintype.card_pos_iff.mp (hm.trans_le size)
      obtain ⟨a,b⟩ := h x
      rw [G.degree_compl] at b
      rcases enough with e|⟨e,p,q⟩
      · omega
      · exact ⟨by omega,p,q⟩
    obtain ⟨r,hr⟩ := G.even_card_odd_degree_vertices
    have all : (Finset.univ.filter fun x => Odd (G.degree x))=Finset.univ := by
      apply Finset.filter_true_of_mem
      intro x _
      obtain ⟨a,b⟩ := h x
      rw [G.degree_compl] at b
      have e : G.degree x=k := by rcases enough with e|⟨e,-⟩ <;> omega
      exact e.symm ▸ card.2.2
    rw [all,Finset.card_univ,← card.1] at hr
    obtain ⟨s,hs⟩ := card.2.1
    omega
  obtain ⟨x,hx⟩ := pick
  rcases hx with high|low
  · obtain ⟨g⟩ := Embedding.nonempty_of_card_le (α:=Fin (k+1)) (β:=G.neighborSet x)
      (by rw [Fintype.card_fin,G.card_neighborSet_eq_degree];exact high)
    exact ⟨fun i => (g i).val,Subtype.val_injective.comp g.injective,
      fun i j _ => free x _ _ (g i).property (g j).property⟩
  · let s := Gᶜ.neighborSet x
    obtain ⟨g,inj,ind⟩ := prev s (G.induce s)
      (by unfold s; rw [Gᶜ.card_neighborSet_eq_degree];exact low)
      (fun _ _ _ => free _ _ _)
    have p (i) : x≠(g i).val ∧ ¬G.Adj x (g i).val :=
      (G.compl_adj _ _).mp (g i).property
    refine ⟨Fin.cons x (fun i => (g i).val),Fin.cons_injective_iff.mpr
      ⟨?_,Subtype.val_injective.comp inj⟩,?_⟩
    · rintro ⟨i,e⟩
      exact (p i).1 e.symm
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
      · exact (hij rfl).elim
      · exact (p _).2
      · exact fun e => (p _).2 e.symm
      · exact ind _ _ (fun e => hij (congrArg Fin.succ e))

theorem six (R : Fin 20 → Fin 20 → Prop) (sym : ∀ i j, R i j → R j i)
    (free : ∀ i j k, i≠j → i≠k → j≠k → R i j → R i k → R j k → False) :
    ∃ f : Fin 6 → Fin 20, Injective f ∧ ∀ i j, i≠j → ¬R (f i) (f j) := by
  have b1 : Bound 1 1 := by
    intro V _ G h _
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp h
    exact ⟨fun _ => x,fun i j _ => Subsingleton.elim i j,
      fun i j ne => (ne (Subsingleton.elim i j)).elim⟩
  have b2 : Bound 3 2 := step b1 (by decide) (.inl (by decide))
  have b3 : Bound 6 3 := step b2 (by decide) (.inl (by decide))
  have b4 : Bound 9 4 := step b3 (by decide) (.inr ⟨rfl,⟨4,rfl⟩,⟨1,rfl⟩⟩)
  have b5 : Bound 14 5 := step b4 (by decide) (.inl (by decide))
  have b6 : Bound 20 6 := step b5 (by decide) (.inl (by decide))
  let G : SimpleGraph (Fin 20) := {
    Adj := fun i j => i≠j ∧ R i j
    symm := ⟨fun i j h => ⟨h.1.symm,sym i j h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  obtain ⟨f,inj,ind⟩ := b6 _ G (by simp)
    (fun i j k a b c => free i j k a.1 b.1 c.1 a.2 b.2 c.2)
  exact ⟨f,inj,fun i j ne h => ind i j ne ⟨inj.ne ne,h⟩⟩

end Twenty.Twin
#print axioms Twenty.Twin.six
