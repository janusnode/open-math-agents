import DuoCompat22

open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Double

variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V}
  {f : Ring V → Bool} {k : Bool} {w v : W} {x y z : ℕ}

def Hit (w v : W) (x : ℕ) : Prop :=
  2 ≤ x ∧ x ≤ 11 ∧ w 21≠v 21 ∧ w (↑(x-2))≠v (↑(x-2)) ∧
    ((List.range (x-2)).all (fun j => w ↑j == v ↑j)) = true

instance (w v : W) (x : ℕ) : Decidable (Hit w v x) := by unfold Hit; infer_instance
lemma Hit.size (h : Hit w v x) : 0<x ∧ x ≤ 11 := ⟨lt_of_lt_of_le (by decide) h.1,h.2.1⟩

variable [Fintype V] [DecidableRel G.Adj]
lemma Scene.realize (S : Scene G f k) (ga : Good G a) (i : ℕ) :
    ∃ b, Good G b ∧ bits f b = turn k (bits f a) i := by
  unfold turn
  split
  · exact ⟨_,ga.atIndex _,bits_rot _ _ _⟩
  · exact ⟨_,ga.flip.atIndex _,by rw [bits_rot,S.color.flipped ga]⟩

lemma Scene.hubPath (S : Scene G f k) (ga : Good G a) (gb : Good G b)
    (h : Hit (bits f a) (bits f b) x) :
    ∃ c, Hub G a c x ∧ bits f c = bits f b ∧ ∀ n : ℕ, n ≤ x → a ↑n=c ↑n := by
  obtain ⟨g,e0,e1,e2⟩ := S.duo b a gb ga
  let c := g ∘ b
  have gc : Good G c := gb.map g
  have eq : bits f c = bits f b := S.color.mapped b g
  rw [← eq] at h
  obtain ⟨lo,_,pre,post,body⟩ := h
  have ext := S.color.extendsAt ga gc (SimpleGraph.Iso.refl)
  have fwd (n : ℕ) (hn : n ≤ x) : a ↑n=c ↑n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < 3
      · interval_cases n
        · exact e0.symm
        · exact e1.symm
        · exact e2.symm
      have vert (j : ℕ) (hj : j < 3) : a (↑j+↑(n-3))=c (↑j+↑(n-3)) := by
        rw [← Nat.cast_add]
        exact ih _ (by omega) (by omega)
      have hh := beq_iff_eq.mp (List.all_eq_true.mp body (n-3) (List.mem_range.mpr (by omega)))
      have E := (ext ↑(n-3) (ih _ (by omega) (by omega)) (vert 1 (by decide)) (vert 2 (by decide))).mp hh
      have e : (3:I)+↑(n-3) = ↑n := by
        rw [show (3:I)=(↑(3:ℕ):I) by decide,← Nat.cast_add,Nat.add_sub_of_le (by omega)]
      rw [e] at E
      exact E
  refine ⟨c,⟨ga,gc,e0.symm,fwd x le_rfl,?_,?_⟩,eq,fwd⟩
  · exact fun e => pre ((S.color.prior ga gc e0.symm e1.symm e2.symm).mpr e)
  · have vert (j : ℕ) (hj : j ≤ 2) : a (↑j+↑(x-2))=c (↑j+↑(x-2)) := by
      rw [← Nat.cast_add]
      exact fwd _ (by omega)
    intro e
    apply post
    apply (ext ↑(x-2) (fwd _ (by omega)) (vert 1 (by decide)) (vert 2 (by decide))).mpr
    rw [show (3:I)+↑(x-2)=↑x+1 by
      rw [show (3:I)=(↑(3:ℕ):I) by decide,← Nat.cast_add,show 3+(x-2)=x+1 by omega]
      simp]
    exact e

lemma Scene.hub (S : Scene G f k) (ga : Good G a) (gb : Good G b)
    (h : Hit (bits f a) (bits f b) x) :
    ∃ c, Hub G a c x ∧ bits f c = bits f b := by
  obtain ⟨c,hc,e,_⟩ := S.hubPath ga gb h
  exact ⟨c,hc,e⟩

end TwentyTwo.Double
