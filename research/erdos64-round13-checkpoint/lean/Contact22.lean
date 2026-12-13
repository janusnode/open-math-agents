import ContactLoop
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Star
variable {V : Type} {G : SimpleGraph V}
variable {A B C P Q : Ring V} {i j : Fin 22} {x y d L N p q t : ℕ}

lemma ends_distinct (a : Good G A) (gap : j=i+↑(x+d)) (sep : 0<d ∧ x+y+d<22)
    (m n : ℕ) (hm : m ≤ x) (hn : n ≤ y) : A (i+↑m) ≠ A (j+↑n) := by
  intro eq
  have e := a.inj eq
  rw [gap,add_assoc,← Nat.cast_add] at e
  have z := congrArg Fin.val (add_left_cancel e)
  rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (show m<22 by omega),
    Nat.mod_eq_of_lt (by omega)] at z
  omega

def basePos (i : Fin 22) (x : ℕ) (r : Bool) := if r then i else i+↑x

lemma Petal.first (h : Petal G A i x B) (r : Bool) :
    endPt (outA B x) (22-x) r = A (basePos i x r) := by
  cases r
  · exact h.ends.1
  · exact h.ends.2.1

lemma Petal.second (k : Petal G A j y C) (gap : j=i+↑(x+d)) (r s : Bool) :
    endPt (outB C) (22-y) s = A (basePos i x r + ↑(gapDist x y d r s)) := by
  cases r <;> cases s <;>
    simp only [endPt,basePos,gapDist,Bool.false_eq_true,if_false,if_true,Nat.cast_add,
      add_zero,k.ends.2.2.1,k.ends.2.2.2,gap] <;> congr 1 <;> abel

lemma Petal.second' (k : Petal G A j y C) (gap : j=i+↑(x+d)) (r s : Bool) :
    endPt (mirror (outB C) (22-y)) (22-y) (!s) =
      A (basePos i x r + ↑(gapDist x y d r s)) := by
  rw [← k.second gap r s]
  cases s <;> simp [endPt,mirror,atIndex,TwentyTwo.flip]

lemma Run.contact (w : Run (outA B x) (outB C) (22-x) (22-y) p q t) :
    Contact B C x y p q t true := by
  refine ⟨fun k hk => ?_,?_,?_⟩
  · convert w.together k hk using 2 <;>
      simp only [outA,outB,TwentyTwo.flip,atIndex,if_true,Nat.cast_add] <;> congr 1 <;> abel
  · convert w.lo using 2 <;>
      simp only [outA,outB,TwentyTwo.flip,atIndex,if_true,Nat.cast_add] <;> congr 1 <;> abel
  · convert w.hi using 2 <;>
      simp only [outA,outB,TwentyTwo.flip,atIndex,if_true,Nat.cast_add] <;> congr 1 <;> abel

lemma Run.contact' (w : Run (outA B x) (mirror (outB C) (22-y)) (22-x) (22-y) p q t) :
    Contact B C x y p (22-y-q-t) t false := by
  have b := w.bounds
  have id : (↑(22-y-q-t) : Fin 22) = ↑(22-y)-↑q-↑t := by
    rw [castDiff (by omega),castDiff (by omega)]
  refine ⟨fun k hk => ?_,?_,?_⟩
  · convert w.together k hk using 2 <;>
      simp only [outA,outB,mirror,TwentyTwo.flip,atIndex,Bool.false_eq_true,if_false,Nat.cast_add,id] <;>
      congr 1 <;> abel
  · convert w.lo using 2 <;>
      simp only [outA,outB,mirror,TwentyTwo.flip,atIndex,Bool.false_eq_true,if_false,Nat.cast_add,id] <;>
      congr 1 <;> abel
  · convert w.hi using 2 <;>
      simp only [outA,outB,mirror,TwentyTwo.flip,atIndex,Bool.false_eq_true,if_false,Nat.cast_add,id] <;>
      congr 1 <;> abel

theorem Petal.contact [Fintype V] [DecidableRel G.Adj]
    (h : Petal G A i x B) (k : Petal G A j y C) (hg : Girth G)
    (hd : ∀ v, G.degree v = 3) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (no32 : ¬cycleGraph 32 ⊑ G) (gap : j=i+↑(x+d)) (sep : 0<d ∧ x+y+d<22)
    (meet : ∃ v w, B v = C w) :
    ∃ p q t : ℕ, ∃ u : Bool, Possible x y d p q t u ∧ Contact B C x y p q t u := by
  have a := h.lineA hg
  have b := k.lineB hg
  have f := ends_distinct h.a gap sep
  have z := f 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have u := f x 0 le_rfl (Nat.zero_le _)
  have v := f 0 y (Nat.zero_le _) le_rfl
  have l := f x y le_rfl le_rfl
  have dst : outA B x ↑(22-x) ≠ outB C ↑(22-y) ∧ outA B x ↑(22-x) ≠ outB C 0 := by
    rw [h.ends.2.1,k.ends.2.2.1,k.ends.2.2.2]
    simpa using And.intro v z
  have src : outA B x 0 ≠ outB C 0 ∧ outA B x 0 ≠ outB C ↑(22-y) := by
    rw [h.ends.1,k.ends.2.2.1,k.ends.2.2.2]
    simpa using And.intro u l
  have di (r s : Bool) : 0<gapDist x y d r s ∧ gapDist x y d r s<22 := by
    cases r <;> cases s <;> simp [gapDist] <;> omega
  obtain ⟨p,q,t,w|w⟩ := firstRun hd a b dst src (h.inside k hg gap sep meet)
  · obtain ⟨le,ne⟩ := w.size a b hg no32
    have bd := w.bounds
    refine ⟨p,q,t,true,⟨by omega,by omega,by omega,le,ne,by omega,by omega,?_⟩,w.contact⟩
    intro r s
    have eq : bridge x y p q t true r s =
        depth (22-x) (pivot p t r) r + depth (22-y) (pivot q t r) s := by
      cases r <;> cases s <;> simp [bridge,Part,depth,pivot] <;> omega
    simp only [eq]
    exact w.test a b hg odd no32 h.a r s (h.first r) (k.second gap r s) (di r s)
  · obtain ⟨le,ne⟩ := w.size a b.backwards hg no32
    have bd := w.bounds
    refine ⟨p,22-y-q-t,t,false,⟨by omega,by omega,by omega,le,ne,by omega,by omega,?_⟩,w.contact'⟩
    intro r s
    have eq : bridge x y p (22-y-q-t) t false r s =
        depth (22-x) (pivot p t r) r + depth (22-y) (pivot q t r) (!s) := by
      cases r <;> cases s <;> simp [bridge,Part,depth,pivot] <;> omega
    simp only [eq]
    exact w.test a b.backwards hg odd no32 h.a r (!s) (h.first r) (k.second' gap r s) (di r s)
end TwentyTwo.Star
#print axioms TwentyTwo.Star.Petal.contact
