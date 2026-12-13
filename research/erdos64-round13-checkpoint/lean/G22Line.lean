import G22Geometry
import G22Tree
import TwentyTwoHover
/-!
# Oriented labels on a shortest cycle

Rotating, reversing, or consistently renaming the directed labels
preserves admissibility. The six-edge overlap obstruction can be
applied after any such change of base and orientation.
-/

namespace TwentyTwo.Labels
open SimpleGraph Function Finset
open Fin.NatCast

variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V}
variable {l m : Line} {a b : Ring V}

def letters (l : Line) : Word :=
  [l 0,l 1,l 2,l 3,l 4,l 5,l 6,l 7,l 8,l 9,l 10,l 11,l 12,l 13,l 14,l 15,l 16,l 17,l 18,l 19,l 20,l 21]

lemma follows_face (hl : ∀ i, f (l i) (a i) = a (i+1)) :
    follow f (letters l) (a 0) = a 0 := by
  simp only [letters,follow]
  rw [show f (l 0) (a 0) = a 1 from hl 0,show f (l 1) (a 1) = a 2 from hl 1,
      show f (l 2) (a 2) = a 3 from hl 2,show f (l 3) (a 3) = a 4 from hl 3,
      show f (l 4) (a 4) = a 5 from hl 4,show f (l 5) (a 5) = a 6 from hl 5,
      show f (l 6) (a 6) = a 7 from hl 6,show f (l 7) (a 7) = a 8 from hl 7,
      show f (l 8) (a 8) = a 9 from hl 8,show f (l 9) (a 9) = a 10 from hl 9,
      show f (l 10) (a 10) = a 11 from hl 10,show f (l 11) (a 11) = a 12 from hl 11,
      show f (l 12) (a 12) = a 13 from hl 12,show f (l 13) (a 13) = a 14 from hl 13,
      show f (l 14) (a 14) = a 15 from hl 14,show f (l 15) (a 15) = a 16 from hl 15,
      show f (l 16) (a 16) = a 17 from hl 16,show f (l 17) (a 17) = a 18 from hl 17,
      show f (l 18) (a 18) = a 19 from hl 18,show f (l 19) (a 19) = a 20 from hl 19,
      show f (l 20) (a 20) = a 21 from hl 20,show f (l 21) (a 21) = a 0 from hl 21]

lemma admissible (hn : ∀ i, back d (l i) ≠ l (i+1)) : cyclic d (letters l) = true := by
  simp only [cyclic,letters,List.take_succ_cons,List.take_zero,List.cons_append,
    List.nil_append,straight,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,hn 18,hn 19,hn 20,hn 21,True.intro⟩

structure Face (G : SimpleGraph V) (d : Bool) (f : Letter → V → V)
    (a : Ring V) (l : Line) : Prop where
  U : Uniform G d f
  good : Good G a
  step : ∀ i, f (l i) (a i) = a (i+1)

lemma Face.forward (A : Face G d f a l) (i : Index) : back d (l i) ≠ l (i+1) := by
  intro he
  have hh := A.U.inv (l i) (a i)
  rw [he,A.step,A.step] at hh
  exact (show ∀ j : Fin 22, j+1+1 ≠ j by decide) i (A.good.inj hh)

lemma Face.rebase (A : Face G d f a l) (z : ℕ) :
    ∃ b, Face G d f b (orient d l z) := by
  let t : Index := z
  by_cases h : z < 22
  · let c := fun i => a (t+i)
    have s (i : Index) : f (orient d l z i) (c i) = c (i+1) := by
      simp only [orient,slot,if_pos h,c,t,← add_assoc,A.step]
    exact ⟨c,A.U,⟨A.good.inj.comp (add_right_injective t),fun i => (s i) ▸ A.U.adj _ _⟩,s⟩
  · let c := fun i => a (t+1-i)
    have s (i : Index) : f (orient d l z i) (c i) = c (i+1) := by
      simp only [orient,slot,if_neg h,c]
      change f (back d (l (t-i))) _ = _
      rw [show t+1-i=t-i+1 by abel, show t+1-(i+1)=t-i by abel,← A.step,A.U.inv]
    have inj : Injective c := by
      intro i j e
      exact sub_right_injective (A.good.inj e)
    exact ⟨c,A.U,⟨inj,fun i => (s i) ▸ A.U.adj _ _⟩,s⟩

lemma Face.no_conflict (A : Face G d f a l) (B : Face G d f b m)
    (hg : Girth G) (h32 : ¬ cycleGraph 32 ⊑ G) : ¬ conflict l m := by
  rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  obtain ⟨g,e1,comm⟩ := A.U.trans (a 1) (b 1)
  have ga : Good G (fun i => g (a i)) :=
    ⟨g.injective.comp A.good.inj, fun i => g.map_rel_iff.mpr (A.good.step i)⟩
  have e2 : g (a 2) = b 2 := by
    rw [show a 2 = f (l 1) (a 1) from (A.step 1).symm,comm,h1,e1]
    exact B.step 1
  have e3 : g (a 3) = b 3 := by
    rw [show a 3 = f (l 2) (a 2) from (A.step 2).symm,comm,h2,e2]
    exact B.step 2
  have e4 : g (a 4) = b 4 := by
    rw [show a 4 = f (l 3) (a 3) from (A.step 3).symm,comm,h3,e3]
    exact B.step 3
  have e5 : g (a 5) = b 5 := by
    rw [show a 5 = f (l 4) (a 4) from (A.step 4).symm,comm,h4,e4]
    exact B.step 4
  have e6 : g (a 6) = b 6 := by
    rw [show a 6 = f (l 5) (a 5) from (A.step 5).symm,comm,h5,e5]
    exact B.step 5
  have e7 : g (a 7) = b 7 := by
    rw [show a 7 = f (l 6) (a 6) from (A.step 6).symm,comm,h6,e6]
    exact B.step 6
  rcases ga.shift.hover B.good.shift hg h32 e1 e2 e3 e4 e5 e6 e7 with e8|e0
  · apply h7
    apply B.U.inj (b 7)
    have h := congrArg g (A.step 7)
    rw [comm,e7] at h
    exact h.trans (e8.trans (B.step 7).symm)
  · apply h0
    have he : back d (l 0) = back d (m 0) := by
      apply B.U.inj (b 1)
      have x := A.U.inv (l 0) (a 0)
      have y := B.U.inv (m 0) (b 0)
      rw [A.step] at x
      rw [B.step] at y
      have xx := congrArg g x
      rw [comm,zero_add,e1] at xx
      exact xx.trans (e0.trans y.symm)
    simpa only [back_back] using congrArg (back d) he

/-- All relabellings obtained by choosing a starting point, direction and names. -/
inductive Orbit (d : Bool) (base : Line) : Line → Prop where
  | start : Orbit d base base
  | move {v} : Orbit d base v → ∀ (z : ℕ) (r : Fin 6),
      Orbit d base (fun i => perm d r (orient d v z i))

def Candidate (G : SimpleGraph V) (d : Bool) (base l : Line) :=
  Orbit d base l ∧ ∃ f a, Face G d f a l

lemma Candidate.move {base : Line} (A : Candidate G d base l) (z : ℕ) (r : Fin 6) :
    Candidate G d base (fun i => perm d r (orient d l z i)) := by
  obtain ⟨np,f,a,F⟩ := A
  obtain ⟨b,B⟩ := F.rebase z
  obtain ⟨t,ht⟩ : ∃ t, ∀ i, perm d t (perm d r i) = i :=
    (by decide : ∀ (s : Bool) (u : Fin 6), ∃ v, ∀ i, perm s v (perm s u i)=i) d r
  exact ⟨np.move z r,_,b,B.U.rename t,B.good,fun i => by simp only [ht,B.step]⟩

end TwentyTwo.Labels
