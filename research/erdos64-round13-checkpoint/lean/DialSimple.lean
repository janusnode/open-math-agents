import DialCheck
/-!
# Moving a simplicity certificate between frames

We work in a putative counterexample containing a designated closed
22-letter instruction. A certificate first shows that a longer word,
whenever closed, visits each projected vertex only once. The property
is unchanged by rotating the word or changing the initial phase.
-/
open SimpleGraph Function
namespace TwentyTwo.Dial

structure Arena (d : Mode) (u : Word) where
  V : Type
  F : Type
  G : SimpleGraph V
  π : F → V
  R : Op F
  T : Op F
  H : Phase → Op F
  x : F
  S : Frame G d π R T H
  hg : Girth G
  odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G
  no32 : ¬cycleGraph 32 ⊑ G
  no64 : ¬cycleGraph 64 ⊑ G
  no128 : ¬cycleGraph 128 ⊑ G
  start : Closed R T H u

variable {d : Mode} {u w v : Word}

def Denied (d : Mode) (u : Word) := Arena d u → False
def Stable (d : Mode) (u w : Word) :=
  ∀ A : Arena d u, Closed A.R A.T A.H w → ∀ x, (see A.π A.R A.T x w.w).Nodup

theorem Stable.cert {count : ℕ} (a : Verified d u w count 0 w.w.length)
    (s : 2 ≤ w.w.length)
    (b : w.w.length ≤ 64 ∧ w.w.length ≤ 43+4*count ∨ w.w.length=64 ∧ count=5) :
    Stable d u w := by
  intro A hc x
  have : NeZero w.w.length := ⟨by omega⟩
  rw [see_eq,List.nodup_ofFn]
  exact A.S.certify x A.hg A.odd A.no32 hc rfl s
    (A.S.tests A.x A.hg A.no32 A.start a b)

theorem Stable.mirror_back (h : Phase) (a : Stable d u (mirror d w h)) : Stable d u w := by
  intro A hc x
  have t := a A (A.S.mirror_ok hc h) (x ⬝ᵣ A.H h)
  unfold mirror at t
  rw [← A.S.see_mask,← act_mul,A.S.self,act_one] at t
  exact t

open Fin.NatCast in
theorem Stable.rot_back (j : ℕ) (hj : j < w.w.length)
    (a : Stable d u (rot d w j)) : Stable d u w := by
  intro A hc x
  have : NeZero w.w.length := ⟨by omega⟩
  let i : Fin w.w.length := ⟨j,hj⟩
  let y := x ⬝ᵣ draw A.R A.T (w.w.take j)
  have t := a A (A.S.rot_ok hc j) y
  rw [see_eq,List.nodup_ofFn] at t ⊢
  have ht (p : Fin w.w.length) :
      trace A.π A.R A.T y (rot d w j).w ((p-i).cast (rot_len d w j).symm).val =
      trace A.π A.R A.T x w.w p.val := by
    change trace A.π A.R A.T y (rot d w j).w (p-i).val = _
    simpa using A.S.along hc x rfl i (p-i).val (p-i).isLt.le
  intro p q e
  have k := t ((ht p).trans (e.trans (ht q).symm))
  have kk := congrArg Fin.val k
  have z : p-i=q-i := Fin.ext kk
  exact sub_left_injective z

theorem Stable.short (s : 2 ≤ w.w.length) (b : w.w.length < 44) :
    Stable d u w := by
  intro A hc x
  have : NeZero w.w.length := ⟨by omega⟩
  rw [see_eq,List.nodup_ofFn]
  obtain ⟨p,q⟩ := A.S.ring x hc rfl s
  apply shortRing A.hg _ p q
  intro i j h
  rw [show i-j= -(j-i) by abel,Fin.val_neg,if_neg (sub_ne_zero.mpr h.symm)]
  omega

theorem Arena.finish (A : Arena d u) (hc : Closed A.R A.T A.H w)
    (simple : (see A.π A.R A.T A.x w.w).Nodup)
    (s : w.w.length=64 ∨ w.w.length=128) : False := by
  have : NeZero w.w.length := ⟨by omega⟩
  rw [see_eq,List.nodup_ofFn] at simple
  have h := makeCycle _ simple (A.S.ring A.x hc rfl (by omega)).1
  rcases s with e|e
  · rw [e] at h
    exact A.no64 h
  · rw [e] at h
    exact A.no128 h

theorem deny_short {n q : ℕ} (s : Bad (fight d u u n u q)) : Denied d u :=
  fun A => A.S.reject A.x A.hg A.no32 (A.S.fight_ok A.start A.start A.start _ _) s

theorem deny_mid {n q : ℕ} (s : w.w.length=64) (a : Stable d u w)
    (e : fight d u u n u q=w) : Denied d u := by
  intro A
  have hc := A.S.fight_ok A.start A.start A.start n q
  rw [e] at hc
  exact A.finish hc (a A hc _) (Or.inl s)

end TwentyTwo.Dial
#print axioms TwentyTwo.Dial.deny_mid
