import Thread22Stream
import Thread22TraceMark
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace TwentyTwo.Thread
open Ports.Run
open Zig (Meets evenDir)
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {T : ℕ → Choice} {avoid : Bool} {f : ℕ → Ring V} {w : ℕ → Word}
variable {m : ℕ} {a b : Ring V}

structure Return (G : SimpleGraph V) (M : V → V) (T : ℕ → Choice) (avoid : Bool)
    (f : ℕ → Ring V) (w : ℕ → Word) (m : ℕ) : Prop extends Stream G M T avoid f w where
  pos : 1 ≤ m
  hit : Meets (f (m+1)) (f 0)
  far : ∀ i j, i+2 ≤ j → j ≤ i+m → ¬ Meets (f i) (f j)

lemma Stream.first [Fintype V] (h : Stream G M T avoid f w) :
    ∃ i m, Return G M (fun j => T (i+j)) avoid (fun j => f (i+j)) (fun j => w (i+j)) m := by
  let D (n : ℕ) := 2 ≤ n ∧ ∃ i, Meets (f i) (f (i+n))
  have hp : ∃ n, D n := by
    have ne := not_injective_infinite_finite (fun i : ℕ => f (2*i) 0)
    unfold Injective at ne
    push Not at ne
    obtain ⟨i,j,he,hij⟩ := ne
    have aux : ∀ s t : ℕ, s < t → f (2*s) 0 = f (2*t) 0 → ∃ n, D n := by
      intro s t _ e
      refine ⟨2*t-2*s,by omega,2*s,_,⟨0,rfl⟩,0,?_⟩
      rw [show 2*s + (2*t-2*s) = 2*t by omega,e]
    rcases hij.lt_or_gt with e|e
    · exact aux i j e he
    · exact aux j i e he.symm
  obtain ⟨h2,i,x,hx,hx'⟩ := Nat.find_spec hp
  refine ⟨i,Nat.find hp-1,⟨fun j => h.good (i+j),fun j => h.glyph (i+j),
    fun j => h.allowed (i+j),fun j => h.step (i+j),fun u j => h.apart u (i+j)⟩,
    by omega,⟨x,?_,hx⟩,?_⟩
  · rwa [show Nat.find hp - 1 + 1 = Nat.find hp by omega]
  · rintro j k hj hk ⟨y,hy,hy'⟩
    apply Nat.find_min hp (m := k-j) (by omega)
    refine ⟨by omega,i+j,y,hy,?_⟩
    rw [show i+j+(k-j) = i+k by omega]
    exact hy'

def turned (i : ℕ) (a : Ring V) := if i%2=0 then a else rev a
def left (f : ℕ → Ring V) := atIndex (f 0) 2
def right (f : ℕ → Ring V) (m : ℕ) := turned (m+1) (f (m+1))
def frame (f : ℕ → Ring V) (C : Corner) (i : ℕ) :=
  if i=0 then atIndex (left f) ↑C.x else turned i (f i)

lemma rev_range (a : Ring V) : Set.range (rev a)=Set.range a := by
  have h : rev a=flip (atIndex a 1) := by funext i;simp [rev,flip,atIndex,sub_eq_neg_add]
  rw [h,ZigRoute.flip_range,ZigRoute.rot_range]

lemma right_range (f : ℕ → Ring V) (m : ℕ) : Set.range (right f m) = Set.range (f (m+1)) := by
  unfold right turned
  split
  · rfl
  · exact rev_range _

lemma frame_range (f : ℕ → Ring V) (C : Corner) (i : ℕ) :
    Set.range (frame f C i) = Set.range (f i) := by
  by_cases e : i=0
  · simp [frame,e,left,ZigRoute.rot_range]
  simp only [frame,if_neg e,turned]
  split
  · rfl
  · exact rev_range _

lemma Step.rotate (h : Step a b) (i : ℕ) :
    Direct (atIndex (turned i a) (if evenDir true i then 2 else 20)) (turned (i+1) b) 1 := by
  by_cases e : i%2=0
  · simpa [turned,evenDir,e,show ¬(i+1)%2=0 by omega] using (show Direct _ _ _ from h)
  simp [turned,evenDir,e,show (i+1)%2=0 by omega]
  refine ⟨le_rfl,by decide,?_,h.right,h.left⟩
  intro j hj
  interval_cases j
  · exact h.beginning.1.symm
  · exact h.beginning.2.symm

lemma right_code {p : Word} [Fintype V] [DecidableRel G.Adj] (S : Setting G M)
    (h : Glyph M a p) (n : ℕ) : Glyph M (turned (n+1) a) (rightCode n p) := by
  unfold turned rightCode
  split_ifs <;> first | exact h | exact h.rev S | omega

namespace Return
variable (R : Return G M T avoid f w m)
include R

lemma left_good : Good G (left f) := (R.good 0).atIndex 2
lemma right_good : Good G (right f m) := by
  unfold right turned
  split
  · exact R.good _
  · exact (R.good _).rev

lemma outside (hg : Girth G) {u : V} (h0 : u ∈ Set.range (f 0))
    (hlast : u ∈ Set.range (f (m+1))) :
    u ∉ Set.range (f 1) ∧ u ∉ Set.range (f m) := by
  by_cases e : m=1
  · subst m
    suffices t : u ∉ Set.range (f 1) from ⟨t,t⟩
    obtain ⟨i,hi⟩ := h0
    obtain ⟨j,hj⟩ := hlast
    rintro ⟨k,hk⟩
    have a := ((R.step 0).only hg (R.good 0) (R.good 1) (hi.trans hk.symm)).2
    have b := ((R.step 1).only hg (R.good 1) (R.good 2) (hk.trans hj.symm)).1
    exact (by decide : ∀ j : Pos, (j=0 ∨ j=1) → (j=2 ∨ j=3) → False) k a b
  have := R.pos
  exact ⟨fun u1 => R.far 1 (m+1) (by omega) (by omega) ⟨u,u1,hlast⟩,
    fun um => R.far 0 m (by omega) (by omega) ⟨u,h0,um⟩⟩

lemma closure [Fintype V] [DecidableRel G.Adj] (S : Setting G M) :
    ∃ C, C.okay ∧ Closing (left f) (right f m) C := by
  apply pick_closing S R.left_good R.right_good
  · rw [right_range]
    exact ⟨fun h => (R.outside S.hg ⟨2,rfl⟩ h).1 ⟨1,(R.step 0).beginning.2⟩,
      fun h => (R.outside S.hg ⟨3,rfl⟩ h).1 ⟨0,(R.step 0).beginning.1⟩⟩
  · unfold left
    rw [ZigRoute.rot_range]
    have h : f (m+1) 0 ∉ Set.range (f 0) := fun t =>
      (R.outside S.hg t ⟨0,rfl⟩).2 ⟨3,(R.step m).beginning.1.symm⟩
    have k : f (m+1) 1 ∉ Set.range (f 0) := fun t =>
      (R.outside S.hg t ⟨1,rfl⟩).2 ⟨2,(R.step m).beginning.2.symm⟩
    unfold right turned
    split
    · exact ⟨h,k⟩
    · exact ⟨k,h⟩
  · unfold Meets left
    rw [right_range,ZigRoute.rot_range]
    exact R.hit

lemma not_anti {C : Corner} (h : Closing (left f) (right f m) C) (u : avoid) :
    ¬ C.antipode m := by
  intro anti
  simp only [Corner.antipode,Bool.and_eq_true,beq_iff_eq] at anti
  rcases C with ⟨x,y,t,v⟩
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := anti
  exact R.apart u 0 ⟨h.eq 0 (by decide),h.eq 1 (by decide)⟩

end Return
end TwentyTwo.Thread
