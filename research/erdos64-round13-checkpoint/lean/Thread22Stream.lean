import Thread22Step
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace TwentyTwo.Thread
open Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b : Ring V} {p : Word}

structure Choice where
  main : Word
  alt : Word

def Choice.accept (c : Choice) (a : Word) := a=c.main ∨ a=c.alt
def Choice.room (c : Choice) :=
  (c.main != c.alt) || (!c.main.testBit 0 && (c.main.testBit 21 || c.main.testBit 1))

structure Schedule (G : SimpleGraph V) (M : V → V) (T : ℕ → Choice) (avoid : Bool) : Prop where
  live : ∀ i w, (T i).accept w → Live G M w
  bound : ∀ i w, (T i).accept w → w < 2^22
  middle : ∀ i, (T i).main.testBit 1=(T i).alt.testBit 1
  flexible : avoid → ∀ i, (T i).room
  follows : ∀ i a b, (T i).accept a → (T (i+1)).accept b → Thread.follows a b

lemma equal_word {q : Word} (h : Glyph M a p) (k : Glyph M a q)
    (hp : p < 2^22) (hq : q < 2^22) : p=q := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<22
  · exact h.unique k ⟨i,l⟩
  have z : (2:ℕ)^22 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (hp.trans_le z),Nat.testBit_lt_two_pow (hq.trans_le z)]

variable {T : ℕ → Choice} {avoid : Bool} {i : ℕ}

structure Card (G : SimpleGraph V) (M : V → V) (c : Choice) where
  a : Ring V
  w : Word
  good : Good G a
  glyph : Glyph M a w
  valid : c.accept w

structure Stream (G : SimpleGraph V) (M : V → V) (T : ℕ → Choice) (avoid : Bool)
    (f : ℕ → Ring V) (w : ℕ → Word) : Prop where
  good : ∀ i, Good G (f i)
  glyph : ∀ i, Glyph M (f i) (w i)
  allowed : ∀ i, (T i).accept (w i)
  step : ∀ i, Step (f i) (f (i+1))
  apart : avoid → ∀ i, ¬ Antipodal (f i) (f (i+9))

namespace Schedule
variable [Fintype V] [DecidableRel G.Adj] (S : Setting G M) (H : Schedule G M T avoid)
include S H

lemma another (a : Card G M (T i)) (b : Card G M (T (i+1))) (hb : b.w=(T (i+1)).main)
    (s : Step a.a b.a) (h : avoid) :
    ∃ c : Card G M (T (i+1)), Step a.a c.a ∧ c.a≠b.a := by
  have room := H.flexible h (i+1)
  simp only [Choice.room,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at room
  rcases room with alt|⟨n,u⟩
  · have val : (T (i+1)).accept (T (i+1)).alt := Or.inr rfl
    obtain ⟨c,g,m,d⟩ := put_next S a.good a.glyph (H.live _ _ val)
      (H.follows i _ _ a.valid val)
    refine ⟨⟨c,_,g,m,val⟩,d,?_⟩
    change c ≠ b.a
    rintro rfl
    exact alt (hb.symm.trans (equal_word b.glyph m (H.bound _ _ b.valid) (H.bound _ _ val)))
  have n0 : ¬ Mark M b.a 0 := by
    rw [b.glyph 0,hb]
    exact Bool.eq_false_iff.mp n
  have side : Mark M b.a 21 ∨ Mark M b.a 1 := by
    rw [b.glyph 21,b.glyph 1,hb]
    exact u
  obtain ⟨t,x,y,z⟩ := tweak S b.good side
  exact ⟨⟨_,_,b.good.map t,b.glyph.map S t,b.valid⟩,follow_N S a.glyph (b.glyph.map S t)
    (H.follows i _ _ a.valid b.valid) ((match_map S t 0).not.mpr n0)
    (x.trans s.beginning.1) (y.trans s.beginning.2),z⟩

lemma extend (i : ℕ) (a : Card G M (T i)) (target : Ring V) :
    ∃ b : Card G M (T (i+1)), Step a.a b.a ∧ (avoid → ¬ Antipodal target b.a) := by
  have val : (T (i+1)).accept (T (i+1)).main := Or.inl rfl
  obtain ⟨b,g,m,d⟩ := put_next S a.good a.glyph (H.live _ _ val)
    (H.follows i _ _ a.valid val)
  let r : Card G M (T (i+1)) := ⟨b,_,g,m,val⟩
  by_cases z : avoid → ¬ Antipodal target b
  · exact ⟨r,d,z⟩
  push Not at z
  obtain ⟨c,gc,ne⟩ := H.another S a r rfl d z.1
  exact ⟨c,gc,fun _ eq => ne (Step.unique S.hg c.good r.good gc d eq z.2)⟩

lemma build : ∃ f w, Stream G M T avoid f w := by
  obtain ⟨a,g,k⟩ := H.live 0 (T 0).main (Or.inl rfl)
  choose move spec using H.extend S
  let rule : (n : ℕ) → ((i : ℕ) → i<n → Card G M (T i)) → Card G M (T n)
    | 0,_ => ⟨a,_,g,k,Or.inl rfl⟩
    | j+1,r => move j (r j (by omega)) (r (j-8) (by omega)).a
  let F (n : ℕ) : Card G M (T n) := Nat.strongRecOn (motive:=fun j => Card G M (T j)) n rule
  have nxt (j : ℕ) : F (j+1)=move j (F j) (F (j-8)).a := by
    unfold F
    rw [Nat.strongRecOn_eq]
  refine ⟨fun i => (F i).a,fun i => (F i).w,fun i => (F i).good,fun i => (F i).glyph,
    fun i => (F i).valid,?_,?_⟩
  · intro j
    rw [nxt]
    exact (spec _ _ _).1
  · intro u j
    rw [show j+9=j+8+1 from rfl,nxt,Nat.add_sub_cancel]
    exact (spec _ _ _).2 u

end Schedule
end TwentyTwo.Thread
