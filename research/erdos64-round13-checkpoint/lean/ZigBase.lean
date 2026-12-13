import M22Port
import M22Chain
/-!
# An alternating 22-cycle as eleven matching slots

Slot i comprises the two vertices at positions 2i and 2i+1. Contacts
record an aligned interval consisting of m slots. The final edge of
one slot and the first edge of the next are separated by a single
nonmatching edge.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Zig
open Ports ZigRoute
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a b c : Ring V}

def Meets (a b : Ring V) := ∃ x, x ∈ Set.range a ∧ x ∈ Set.range b

def Alternates (G : SimpleGraph V) (M : V → V) :=
  ∀ c, Good G c → ∀ i, c (i+1)=M (c i) ↔ c (i+2) ≠ M (c (i+1))

/-- At each matching edge on a shortest cycle, another shortest cycle
uses both of the remaining incident edges. -/
def Crosses (G : SimpleGraph V) (M : V → V) :=
  ∀ a : Ring V, Good G a → a 1 = M (a 0) →
    ∃ b : Ring V, Good G b ∧ b 0=a 0 ∧ b 1=a 1 ∧ a 21 ≠ b 21 ∧ a 2 ≠ b 2

structure Rules (G : SimpleGraph V) (M : V → V) [Fintype V] [DecidableRel G.Adj] : Prop where
  hg : Girth G
  inv : ∀ v, M (M v)=v
  cross : Crosses G M
  alt : Alternates G M
  odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G

abbrev Slot := Fin 11
abbrev Pos := Fin 22

def pos (i : Slot) : Pos := ↑(2*i.val : ℕ)

lemma pos_val (i : Slot) : (pos i).val = 2*i.val := (by decide : ∀ i, (pos i).val=2*i.val) i
lemma pos_add (i j : Slot) : pos (i+j)=pos i + pos j :=
  (by decide : ∀ i j, pos (i+j)=pos i+pos j) i j
lemma pos_sub (i j : Slot) : pos (i-j)=pos i - pos j :=
  (by decide : ∀ i j, pos (i-j)=pos i-pos j) i j
lemma pos_inj : Injective pos := fun i j =>
  (by decide : ∀ i j, pos i=pos j → i=j) i j
lemma even_pos {k : Pos} (h : k.val%2=0) : ∃ i, pos i=k :=
  (by decide : ∀ k : Pos, k.val%2=0 → ∃ i, pos i=k) k h

structure Face (G : SimpleGraph V) (M : V → V) (a : Ring V) : Prop where
  good : Good G a
  entry : a 1=M (a 0)

structure Pin where
  r : Slot
  s : Slot
  w : Fin 6
deriving DecidableEq, Repr

def Pin.width (p : Pin) := p.w.val+1
def Pin.size (p : Pin) := 2*p.width
def Pin.sym (p : Pin) : Pin := ⟨p.s,p.r,p.w⟩
def gate (i : Slot) : Pin := ⟨i,0,0⟩

/-- An aligned interval of slots is the entire common support. -/
structure Bond (a b : Ring V) (p : Pin) : Prop where
  eq : ∀ i : Pos, i.val < p.size → a (i+pos p.r)=b (i+pos p.s)
  only : ∀ i j, a i=b j → (i-pos p.r).val < p.size

variable {p q : Pin}

lemma Bond.sym (h : Bond a b p) (hb : Injective b) : Bond b a p.sym := by
  refine ⟨fun i hi => (h.eq i hi).symm,?_⟩
  intro i j e
  have u := h.eq _ (h.only j i e.symm)
  rw [sub_add_cancel,← e] at u
  change (i-pos p.s).val < p.size
  rw [hb u,add_sub_cancel_right]
  exact h.only _ _ e.symm

lemma Bond.matchAt (h : Bond a b p) (hb : Injective b) {i j : Pos}
    (e : a i=b j) : i-pos p.r=j-pos p.s := by
  have u := h.eq _ (h.only _ _ e)
  rw [sub_add_cancel,e] at u
  exact (sub_eq_iff_eq_add.mpr (hb u)).symm

lemma Bond.zero (h : Bond a b p) : a (pos p.r)=b (pos p.s) := by
  simpa using h.eq 0 (by unfold Pin.size Pin.width;omega)

lemma Bond.shift (h : Bond a b p) (i j : Slot) :
    Bond (atIndex a (pos i)) (atIndex b (pos j)) ⟨p.r-i,p.s-j,p.w⟩ := by
  constructor
  · intro k hk
    simpa only [atIndex,pos_sub,add_assoc,sub_add_cancel] using h.eq k hk
  · intro k l e
    have v := h.only _ _ e
    change (k-pos (p.r-i)).val < p.size
    rw [pos_sub,show k-(pos p.r-pos i)=k+pos i-pos p.r by abel]
    exact v

lemma Bond.hit (h : Bond a b p) : Meets a b := ⟨_,⟨_,rfl⟩,⟨_,h.zero.symm⟩⟩

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma Face.matching (h : Face G M a) (i : Pos) : a (i+1)=M (a i) ↔ i.val%2=0 := by
  have step (j : Pos) : (a (j+1)=M (a j) ↔ j.val%2=0) →
      (a ((j+1)+1)=M (a (j+1)) ↔ (j+1).val%2=0) := by
    intro u
    have t := S.alt _ h.good j
    have v := (by decide : ∀ k : Pos, (k+1).val%2=0 ↔ ¬k.val%2=0) j
    rw [v,← u,t,not_not,(by decide : ∀ k : Pos, k+1+1=k+2) j]
  have all (n : ℕ) : a ((n:Pos)+1)=M (a n) ↔ (n:Pos).val%2=0 := by
    induction n with
    | zero => simpa using h.entry
    | succ n ih =>
      rw [Nat.cast_succ]
      exact step _ ih
  simpa using all i.val

lemma Face.slot (h : Face G M a) (i : Slot) : a (pos i+1)=M (a (pos i)) :=
  (h.matching S _).mpr (by rw [pos_val];omega)

lemma Face.shift (h : Face G M a) (i : Slot) : Face G M (atIndex a (pos i)) :=
  ⟨h.good.atIndex _,by simpa [atIndex,add_comm] using h.slot S i⟩

omit S [Fintype V] [DecidableRel G.Adj] in
lemma Face.rev (h : Face G M a) (inv : ∀ x, M (M x)=x) : Face G M (TwentyTwo.rev a) :=
  ⟨h.good.rev,show a 0=M (a 1) by rw [h.entry,inv]⟩

omit S [Fintype V] [DecidableRel G.Adj] in
lemma Face.before (h : Face G M a) : a 21≠M (a 0) := by
  rw [← h.entry]
  exact h.good.inj.ne (by decide)

omit S [Fintype V] [DecidableRel G.Adj] in
lemma Face.after (h : Face G M a) : a 2 ≠ a 0 := h.good.inj.ne (by decide)

end TwentyTwo.Zig
