import Thread22Window
import Thread22Quick
import Thread22Min
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Thread
open Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}

def move (w i : ℕ) := reindex w ↑(i%22) (decide (i<22))

lemma Live.move_live [Fintype V] [DecidableRel G.Adj] (S : Setting G M)
    {w : Word} (h : Live G M w) (i : ℕ) : Live G M (move w i) := by
  obtain ⟨a,g,k⟩ := h
  unfold move
  cases decide (i<22)
  · exact ⟨_,(g.atIndex _).flip,k.reverse S _⟩
  · exact ⟨_,g.atIndex _,k.rotate _⟩

def Choice.all (c : Choice) (p : Word → Bool) :=
  p c.main && (c.main == c.alt || p c.alt)

lemma Choice.use {c : Choice} {p : Word → Bool} (h : c.all p) {w : Word}
    (t : c.accept w) : p w := by
  simp only [all,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  rcases t with rfl|rfl
  · exact h.1
  rcases h.2 with e|k
  · rw [← e];exact h.1
  · exact k

/-- A period specifies rotations of a single template word. An entry
at least 44 encodes a second option for avoiding the antipodal return. -/
structure Ticket where
  w : Word
  steps : List ℕ
  alert : Bool


namespace Ticket
variable (A : Ticket) (rank : Word → ℕ)

def period := A.steps.length
def code (i : ℕ) := A.steps[i%A.period]?.getD 0
def pick (i : ℕ) : Choice :=
  let k := A.code i
  ⟨move A.w (k%44),move A.w (if k<44 then k else k/44-1)⟩

lemma periodic (i j : ℕ) : A.pick (i%A.period+j) = A.pick (i+j) := by
  have eq : A.code (i%A.period+j)=A.code (i+j) := by rw [code,code,Nat.mod_add_mod]
  unfold pick
  rw [eq]

def valid (i : ℕ) :=
  let c := A.pick i
  let d := A.pick (i+1)
  (c.all fun w => decide (w<2^22)) &&
  (c.main.testBit 1 == c.alt.testBit 1) &&
  (!A.alert || c.room) &&
  c.all (fun a => d.all fun b => follows a b)

lemma schedule [Fintype V] [DecidableRel G.Adj] (S : Setting G M)
    (h : Live G M A.w) (non : A.period ≠ 0)
    (k : (List.range A.period).all A.valid) : Schedule G M A.pick A.alert := by
  have every (i : ℕ) : A.valid i := by
    have b := List.all_eq_true.mp k (i%A.period)
      (List.mem_range.mpr (Nat.mod_lt i (by omega)))
    have d := A.periodic i 0
    rw [Nat.add_zero,Nat.add_zero] at d
    simpa only [valid,d,A.periodic] using b
  simp only [valid,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,
    Bool.not_eq_true'] at every
  constructor
  · intro i w hw
    rcases hw with rfl|rfl <;> exact h.move_live S _
  · intro i w hw
    exact of_decide_eq_true (Choice.use (every i).1.1.1 hw)
  · exact fun i => (every i).1.1.2
  · intro more i
    exact ((every i).1.2).resolve_left (by simp [more])
  · intro i a b ha hb
    exact Choice.use (Choice.use (every i).2 ha) hb

/-- A given compatible closing contact is excluded if the corresponding
short circuit, which must be a 22-cycle, gives a lower-ranked word. -/
def down (m : ℕ) (C : Corner) (a b mid : Word) (d e : Bool) :=
  C.short m d e == 22 && decide (rank (canonical (encode (rapid m C a b mid d e) 22)) < rank A.w)

def reject (m : ℕ) (C : Corner) (a b mid : Word) :=
  let hit := A.down rank m C a b mid
  (A.alert && C.antipode m) || !quick C m a b ||
  hit false false || hit false true || hit true false || hit true true

def sweep (i m : ℕ) :=
  let mid := Middle (fun j => (A.pick (i+j)).main) m
  (A.pick i).all fun a => (A.pick (i+m+1)).all fun b =>
    (candidates m).all fun C => A.reject rank m C a b mid

def scan := (List.range A.period).all fun i =>
  (List.range 11).all fun m => A.sweep rank i m

def passed :=
  (A.period != 0) && (List.range A.period).all A.valid && A.scan rank

lemma checked {i m : ℕ} {C : Corner} {a b : Word}
    (ha : (A.pick i).accept a) (hb : (A.pick (i+m+1)).accept b)
    (c : C ∈ candidates m) (n : A.period ≠ 0) (ok : A.scan rank) :
    A.reject rank m C a b (Middle (fun j => (A.pick (i+j)).main) m) := by
  have lim : m<11 := by
    by_contra! ge
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ge
    rw [Nat.add_comm] at c
    simp [candidates] at c
  have aux := List.all_eq_true.mp ok (i%A.period) (List.mem_range.mpr (Nat.mod_lt i (by omega)))
  have t := List.all_eq_true.mp aux m (List.mem_range.mpr lim)
  have d := A.periodic i 0
  rw [Nat.add_zero,Nat.add_zero] at d
  unfold sweep at t
  simp only [d,add_assoc,A.periodic] at t
  exact List.all_eq_true.mp (Choice.use (Choice.use t ha) hb) C c

end Ticket
end TwentyTwo.Thread
