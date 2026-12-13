import Thread22Words
import Thread22Trace
open SimpleGraph Function Finset
open Fin.NatCast
namespace TwentyTwo.Thread
open Zig (evenDir toll)
open Ports.Run

def Middle (w : ℕ → Word) (m : ℕ) :=
  encode (fun j => (w (j+1)).testBit 1) m

def headLen (C : Corner) (d : Bool) := C.front d + toll d false
def extra (m : ℕ) (e : Bool) := toll (evenDir true m) e
def leftIdx (C : Corner) (d : Bool) (j : ℕ) : Pos :=
  if d then ↑C.t+↑j+↑C.x else -↑(j+1:ℕ)+↑C.x
def rightIdx (e : Bool) (j : ℕ) : Pos := if e then 1+↑j else -↑(j+1:ℕ)

/-- The marking of the circuit that uses the short arc of every interior
face. A bit records a matching edge, starting at the first vertex after
the closing junction. -/
def letters (m : ℕ) (C : Corner) (a b mid : Word) (d e : Bool) (i : ℕ) :=
  let n := headLen C d
  if i < n then letter (leftCode a) (leftIdx C d i)
  else if i < n+m then mid.testBit (i-n)
  else if i < n+m+extra m e then b.testBit 0
  else letter (rightCode m b) (rightIdx e (i-(n+m+extra m e)))

def output (m : ℕ) (C : Corner) (a b mid : Word) (d e : Bool) :=
  encode (letters m C a b mid d e) 22

def ruled {V : Type} (G : SimpleGraph V) (M : V → V)
    (m : ℕ) (C : Corner) (a b mid : Word) :=
  ∀ d e, C.short m d e = 22 → Live G M (output m C a b mid d e)

namespace Layout
variable (L : Layout) (d e : Bool)

def choices (i : ℕ) : Bool :=
  if i=0 then d else if i=L.m+1 then e else evenDir true i

def piece (i : ℕ) : Arc := L.form (L.choices d e) i

lemma h0 : L.choices d e 0 = d := by simp [choices]
lemma ht : L.choices d e (L.m+1) = e := by simp [choices]
lemma hi {i : ℕ} (l : 0 < i) (r : i ≤ L.m) :
    L.choices d e i = evenDir true i := by simp [choices,l.ne',show i≠L.m+1 by omega]

lemma head : (L.piece d e 0).len = headLen L.C d := by
  have a := L.hm
  rw [piece,L.step _ (Nat.zero_le _),L.h0,L.hi _ _ (by decide : 0 < 1) a]
  obtain ⟨_,_,_,_,lt,_,_⟩ := L.good
  have h : 22-(22-L.C.x)=L.C.x := by omega
  simp [headLen,Arc.arc,form,dist,width,next,choices,Corner.front,h]
  rfl

lemma body {i : ℕ} (l : 0 < i) (r : i ≤ L.m) :
    (L.piece d e i).len = 1 + if i=L.m then extra L.m e else 0 := by
  rw [piece,L.step _ r]
  have arc : (L.form (L.choices d e) i).arc = 1 := by
    simp only [Arc.arc,form,L.hi d e l r,dist,width,next,if_neg l.ne',
      if_neg (show i≠L.m+1 by omega),if_neg (Nat.succ_ne_zero i)]
    cases evenDir true i <;> rfl
  rw [arc,L.hi d e l r]
  rcases r.eq_or_lt with rfl|h
  · rw [L.ht,if_pos rfl];rfl
  rw [if_neg h.ne,L.hi d e (i:=i+1) (by omega) h]
  simp [toll,evenDir]
  omega

lemma tail : (L.piece d e (L.m+1)).len =
    L.C.back e + if L.C.send d=e then L.C.t else 0 := by
  rw [piece,Arc.price]
  have q : e = (if L.C.u then d else !d) ↔ (if L.C.u then d else !d) = e := eq_comm
  simp [Arc.arc,form,dist,width,next,aligned,choices,Corner.back,Corner.send,q]
  split <;> simp [*]

def offset (i : ℕ) := ∑ k ∈ range i, (L.piece d e k).len
lemma offset_zero : L.offset d e 0=0 := by simp [offset]
lemma offset_succ (i : ℕ) : L.offset d e (i+1) = L.offset d e i + (L.piece d e i).len :=
  sum_range_succ _ _

lemma offset_mid (j : ℕ) (h : j<L.m) :
    L.offset d e (j+1) = headLen L.C d + j := by
  induction j with
  | zero => rw [L.offset_succ,L.offset_zero,L.head,zero_add,add_zero]
  | succ j ih =>
    rw [L.offset_succ _ _ (j+1),ih (by omega),L.body _ _ (by omega) h.le,if_neg h.ne]
    omega

lemma offset_last : L.offset d e (L.m+1) = headLen L.C d + L.m + extra L.m e := by
  have a := L.hm
  have z := L.offset_mid d e (L.m-1) (by omega)
  rw [Nat.sub_add_cancel a] at z
  rw [L.offset_succ,z,L.body _ _ a le_rfl,if_pos rfl];omega

lemma short_len : L.total (L.choices d e) = L.C.short L.m d e := by
  change L.offset d e (L.m+1+1) = _
  rw [L.offset_succ,L.offset_last,L.tail]
  unfold headLen Corner.short Corner.ends extra
  omega

end Layout
end TwentyTwo.Thread
