import ZigLayout
import M22Trace
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Zig
open ZigRoute
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a b : Ring V}

/-- One face's incoming and outgoing contacts and the two ends selected
at those contacts. The private arc starts by leaving the incoming
contact. It includes the outgoing contact exactly when both directions
agree. -/
structure Form where
  t : Slot
  u : Fin 6
  v : Fin 6
  d : Bool
  e : Bool
  lt : u.val < t.val
  hi : t.val + v.val ≤ 10

def tip (w : Fin 6) (d : Bool) : ℕ := if d then 2*w.val+1 else 0

namespace Form
def src (A : Form) := tip A.u A.d
def dst (A : Form) := 2*A.t.val + tip A.v A.e
def len (A : Form) := if A.d then A.dst - A.src else 22 - A.dst
def idx (A : Form) (i : ℕ) : Pos := if A.d then ↑(A.src+i) else -(i : Pos)
def pin (A : Form) : Pin := ⟨A.t,0,A.v⟩

variable (A : Form)
lemma bounds : 0 < A.len ∧ A.len < 22 ∧ A.src < A.dst ∧ A.dst < 22 := by
  have := A.lt
  have := A.hi
  unfold len src dst tip
  split_ifs <;> omega

lemma start : A.idx 0 = (A.src : Pos) := by
  cases h : A.d <;> simp [idx,h,src,tip]
lemma stop : A.idx A.len = (A.dst : Pos) := by
  have ⟨_,_,lt,hi⟩ := A.bounds
  unfold idx len
  split
  · rw [Nat.add_sub_of_le lt.le]
  · have h : (22:ℕ) - A.dst + A.dst = 22 := Nat.sub_add_cancel hi.le
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← Nat.cast_add,h]
    rfl

lemma next (i : ℕ) : A.idx (i+1) = if A.d then A.idx i + 1 else A.idx i - 1 := by
  unfold idx
  split <;> simp [add_assoc,sub_eq_add_neg,add_comm,add_left_comm]

lemma inject {i j : ℕ} (hi : i ≤ A.len) (hj : j ≤ A.len)
    (h : A.idx i = A.idx j) : i=j := by
  have := A.bounds
  unfold idx at h
  have eq : (i : Pos) = j := by
    split at h
    · rw [Nat.cast_add,Nat.cast_add] at h
      exact add_left_cancel h
    · exact neg_injective h
  have e := congrArg Fin.val eq
  rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (show i<22 by omega),
    Nat.mod_eq_of_lt (show j<22 by omega)] at e
  exact e

lemma owns_in {i : ℕ} (hi : i < A.len)
    (he : (A.idx i).val < 2*(A.u.val+1)) : i=0 := by
  by_contra! hz
  have := A.lt
  have := A.bounds
  unfold idx at he
  unfold len at hi
  split at he
  · rename_i hd
    rw [if_pos hd] at hi
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (show A.src+i<22 by omega)] at he
    unfold src tip at he
    rw [if_pos hd] at he
    omega
  · rename_i hd
    rw [if_neg hd] at hi
    have hx : ((i:Pos)).val=i := by rw [Fin.val_natCast,Nat.mod_eq_of_lt];omega
    have h0 : (i:Pos) ≠ 0 := by
      intro e
      rw [e,Fin.val_zero] at hx
      omega
    rw [(by decide : ∀ k : Pos, k≠0 → (-k).val=22-k.val) _ h0,hx] at he
    unfold dst at hi
    omega

def route (g : Good G a) : Route G where
  n := A.len
  v := fun i => a (A.idx i)
  pos := A.bounds.1
  step := by
    intro i _
    rw [A.next]
    split
    · exact g.step _
    · simpa using (g.step (A.idx i-1)).symm
  inj := fun _ _ hi hj e => A.inject hi.le hj.le (g.inj e)

lemma inside (g : Good G a) {x : V} (h : (A.route g).sees x) :
    x ∈ Set.range a := by
  obtain ⟨i,_,e⟩ := h
  exact ⟨A.idx i,e⟩

variable {A B : Form}
lemma joined (h : Bond a b A.pin) (hw : A.v=B.u) (hd : A.e=B.d)
    (ga : Good G a) (gb : Good G b) :
    (A.route ga).last = (B.route gb).v 0 := by
  have le : (B.src : Pos).val < A.pin.size := by
    unfold pin Pin.size Pin.width src tip
    rw [Fin.val_natCast]
    dsimp
    rw [hw]
    split <;> omega
  change a (A.idx A.len) = b (B.idx 0)
  rw [A.stop,B.start]
  have e : (A.dst : Pos) = B.src + pos A.t := by
    rw [dst,hw,hd,src,Nat.cast_add,add_comm]
    rfl
  rw [e]
  simpa [pin,show pos 0=0 by decide] using h.eq _ le

lemma separate (h : Bond a b A.pin) (hw : A.v=B.u) (hd : A.e=B.d)
    (ga : Good G a) (gb : Good G b) (x : V) (ha : (A.route ga).sees x) :
    ¬ (B.route gb).sees x := by
  obtain ⟨i,hi,rfl⟩ := ha
  rintro ⟨j,hj,e⟩
  have lo := (h.sym gb.inj).only (B.idx j) (A.idx i) e
  change (B.idx j-0).val < 2*(A.v.val+1) at lo
  rw [sub_zero,hw] at lo
  obtain rfl := B.owns_in hj lo
  have m := joined h hw hd ga gb
  have k := A.inject hi.le le_rfl (ga.inj (e.symm.trans m.symm))
  exact hi.ne k

variable (A) [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma leave (g : Zig.Face G M a) :
    a (A.idx 1) ≠ M (a (A.idx 0)) := by
  rw [show A.idx 1 = _ from A.next 0,A.start]
  have f := A.lt
  split
  · rename_i hd
    intro bad
    have odd := (g.matching S _).mp bad
    unfold src tip at odd
    rw [if_pos hd,Fin.val_natCast,Nat.mod_eq_of_lt (show 2*A.u.val+1 < 22 by omega)] at odd
    omega
  · rename_i hd
    unfold src tip
    rw [if_neg hd]
    exact g.before

lemma arrive (g : Zig.Face G M a) (sw : A.d ≠ A.e) :
    a (A.idx (A.len-1)) ≠ M (a (A.idx A.len)) := by
  have h := A.next (A.len-1)
  rw [Nat.sub_add_cancel A.bounds.1,A.stop] at h
  rw [A.stop]
  have u := A.bounds.2.2.2
  split at h
  · rename_i hd
    have he : A.e = false := by cases e : A.e <;> first | rfl | exact (sw (hd.trans e.symm)).elim
    have p : (A.dst : Pos).val%2=0 := by
      rw [Fin.val_natCast,Nat.mod_eq_of_lt u,dst,tip,if_neg (by simp [he])]
      omega
    rw [← (g.matching S _).mpr p,h]
    exact g.good.inj.ne ((by decide : ∀ k : Pos, k≠k+1+1) _)
  · rename_i hd
    have he : A.e = true := by cases e : A.e <;> first | rfl | exact (sw ((Bool.eq_false_iff.mpr hd).trans e.symm)).elim
    rw [show A.idx (A.len-1)=(A.dst : Pos)+1 from (sub_eq_iff_eq_add.mp h.symm)]
    intro bad
    have p := (g.matching S _).mp bad
    rw [Fin.val_natCast,Nat.mod_eq_of_lt u,dst,tip,if_pos he] at p
    omega

end Form
end TwentyTwo.Zig
