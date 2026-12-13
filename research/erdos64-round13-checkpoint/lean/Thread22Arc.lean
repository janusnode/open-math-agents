import Thread22Overlap
import M22Trace
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Thread
open ZigRoute
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a b : Ring V}

/-- One face's incoming and outgoing contacts and the two ends selected
at those contacts. The private arc starts by leaving the incoming
contact. It includes the outgoing contact exactly when both directions
agree. -/
structure Arc where
  t : ℕ
  u : ℕ
  v : ℕ
  d : Bool
  e : Bool
  lo : 0 < u
  vo : 0 < v
  lt : u < t
  hi : t + v < 22

def tip (w : ℕ) (d : Bool) : ℕ := if d then w else 0

namespace Arc
def src (A : Arc) := tip A.u A.d
def dst (A : Arc) := A.t + tip A.v A.e
def len (A : Arc) := if A.d then A.dst - A.src else 22 - A.dst
def idx (A : Arc) (i : ℕ) : Pos := if A.d then ↑(A.src+i) else -(i : Pos)
def arc (A : Arc) := if A.d then A.t-A.u else 22-A.t-A.v

variable (A : Arc)
lemma bounds : 0 < A.len ∧ A.len < 22 ∧ A.src < A.dst ∧ A.dst < 22 := by
  have := A.lo
  have := A.vo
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
    (he : (A.idx i).val < A.u+1) : i=0 := by
  by_contra! hz
  have := A.lo
  have := A.vo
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

lemma price : A.len = A.arc + (if A.d=A.e then A.v else 0) := by
  have := A.hi
  have := A.lt
  unfold len arc src dst tip
  cases A.d <;> cases A.e <;> simp <;> omega

variable {A B : Arc} {u : Bool}

lemma joined (h : Direct (atIndex a ↑A.t) (orient b A.v u) A.v) (hw : A.v=B.u)
    (hd : A.e=if u then B.d else !B.d) (ga : Good G a) (gb : Good G b) :
    (A.route ga).last = (B.route gb).v 0 := by
  have le : tip A.v A.e ≤ A.v := by unfold tip;split <;> omega
  have q := h.eq _ le
  change a (A.idx A.len) = b (B.idx 0)
  rw [A.stop,B.start,dst,Nat.cast_add,add_comm]
  change atIndex a ↑A.t ↑(tip A.v A.e)=_
  rw [q,src,hd,hw]
  cases u <;> cases B.d <;> simp [orient,tip,flip,atIndex]

lemma separate (hg : Girth G)
    (h : Direct (atIndex a ↑A.t) (orient b A.v u) A.v) (hw : A.v=B.u)
    (hd : A.e=if u then B.d else !B.d) (ga : Good G a) (gb : Good G b)
    (x : V) (ha : (A.route ga).sees x) : ¬ (B.route gb).sees x := by
  obtain ⟨i,hi,rfl⟩ := ha
  rintro ⟨j,hj,e⟩
  change b (B.idx j) = a (A.idx i) at e
  have q : ∃ l : Pos, l.val ≤ A.v ∧ orient b A.v u l=b (B.idx j) := by
    have hit : b (B.idx j) ∈ Set.range (orient b A.v u) := by
      rw [orient_range]
      exact ⟨_,rfl⟩
    obtain ⟨l,he⟩ := hit
    refine ⟨l,?_,he⟩
    apply (h.symm.only hg (orient_good gb _ _) (ga.atIndex _) (j:=A.idx i-↑A.t) _).1
    simpa [atIndex] using he.trans e
  obtain ⟨l,lo,eq⟩ := q
  have own : (B.idx j).val < B.u+1 := by
    rw [← hw]
    cases u
    · have v := h.hi
      have z : (B.idx j)= (↑(A.v-l.val:ℕ):Pos) := by
        have cast : (↑(A.v-l.val:ℕ):Pos)+l=↑A.v := by
          simpa using (show (↑(A.v-l.val:ℕ):Pos)+↑l.val=↑A.v by
            rw [← Nat.cast_add,Nat.sub_add_cancel lo])
        change b (-l+↑A.v) = b (B.idx j) at eq
        rw [← gb.inj eq,← cast]
        abel
      rw [z,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : A.v-l.val<22)]
      omega
    · have : l=B.idx j := gb.inj eq
      rw [← this]
      omega
  obtain rfl := B.owns_in hj own
  have m := joined h hw hd ga gb
  have k := A.inject hi.le le_rfl (ga.inj (e.symm.trans m.symm))
  exact hi.ne k

end Arc
end TwentyTwo.Thread
