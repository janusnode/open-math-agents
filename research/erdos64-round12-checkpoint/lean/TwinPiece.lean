import TwinStride
/-!
# Arc lengths in a cyclic sequence of alternating faces

A face receives contact p, leaves at q, and travels forward (true)
or backward (false). The next face chooses which endpoint of q to
start at. This determines whether to cross q before leaving.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c : Ring V} {p q r : Pin}

def space (p q : Pin) : Prop :=
  p.width ≤ (q.r-p.s).val ∧ (q.r-p.s).val+q.width ≤ 10

instance (p q : Pin) : Decidable (space p q) := by unfold space;infer_instance

def dist (d : Slot) (u v : Fin 5) (x y : Bool) : ℕ :=
  let e := 2*d.val + (if y then 2*v.val+1 else 0)
  if x then e-(2*u.val+1) else 20-e

def cost (p q : Pin) (x y : Bool) : ℕ := dist (q.r-p.s) p.w q.w x y

def start (w : Fin 5) (x : Bool) : Pos := if x then ↑(2*w.val+1:ℕ) else 0
def index (w : Fin 5) (x : Bool) (i : ℕ) : Pos :=
  if x then ↑i + start w x else -(i:Pos)

set_option synthInstance.maxSize 4096 in
private lemma verify : ∀ d : Slot, ∀ u v : Fin 5, ∀ x y : Bool,
    u.val+1 ≤ d.val → d.val+(v.val+1) ≤ 10 →
    let n := dist d u v x y
    1 ≤ n ∧ n < 20 ∧ index u x n=start v y+pos d ∧
    (x=true → y=false → (index u x (n-1)).val%2=1) ∧
    (x=false → y=true → (index u x n).val%2=1) := by
  decide +kernel

private lemma check (h : space p q) (x y : Bool) :
    1 ≤ cost p q x y ∧ cost p q x y < 20 ∧
    index p.w x (cost p q x y)=start q.w y+pos (q.r-p.s) ∧
    (x=true → y=false → (index p.w x (cost p q x y -1)).val%2=1) ∧
    (x=false → y=true → (index p.w x (cost p q x y)).val%2=1) :=
  verify _ _ _ x y h.1 h.2

def piece (f : Face G M a) (h : space p q) (x y : Bool) : Stride G where
  n := cost p q x y
  big := (check h x y).1
  v i := atIndex a (pos p.s) (index p.w x i)
  path := by
    cases x
    · exact (f.good.atIndex (pos p.s)).flip.path _
    · exact ((f.good.atIndex (pos p.s)).atIndex (start p.w true)).path _

lemma front (f : Face G M a) (h : space p q) (x y : Bool) :
    (piece f h x y).front = a (start p.w x+pos p.s) := by
  cases x <;> simp [piece,Stride.front,atIndex,index,start]

lemma back (f : Face G M a) (h : space p q) (x y : Bool) :
    (piece f h x y).back = a (start q.w y+pos q.r) := by
  change a (index p.w x (cost p q x y)+pos p.s) = _
  rw [(check h x y).2.2.1,pos_sub,add_assoc,sub_add_cancel]

lemma fits (f : Face G M a) (g : Face G M b) (h : space p q) (k : space q r)
    (e : Bond a b q) (x y z : Bool) :
    Stride.Fits (piece f h x y) (piece g k y z) := by
  constructor
  · rw [back,front]
    exact e.eq _ ((by decide : ∀ w : Fin 5, ∀ t : Bool, (start w t).val < 2*(w.val+1)) _ _)
  · intro eq
    have v := (e.sym g.good.inj).only
      (index q.w y 1+pos q.s) _ eq.symm
    change (index q.w y 1+pos q.s-pos q.s).val < q.size at v
    rw [add_sub_cancel_right] at v
    exact (not_lt.mpr ((by decide : ∀ w : Fin 5, ∀ t : Bool,
      2*(w.val+1) ≤ (index w t 1).val) q.w y)) v

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma firstN (f : Face G M a) (h : space p q) (x y : Bool) :
    (piece f h x y).next ≠ M (piece f h x y).front := by
  let g := f.shift S p.s
  cases x
  · exact g.before
  · rw [front]
    intro e
    have z := (g.matching S (start p.w true)).mp (by
      rw [add_comm _ (1:Pos)]
      exact e)
    exact (by decide : ∀ w, ¬(start w true).val%2=0) p.w z

lemma lastN (f : Face G M a) (h : space p q) (x y : Bool)
    (e : (piece f h x y).prev = M (piece f h x y).back) : x=y := by
  let g := f.shift S p.s
  let n := cost p q x y
  have a1 : 1≤n := (check h x y).1
  have z : (↑(n-1:ℕ):Pos)+1=↑n := by rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel a1]
  change atIndex a (pos p.s) (index p.w x (n-1)) = M (atIndex a (pos p.s) (index p.w x n)) at e
  cases x <;> cases y
  · rfl
  · have l : index p.w false n+1=index p.w false (n-1) := by
      simp only [index,Bool.false_eq_true,if_false]
      rw [← z];abel
    have k := (g.matching S (index p.w false n)).mp (by rw [l];exact e)
    have eq : (index p.w false n).val%2=1 := (check h false true).2.2.2.2 rfl rfl
    omega
  · have l : index p.w true (n-1)+1=index p.w true n := by
      simp only [index,if_true]
      rw [← z];abel
    have k := (g.matching S (index p.w true (n-1))).mp
      (by rw [l];exact S.flip_match e)
    have eq : (index p.w true (n-1)).val%2=1 := (check h true false).2.2.2.1 rfl rfl
    omega
  · rfl

end Twenty.Twin
