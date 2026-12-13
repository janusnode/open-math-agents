import ZigGlue
open Function Finset

namespace TwentyTwo.Zig

/-- The two exposed ends of a single shared edge differ precisely when
the orientations of the two faces agree. -/
def toll (d e : Bool) : ℕ := if d=e then 1 else 0

def turnCost (p d e : Bool) : ℕ :=
  toll d e + if e=p then 1 else 19

/-- The interior length includes the m+1 single-edge junctions. -/
inductive Walk : ℕ → Bool → Bool → Bool → ℕ → Prop where
  | empty (s d e : Bool) : Walk 0 s d e (toll d e)
  | add {n : ℕ} {s d e f : Bool} {z : ℕ} (w : Walk n (!s) f e z) :
      Walk (n+1) s d e (turnCost (!s) d f+z)

def cost (n : ℕ) (s : Bool) (D : ℕ → Bool) :=
  (∑ i ∈ range n, turnCost (evenDir s (i+1)) (D i) (D (i+1))) + toll (D n) (D (n+1))

lemma evenDir_next (s : Bool) (i : ℕ) : evenDir s (i+1) = evenDir (!s) i := by
  unfold evenDir
  split_ifs <;> simp <;> omega

lemma Walk.dirs {n z : ℕ} {s d e : Bool} (w : Walk n s d e z) :
    ∃ D : ℕ → Bool, D 0=d ∧ D (n+1)=e ∧ cost n s D = z := by
  induction w with
  | empty s d e => exact ⟨fun i => if i=0 then d else e,rfl,rfl,by simp [cost]⟩
  | @add n s d e f z _ ih =>
    obtain ⟨D,h0,he,hz⟩ := ih
    let E : ℕ → Bool := fun i => if i=0 then d else D (i-1)
    have h (i : ℕ) : E (i+1) = D i := by simp [E]
    refine ⟨E,rfl,by rw [h,he],?_⟩
    rw [← hz,cost,cost,sum_range_succ']
    simp only [h,show E 0=d from rfl,show evenDir s (0+1)= !s from rfl,h0,
      show ∀ i : ℕ, evenDir s (i+1+1)=evenDir (!s) (i+1) from fun i => evenDir_next s (i+1)]
    omega

def endCost (x y w : ℕ) (d e : Bool) :=
  if d then (if e then 2*x+2*y-1 else 20+2*x-2*y-4*w)
  else (if e then 20+2*y-2*x else 43-2*x-2*y)

def Layout.ends (L : Layout) := endCost L.x.val L.y.val L.w.val

def Form.arc (A : Form) :=
  if A.d then 2*A.t.val-2*A.u.val-1 else 21-2*A.t.val-2*A.v.val

lemma Form.price (A : Form) :
    A.len = A.arc + (if A.d=A.e then 2*A.v.val+1 else 0) := by
  have := A.hi
  have := A.lt
  unfold len arc src dst tip
  cases A.d <;> cases A.e <;> simp <;> omega

lemma Layout.step (L : Layout) (D : ℕ → Bool) {i : ℕ} (hi : i≤L.m) :
    (L.form D i).len = (L.form D i).arc + toll (D i) (D (i+1)) := by
  rw [Form.price]
  simp [form,next,width,toll,show i≠L.m+1 by omega]

lemma Layout.mid (L : Layout) (D : ℕ → Bool) {i : ℕ} (hi : i < L.m) :
    toll (D i) (D (i+1)) + (L.form D (i+1)).arc =
      turnCost (evenDir L.s (i+1)) (D i) (D (i+1)) := by
  simp only [turnCost,Form.arc,form,dist,width,next,if_neg (Nat.succ_ne_zero _),
    if_neg (show i+1≠L.m+1 by omega)]
  cases evenDir L.s (i+1) <;> cases D (i+1) <;> rfl

lemma Layout.terminal (L : Layout) (D : ℕ → Bool) :
    (L.form D 0).arc + (L.form D (L.m+1)).len =
      L.ends (D 0) (D (L.m+1)) := by
  have := L.left
  have := L.right
  rw [Form.price]
  simp [Form.arc,form,dist,width,next,ends,endCost]
  cases D 0 <;> cases D (L.m+1) <;> simp <;> omega

lemma Layout.value (L : Layout) (D : ℕ → Bool) :
    L.total D = L.ends (D 0) (D (L.m+1)) + cost L.m L.s D := by
  have h : (∑ i ∈ range (L.m+1), (L.form D i).len) =
      (∑ i ∈ range (L.m+1), (L.form D i).arc) +
      (∑ i ∈ range (L.m+1), toll (D i) (D (i+1))) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => L.step D (Nat.le_of_lt_succ (mem_range.mp hi))
  have hm : (∑ i ∈ range L.m, turnCost (evenDir L.s (i+1)) (D i) (D (i+1))) =
      (∑ i ∈ range L.m, toll (D i) (D (i+1))) +
      (∑ i ∈ range L.m, (L.form D (i+1)).arc) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => (L.mid D (mem_range.mp hi)).symm
  rw [total,sum_range_succ,h,sum_range_succ' (f:=fun i => (L.form D i).arc),
    sum_range_succ (f:=fun i => toll (D i) (D (i+1))),cost,hm,← L.terminal]
  omega

lemma Layout.suffices (L : Layout) {d e : Bool} {z : ℕ}
    (w : Walk L.m L.s d e z) (t : Target (L.ends d e+z) d e) :
    ∃ D, Target (L.total D) (D 0) (D (L.m+1)) := by
  obtain ⟨D,h0,he,hz⟩ := w.dirs
  exact ⟨D,by rw [L.value,h0,he,hz]; exact t⟩

end TwentyTwo.Zig
