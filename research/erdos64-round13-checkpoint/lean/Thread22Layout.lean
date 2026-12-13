import Thread22Arc
import Thread22Arith
open SimpleGraph Function Finset
open Fin.NatCast
namespace TwentyTwo.Thread

structure Layout where
  m : ℕ
  C : Corner
  hm : 0 < m
  good : C.okay

namespace Layout
open Zig (evenDir toll)
variable (L : Layout) (D : ℕ → Bool)

def next (i : ℕ) := if i=L.m+1 then 0 else i+1
def width (i : ℕ) := if i=0 then L.C.t else 1
def dist (i : ℕ) :=
  if i=0 then 22-L.C.x else if i=L.m+1 then L.C.y else if evenDir true i then 2 else 20
def aligned (i : ℕ) := if i=L.m+1 then L.C.u else true

lemma pos (i : ℕ) : 0 < L.width i := by
  have := L.good.1
  unfold width;split <;> omega
lemma sep (i : ℕ) :
    L.width i < L.dist i ∧ L.dist i + L.width (L.next i) < 22 := by
  obtain ⟨_,_,_,_,_,_,_⟩ := L.good
  by_cases e : i=0
  · subst i;simp [width,dist,next];omega
  by_cases h : i=L.m+1
  · subst i;simp [width,dist,next];omega
  simp [width,dist,next,e,h]
  split <;> omega

def form (i : ℕ) : Arc :=
  ⟨L.dist i,L.width i,L.width (L.next i),D i,
    if L.aligned i then D (L.next i) else !D (L.next i),
    L.pos _,L.pos _,(L.sep i).1,(L.sep i).2⟩

def total := ∑ i ∈ range (L.m+2), (L.form D i).len

lemma step {i : ℕ} (hi : i≤L.m) :
    (L.form D i).len = (L.form D i).arc + toll (D i) (D (i+1)) := by
  obtain ⟨_,_,_,_,lt,_,_⟩ := L.good
  have h : 22-(22-L.C.x)=L.C.x := by omega
  have q : D (L.m+1) = (if L.C.u then D 0 else !D 0) ↔
      (if L.C.u then D 0 else !D 0) = D (L.m+1) := eq_comm
  rw [Arc.price]
  simp [form,next,width,toll,aligned,show i≠L.m+1 by omega]

lemma mid {i : ℕ} (hi : i < L.m) :
    toll (D i) (D (i+1)) + (L.form D (i+1)).arc =
      Zig.turnCost (evenDir true (i+1)) (D i) (D (i+1)) := by
  simp only [Zig.turnCost,Arc.arc,form,dist,width,next,if_neg (Nat.succ_ne_zero _),
    if_neg (show i+1≠L.m+1 by omega)]
  cases evenDir true (i+1) <;> cases D (i+1) <;> rfl

lemma terminal :
    (L.form D 0).arc + (L.form D (L.m+1)).len =
      L.C.ends (D 0) (D (L.m+1)) := by
  obtain ⟨_,_,_,_,lt,_,_⟩ := L.good
  have h : 22-(22-L.C.x)=L.C.x := by omega
  have q : D (L.m+1) = (if L.C.u then D 0 else !D 0) ↔
      (if L.C.u then D 0 else !D 0) = D (L.m+1) := eq_comm
  rw [Arc.price]
  simp [Arc.arc,form,dist,width,next,aligned,Corner.ends,Corner.front,Corner.back,Corner.send,
    h,q,add_assoc]
  split <;> simp [*]

lemma value :
    L.total D = L.C.ends (D 0) (D (L.m+1)) + Zig.cost L.m true D := by
  have h : (∑ i ∈ range (L.m+1), (L.form D i).len) =
      (∑ i ∈ range (L.m+1), (L.form D i).arc) +
      (∑ i ∈ range (L.m+1), toll (D i) (D (i+1))) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => L.step D (Nat.le_of_lt_succ (mem_range.mp hi))
  have hm : (∑ i ∈ range L.m, Zig.turnCost (evenDir true (i+1)) (D i) (D (i+1))) =
      (∑ i ∈ range L.m, toll (D i) (D (i+1))) +
      (∑ i ∈ range L.m, (L.form D (i+1)).arc) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => (L.mid D (mem_range.mp hi)).symm
  rw [total,sum_range_succ,h,sum_range_succ' (f:=fun i => (L.form D i).arc),
    sum_range_succ (f:=fun i => toll (D i) (D (i+1))),Zig.cost,hm,← L.terminal]
  omega

end Layout
variable {V : Type} {G : SimpleGraph V} {L : Layout} {f : ℕ → Ring V}

structure ArrayRing (G : SimpleGraph V) (L : Layout) (f : ℕ → Ring V) : Prop where
  face : ∀ i, Good G (f i)
  link : ∀ i, i ≤ L.m+1 → Direct (atIndex (f i) ↑(L.dist i))
    (orient (f (L.next i)) (L.width (L.next i)) (L.aligned i)) (L.width (L.next i))
  far : ∀ i j, i+2 ≤ j → j ≤ L.m+1 → j ≤ i+L.m → ¬ Zig.Meets (f i) (f j)

namespace ArrayRing
variable (H : ArrayRing G L f) (D : ℕ → Bool)

def path (H : ArrayRing G L f) (D : ℕ → Bool) (i : ℕ) :=
  (L.form D i).route (H.face i)

lemma touch (i : ℕ) (hi : i ≤ L.m+1) :
    (H.path D i).last = (H.path D (L.next i)).v 0 :=
  Arc.joined (A:=L.form D i) (B:=L.form D (L.next i)) (H.link i hi) rfl rfl _ _

lemma disjoint (hg : Girth G) (i : ℕ) (hi : i ≤ L.m+1) (x : V) (hx : (H.path D i).sees x) :
    ¬ (H.path D (L.next i)).sees x :=
  Arc.separate (A:=L.form D i) (B:=L.form D (L.next i)) hg (H.link i hi) rfl rfl _ _ x hx

lemma apart (hg : Girth G) (i j : ℕ) (hij : i < j) (hj : j ≤ L.m+1) (x : V)
    (hx : (H.path D i).sees x) (hy : (H.path D j).sees x) : False := by
  by_cases e : j=i+1
  · have u : L.next i=j := by rw [Layout.next,if_neg (by omega),e]
    exact H.disjoint D hg i (by omega) x hx (u.symm ▸ hy)
  by_cases b : j ≤ i+L.m
  · exact H.far i j (by omega) hj b ⟨x,
      (L.form D i).inside (H.face i) hx,(L.form D j).inside (H.face j) hy⟩
  have u : L.next j=i := by rw [Layout.next,if_pos (by omega)];omega
  exact H.disjoint D hg j hj x hy (u.symm ▸ hx)

end ArrayRing
end TwentyTwo.Thread
