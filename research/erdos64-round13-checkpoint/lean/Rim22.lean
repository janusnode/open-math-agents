import Exclude22
import Touch22
/-!
# A simple 128-cycle

The base has seven ears starting at 0, 2, 4, 6, 8, 10, and 16.
At the five touching pairs, omit the shared two-edge path on both
ears. Two four-edge segments on the base complete the cycle.
-/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo
namespace Rim

/-- Site 21 denotes the base. The other sites denote ears. -/
abbrev Addr := Fin 22 × Fin 22

def plan (t : Fin 128) : Addr :=
  let n := t.val
  if n<18 then (0,↑(20-n:ℕ))
  else if n<34 then (2,↑(36-n:ℕ))
  else if n<50 then (4,↑(52-n:ℕ))
  else if n<66 then (6,↑(68-n:ℕ))
  else if n<82 then (8,↑(84-n:ℕ))
  else if n<100 then (10,↑(100-n:ℕ))
  else if n<104 then (21,↑(n-88:ℕ))
  else if n<124 then (16,↑(124-n:ℕ))
  else (21,↑(n-106:ℕ))

def next (t : ℕ) (x y : Addr) : Prop :=
  if x.1=21 then
    if y.1=21 then y.2=x.2+1
    else y.1=x.2+1 ∧ y.2=20
  else if y.1=21 then x.2=1 ∧ y.2=x.1+2
  else (x.1=y.1 ∧ x.2=y.2+1) ∨ (y.1=x.1+2 ∧ x.2=↑t+1 ∧ y.2=20-↑t)

def away (j : Fin 22) : Prop := j=4 ∨ Far j
def off (x : Addr) (r : Fin 22) : Prop :=
  (1 ≤ x.2.val ∧ x.2.val≤19) ∨ (x.2=20 ∧ x.1≠r)

def separate (t : ℕ) (x y : Addr) : Prop :=
  if x.1=y.1 then x.2≠y.2
  else if x.1=21 then off y x.2
  else if y.1=21 then off x y.2
  else away (y.1-x.1) ∨ away (x.1-y.1) ∨
    (y.1=x.1+2 ∧ t<x.2.val) ∨ (x.1=y.1+2 ∧ t<y.2.val)

structure Schedule (p : Fin 128 → Addr) (t : ℕ) : Prop where
  evenSite : ∀ i, (p i).1≠21 → (p i).1.val%2=0
  consecutive : ∀ i, next t (p i) (p (i+1))
  apart : ∀ i j, i≠j → separate t (p i) (p j)

theorem step : ∀ i : Fin 128, next 2 (plan i) (plan (i+1)) := by
  unfold next
  decide +kernel

theorem disjoint : ∀ i j : Fin 128, i≠j → separate 2 (plan i) (plan j) := by
  unfold separate off away Far
  decide +kernel

theorem schedule : Schedule plan 2 := ⟨by decide +kernel,step,disjoint⟩

end Rim
end TwentyTwo
#print axioms TwentyTwo.Rim.disjoint
