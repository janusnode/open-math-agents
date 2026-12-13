import TwentyTwoBase
open SimpleGraph
open Fin.NatCast
namespace TwentyTwo.Star

/-- On the two exterior paths, the first is traced forward from position x
and the second backwards from position zero. -/
def Contact {V : Type} (B C : Ring V) (x _y p q t : ℕ) (u : Bool) : Prop :=
  (∀ δ : ℕ, δ ≤ t → B (↑(x+p)+↑δ) = C ((if u then -↑q-↑δ else -↑(q+t)+↑δ))) ∧
  B (↑(x+p)-1) ≠ C (if u then -↑q+1 else -↑(q+t)-1) ∧
  B (↑(x+p+t)+1) ≠ C (if u then -↑(q+t)-1 else -↑q+1)

def Part (a p t : ℕ) (r : Bool) := if r then 22-a-p-t else p

def bridge (x y p q t : ℕ) (u r s : Bool) :=
  Part x p t r + Part y q t s + (if (r == s) == u then 0 else t)

def gapDist (x y d : ℕ) (r s : Bool) :=
  d + (if r then x else 0) + (if s then y else 0)

def valid (n : ℕ) := 22 ≤ n ∧ n % 2 = 0 ∧ n ≠ 32

def Possible (x y d p q t : ℕ) (u : Bool) : Prop :=
  0 < p ∧ 0 < q ∧ 0 < t ∧ t ≤ 11 ∧ t ≠ 6 ∧ x+p+t < 22 ∧ y+q+t < 22 ∧
  ∀ r s : Bool, let z := bridge x y p q t u r s
                let e := gapDist x y d r s
                valid (z+e) ∧ valid (z+(22-e))

instance (n : ℕ) : Decidable (valid n) := by unfold valid; infer_instance
instance (x y d p q t : ℕ) (u : Bool) : Decidable (Possible x y d p q t u) := by
  unfold Possible
  infer_instance
end TwentyTwo.Star
