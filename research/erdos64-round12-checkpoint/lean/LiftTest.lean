import LiftSurvivors
import G20Tree
/-!
# Short product and prefix tests for 20-letter framed words

Each bit of return phase is checked separately once the word is complete.
The search instructions are data. In particular the checks compare actual
lists and perform the multiplications again in the kernel.
-/
namespace Twenty.Framed.Trim
open Twenty.Labels (Word Letter extend)

def variant (t : Bool) (u : Tagged) (z : ℕ) : Tagged :=
  let a := if z/2%2=1 then inverse t u else u
  let b := if z%2=1 then mirror a else a
  rotate b (z/4)

def step (t : Bool) (u v : Tagged) (z : ℕ) : Tagged :=
  let a := if z/2%2=1 then inverse t u else u
  let b := if z/4%2=1 then mirror a else a
  norm t (join (rotate v (z/512)) (rotate b (z/8%64)))

def product (t : Bool) (u : Tagged) (z : ℕ) : Tagged :=
  let v := step t u u (z%65536)
  if z/65536=0 then v else step t u v (z/65536-1)

def verdict (t : Bool) (w : Tagged) (z : ℕ) : Bool :=
  !cyclic w ||
    let u := variant t w (z/2%128)
    if z%2 = 1 then decide ((survivors t)[z/256]? = some u)
    else bad (product t u (z/256))

def complete (t : Bool) (v : Word) (z : ℕ) : Bool :=
  decide (v.length=20) &&
    verdict t (v,false) (z%1099511627776) &&
    verdict t (v,true) (z/1099511627776)

def earlier (w : Word) (i : ℕ) (e : Bool) (j : ℕ) : Bool :=
  let u := twist e (w.drop i)
  decide (i+j < w.length ∧ u.take j = w.take j ∧
    (u[j]?.getD 0) < (w[j]?.getD 0))

def six (t : Bool) (w : Word) (z : ℕ) : Word :=
  let u := (w.drop (z/4)).take 6
  let a := if z/2%2=1 then (inverseAux t u false).1 else u
  twist (decide (z%2=1)) a

def slot (w : Word) (i : ℕ) := w[i]?.getD 0
def conflict (u v : Word) : Prop :=
  slot u 0 ≠ slot v 0 ∧ slot u 1 = slot v 1 ∧ slot u 2 = slot v 2 ∧
  slot u 3 = slot v 3 ∧ slot u 4 = slot v 4 ∧ slot u 5 ≠ slot v 5
instance (u v : Word) : Decidable (conflict u v) := by unfold conflict;infer_instance

def clash (t : Bool) (w : Word) (x y : ℕ) : Bool :=
  decide (x/4+6 ≤ w.length ∧ y/4+6 ≤ w.length ∧ conflict (six t w x) (six t w y))

def leaf (t : Bool) (w : Word) (q : ℕ) : Bool :=
  let z := q/4
  if q%4=0 then earlier w (z/2%32) (decide (z%2=1)) (z/64)
  else if q%4=1 then clash t w (z%64) (z/64)
  else complete t w z

def check (t : Bool) : ℕ → Word → ℕ → Bool
  | 0,w,q => leaf t w q
  | n+1,w,q =>
    if q%4=3 then
      let m := q/4%65536
      check t n (extend true w false) ((q >>> 18) % (2^m)) &&
      check t n (extend true w true) (q >>> (18+m))
    else leaf t w q

inductive Verified (t : Bool) : ℕ → Word → Prop where
  | block {k w q} : check t k w q = true → Verified t k w
  | fork {k w} : Verified t k (extend true w false) → Verified t k (extend true w true) →
      Verified t (k+1) w

end Twenty.Framed.Trim
