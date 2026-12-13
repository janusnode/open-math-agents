import LiftSurvivors
import FrameCheck
import G22Tree
/-!
# Short product and prefix tests for 22-letter framed words

Each bit of return phase is checked separately once the word is complete.
The search instructions are data. In particular the checks compare actual
lists and perform the multiplications again in the kernel.
-/
namespace TwentyTwo.Framed.Trim
open TwentyTwo.Labels (Word Letter extend)

def variant (t : Bool) (u : Tagged) (z : ℕ) : Tagged :=
  let a := if z/2%2=1 then inverse t u else u
  let b := if z%2=1 then mirror a else a
  rotate b (z/4)

def lower (u v : Word) (j : ℕ) : Bool := decide
  (j < u.length ∧ j < v.length ∧ u.take j = v.take j ∧
    (u[j]?.getD 0) < (v[j]?.getD 0))

def verdict (t : Bool) (w : Tagged) (z : ℕ) : Bool :=
  !cyclic w ||
    if z%4=0 then bad (Check.run t w w 3 w (z/4))
    else if z%4=1 then lower (variant t w (z/4%128)).1 w.1 (z/512)
    else if z%4=2 then decide (address t (z/4) = some w)
    else decide (w.1.count 0 = 11)

def complete (t : Bool) (v : Word) (z : ℕ) : Bool :=
  decide (v.length=22) &&
    verdict t (v,false) (z%1125899906842624) &&
    verdict t (v,true) (z/1125899906842624)

def earlier (w : Word) (i : ℕ) (e : Bool) (j : ℕ) : Bool :=
  let u := twist e (w.drop i)
  decide (i+j < w.length ∧ u.take j = w.take j ∧
    (u[j]?.getD 0) < (w[j]?.getD 0))

def prev (t : Bool) (u : Word) (i : ℕ) (e : Bool) (j : ℕ) : Bool :=
  decide (i<21) && lower (twist e (inverseAux t (u.take (i+1)) false).1) u j

def eight (t : Bool) (w : Word) (z : ℕ) : Word :=
  let u := (w.drop (z/4)).take 8
  let a := if z/2%2=1 then (inverseAux t u false).1 else u
  twist (decide (z%2=1)) a

def slot (w : Word) (i : ℕ) := w[i]?.getD 0
def conflict (u v : Word) : Prop :=
  slot u 0 ≠ slot v 0 ∧ slot u 1 = slot v 1 ∧ slot u 2 = slot v 2 ∧
  slot u 3 = slot v 3 ∧ slot u 4 = slot v 4 ∧ slot u 5 = slot v 5 ∧
  slot u 6 = slot v 6 ∧ slot u 7 ≠ slot v 7
instance (u v : Word) : Decidable (conflict u v) := by unfold conflict;infer_instance

def clash (t : Bool) (w : Word) (x y : ℕ) : Bool :=
  decide (x/4+8 ≤ w.length ∧ y/4+8 ≤ w.length ∧ conflict (eight t w x) (eight t w y))

def leaf (t : Bool) (w : Word) (q : ℕ) : Bool :=
  let z := q/4
  if q%4=0 then
    if z/4096=0 then earlier w (z/2%32) (decide (z%2=1)) (z/64)
    else prev t w (z/2%32) (decide (z%2=1)) (z/64%64)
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

end TwentyTwo.Framed.Trim
