import G22Rules

/-!
# Tests for a partial word

Among all counterexamples we seek a lexicographically least oriented,
based and labelled example. An incomplete prefix can already reveal a
smaller representative, or two occurrences of a six-letter interval
with both neighbouring letters different. A full word also admits direct
relation checks.
-/

namespace TwentyTwo.Labels
open Fin.NatCast

abbrev Index := Fin 22
abbrev Line := Index → Letter

def slot (z : ℕ) (i : Index) : Index :=
  if z < 22 then (z : Index)+i else (z : Index)-i

def read (w : Word) (i : Index) := w[i.val]?.getD 0

def orient (d : Bool) (l : Line) (z : ℕ) : Line := fun i =>
  if z < 22 then l (slot z i) else back d (l (slot z i))

def earlier (d : Bool) (w : Word) (z : ℕ) (r : Fin 6) (k : Index) : Bool :=
  let v := fun i => perm d r (orient d (read w) z i)
  decide (k.val < w.length ∧ (slot z k).val < w.length ∧ v k < read w k) &&
    (List.range k.val).all fun j =>
      decide ((slot z (j : Index)).val < w.length ∧ v j = read w j)

def eight (w : Word) (z : ℕ) : Bool :=
  decide ((slot z 0).val < w.length ∧ (slot z 1).val < w.length ∧
    (slot z 2).val < w.length ∧ (slot z 3).val < w.length ∧
    (slot z 4).val < w.length ∧ (slot z 5).val < w.length ∧
    (slot z 6).val < w.length ∧ (slot z 7).val < w.length)

def conflict (l m : Line) : Prop := l 0 ≠ m 0 ∧ l 1=m 1 ∧ l 2=m 2 ∧ l 3=m 3 ∧ l 4=m 4 ∧ l 5=m 5 ∧ l 6=m 6 ∧ l 7 ≠ m 7
instance (l m : Line) : Decidable (conflict l m) := by unfold conflict; infer_instance

def clash (d : Bool) (w : Word) (z y : ℕ) : Bool :=
  eight w z && eight w y && decide (conflict (orient d (read w) z) (orient d (read w) y))

abbrev Test := Word → ℕ → Bool

def complete (t : Test) (d : Bool) (w : Word) (z : ℕ) : Bool :=
  decide (w.length=22) &&
    (!cyclic d w || t w z)

def leaf (t : Test) (d : Bool) (w : Word) (q : ℕ) : Bool :=
  let z := q/4
  if q%4 = 0 then earlier d w (z%44) ⟨z/44%6, by omega⟩ ⟨z/264%22, by omega⟩
  else if q%4 = 1 then clash d w (z%44) (z/44)
  else complete t d w z

def extend (d : Bool) (w : Word) (b : Bool) : Word :=
  w ++ [next d (w.getLastD 0) b]

/-- A binary tree stored as one natural number. The length field
at each fork locates the two independent subtree certificates. -/
def check (t : Test) (d : Bool) : ℕ → Word → ℕ → Bool
  | 0,w,q => leaf t d w q
  | n+1,w,q =>
    if q%4 = 3 then
      let m := q/4%65536
      check t d n (extend d w false) ((q >>> 18) % (2^m)) &&
      check t d n (extend d w true) (q >>> (18+m))
    else leaf t d w q

/-- Join small checked subtrees without decoding a single giant number. -/
inductive Verified (test : Test) (d : Bool) : ℕ → Word → Prop where
  | block {k w q} : check test d k w q = true → Verified test d k w
  | fork {k w} : Verified test d k (extend d w false) → Verified test d k (extend d w true) →
      Verified test d (k+1) w

end TwentyTwo.Labels
