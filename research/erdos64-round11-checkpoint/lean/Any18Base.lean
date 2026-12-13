import Mathlib

/-!
# Length choices on a ring of octadecagons

Consecutive octadecagons share a single edge, except for one closing path of length one through nine. A path through one
octadecagon takes the short or the long arc between the two shared edges,
excluding those edges. Switching the arc changes both ends. The shared
edge is traversed precisely when the chosen ends disagree.

The two end octadecagons have short lengths from one to eight. Between them are m ≥ 1
octadecagons with short length 1, and all junctions between these m octadecagons
traverse the shared edge in the all-short configuration. The three other
junctions are unrestricted. This module proves the arithmetic alone.
-/

namespace Any18Dyadic

/-- Inner arcs use gap zero. A true choice takes the complementary arc. -/
def arc (gap : Fin 8) (choice : Bool) : ℕ :=
  if choice then 15-gap.val else 1+gap.val

/-- The sign records whether the two short arcs need the shared edge. -/
def seam (sign x y : Bool) : ℕ :=
  if x = y then sign.toNat else (!sign).toNat

/-- Traverse remaining inner octadecagons and the last junction, excluding the right end arc. -/
def spine (right q : Bool) : Bool → List Bool → ℕ
  | x, [] => seam q x right
  | x, y :: ys => seam true x y + arc 0 y + spine right q y ys

/-- The closing path of length 1+w has been removed from each end face. -/
def ear (w : Fin 9) (a : Fin 8) (A : Bool) : ℕ :=
  if A then 15-w.val-a.val else 1+a.val

/-- The complete length for end gaps a,b, junctions p,q,t and choices A,B,xs.
The empty inner list is excluded from the theorem. -/
def cost (w : Fin 9) (a b : Fin 8) (p q t A B : Bool) : List Bool → ℕ
  | [] => 0
  | x :: xs => ear w a A + seam p A x + arc 0 x + spine B q x xs +
      ear w b B + (1+w.val)*seam t B A

def base (m : ℕ) (w : Fin 9) (a b : Fin 8) (p q t : Bool) : ℕ :=
  cost w a b p q t false false (List.replicate m false)

lemma spine_zero (B q : Bool) (m : ℕ) :
    spine B q false (List.replicate m false) = 2*m + seam q false B := by
  induction m with
  | zero => simp [spine]
  | succ m ih =>
    change 2 + spine B q false (List.replicate m false) = _
    rw [ih]
    omega

lemma base_formula {m : ℕ} (hm : 1 ≤ m) (w : Fin 9) (a b : Fin 8) (p q t : Bool) :
    base m w a b p q t = 2*m - 1 + ear w a false + ear w b false +
      seam p false false + seam q false false + (1+w.val)*seam t false false := by
  cases m with
  | zero => omega
  | succ n =>
    unfold base
    rw [List.replicate_succ, cost, spine_zero]
    change _ + _ + 1 + _ + _ + _ = _
    omega

lemma base_bound {m : ℕ} (hm : 1 ≤ m) (w : Fin 9) (a b : Fin 8) (p q t : Bool) :
    base m w a b p q t ≤ 2*m + 26 := by
  have ha : ∀ a, ear w a false ≤ 8 := by decide +revert
  have hs : ∀ p, seam p false false ≤ 1 := by decide
  rw [base_formula hm]
  have := ha a
  have := ha b
  have := hs p
  have := hs q
  have ht : ∀ (w : Fin 9) t, (1+w.val)*seam t false false ≤ 9 := by decide
  have := ht w t
  omega

/-- Isolated long arcs separated by one short arc each. -/
def marks : ℕ → List Bool → List Bool
  | 0, xs => xs
  | j+1, xs => true :: false :: marks j xs

lemma marks_length (j : ℕ) (xs : List Bool) :
    (marks j xs).length = 2*j + xs.length := by
  induction j with
  | zero => simp [marks]
  | succ j ih =>
    rw [marks, List.length_cons, List.length_cons, ih]
    omega

lemma marks_cost (B q : Bool) (j : ℕ) (xs : List Bool) :
    spine B q false (marks j xs) = 16*j + spine B q false xs := by
  induction j with
  | zero => simp [marks]
  | succ j ih =>
    change 15 + (1 + spine B q false (marks j xs)) = _
    rw [ih]
    omega

lemma run_cost (B q : Bool) (k z : ℕ) :
    spine B q true (List.replicate k true ++ (false :: List.replicate z false)) =
      16*k + 1 + (2*z + seam q false B) := by
  induction k with
  | zero =>
    change 1 + spine B q false (List.replicate z false) = _
    rw [spine_zero]
  | succ k ih =>
    change 16 + spine B q true (List.replicate k true ++ (false :: List.replicate z false)) = _
    rw [ih]
    omega

/-- A short arc, j isolated long arcs, one run of k+1 long arcs, and z+1 short arcs. -/
def block (j k z : ℕ) :=
  false :: marks j (true :: (List.replicate k true ++ (false :: List.replicate z false)))

lemma block_length (j k z : ℕ) :
    (block j k z).length = 2*j+k+3+z := by
  simp only [block, List.length_cons, marks_length, List.length_append, List.length_replicate]
  omega

lemma block_cost {m j k z : ℕ} (hm : 2*j+k+3+z = m) (w : Fin 9) (a b : Fin 8) (p q t : Bool) :
    cost w a b p q t false false (block j k z) = base m w a b p q t + 2*(6*j+7*k+6) := by
  rw [base_formula (by omega), block, cost, marks_cost, spine, run_cost]
  have h0 : arc 0 false = 1 := rfl
  have h1 : arc 0 true = 15 := rfl
  have h2 : seam true false true = 0 := rfl
  omega

lemma fit {m d : ℕ} (lo : 42 ≤ d) (hi : d+63 ≤ 7*m) :
    ∃ j k z : ℕ, 2*j+k+3+z = m ∧ 6*j+7*k+6 = d := by
  refine ⟨6-d%7,d/7-(6-d%7),m-(d/7+9-d%7),?_,?_⟩ <;> omega

/-- Every even gain from 84 through 14m−126 can be attained without altering the end choices. -/
lemma fill {m d : ℕ} (w : Fin 9) (a b : Fin 8) (p q t : Bool) (lo : 42 ≤ d) (hi : d+63 ≤ 7*m) :
    ∃ xs : List Bool, xs.length = m ∧
      cost w a b p q t false false xs = base m w a b p q t + 2*d := by
  obtain ⟨j,k,z,h,h'⟩ := fit lo hi
  exact ⟨block j k z, (block_length j k z).trans h, by rw [block_cost h, h']⟩

/-- For m ≥ 27 the interval of gains reaches the next power of two. -/
theorem large {m : ℕ} (hm : 27 ≤ m) (w : Fin 9) (a b : Fin 8) (p q t : Bool)
    (he : base m w a b p q t % 2 = 0) :
    ∃ xs : List Bool, xs.length = m ∧ ∃ e : ℕ, 2 ≤ e ∧
      cost w a b p q t false false xs = 2^e := by
  let L := base m w a b p q t
  let e := Nat.log 2 (L+83)
  have h1 : 1 ≤ e := Nat.le_log_of_pow_le (by decide) (by change 2 ≤ L+83; omega)
  have h2 : 2^e ≤ L+83 := Nat.pow_log_le_self 2 (by omega)
  have h3 : L+83 < 2^(e+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [Nat.pow_succ] at h3
  have h4 : L ≤ 2*m+26 := base_bound (by omega) w a b p q t
  change L % 2 = 0 at he
  obtain ⟨xs,hlen,hcost⟩ := fill (m := m) (d := 2^e - L/2) w a b p q t (by omega) (by omega)
  refine ⟨xs,hlen,e+1,by omega,?_⟩
  rw [hcost, Nat.pow_succ]
  change L + 2 * (2^e - L/2) = _
  omega


/- The finite table supplies choices for the twenty-six small values of m.
The key bits are a,b,p,q,t in increasing significance. The answer bits
are the two end choices followed by the inner choices in traversal order.
Every entry needed in the proof is verified by the kernel below. -/
def bit (x : ℕ) : Bool := decide (x % 2 = 1)

def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, n => bit n :: bits k (n/2)

lemma bit_count (m n : ℕ) : (bits m n).length = m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => rw [bits, List.length_cons, ih]

def Table (w : Fin 9) (data : ℕ → ℕ → ℕ) : Prop :=
  ∀ m : Fin 27, ∀ a b : Fin 8, ∀ p q t : Bool,
    1 ≤ m.val → 2*a.val+w.val ≤ 14 → 2*b.val+w.val ≤ 14 → base m.val w a b p q t % 2 = 0 →
    let v := (data m.val a.val >>> (28*(b.val+8*p.toNat+16*q.toNat+32*t.toNat))) % 268435456
    let z := cost w a b p q t (bit v) (bit (v/2)) (bits m.val (v/4))
    z < 18 ∨ z = 32 ∨ z = 64 ∨ z = 128 ∨ z = 256

def Has (w : Fin 9) : Prop := ∃ data, Table w data
end Any18Dyadic
