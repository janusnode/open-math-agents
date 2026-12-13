import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.Ring.Fin
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Tauto
/-!
# A local girth-twenty criterion without symmetry or bipartiteness

Let a finite cubic graph of girth twenty carry a perfect matching.
Suppose every 20-cycle alternates between matching and nonmatching
edges. Suppose also that every path of seven alternating edges beginning
and ending with a nonmatching edge lies on a 20-cycle. The graph then
contains a cycle of length 32 or 128.

A slot is one of the ten matching edges of an oriented 20-cycle.
Around each slot of a chosen central cycle, construct four exterior
cycles with controlled intersections. A signed contact records both
possible orientations when neighboring cycles meet. By joining three
arcs in eight possible ways we bound the contacts at every relevant
distance. Select disjoint exterior cycles in slot order 0,5,1,4,2,3.
Attaching them to the central cycle gives 20+6·18=128 edges.

All tables and bounds are checked by kernel reduction.
-/
section
/-!
# Twenty geometry, incidence and transport

Adapted for 20-cycles by @janusnode from the dodecagon code by @longvvy.
Source: https://github.com/lefttosolve2/open-math-agents/pull/272625
Original head 0895210aa5ccb06d2943a73f623c0ea1ba27fa75. Apache 2.0.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Twenty
variable {V : Type} {G : SimpleGraph V}

abbrev Ring (V : Type) := Fin 20 → V

structure Good (G : SimpleGraph V) (c : Ring V) : Prop where
  inj : Injective c
  step : ∀ i, G.Adj (c i) (c (i+1))

def Girth (G : SimpleGraph V) := ∀ n : ℕ, 3 ≤ n → n < 20 → ¬cycleGraph n ⊑ G

lemma makeCycle {n : ℕ} [NeZero n] (c : Fin n → V) (hi : Injective c)
    (hs : ∀ i, G.Adj (c i) (c (i+1))) : cycleGraph n ⊑ G := by
  refine ⟨{ toHom := {toFun := c, map_rel' := ?_}, injective' := hi }⟩
  intro i j hij
  obtain _|_|n := n
  · exact (NeZero.ne 0 rfl).elim
  · exact (hij.ne (Fin.ext (by omega : i.val=j.val))).elim
  rw [cycleGraph_adj] at hij
  rcases hij with hij | hij
  · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact (hs j).symm
  · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact hs i

structure Path (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Prop where
  step : ∀ i, i < n → G.Adj (p i) (p (i+1))
  nb : ∀ i, i+1 < n → p i ≠ p (i+2)

lemma Path.ne (hg : Girth G) {n : ℕ} {p : ℕ → V} (hp : Path G p n)
    (hn : 0 < n) (h : n < 20) : p 0 ≠ p n := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    intro he
    have h3 : 3 ≤ n := by
      by_contra! hh
      interval_cases n
      · exact (hp.step 0 (by decide)).ne he
      · exact hp.nb 0 (by decide) he
    have : NeZero n := ⟨by omega⟩
    have hdiff (i j : Fin n) (hij : i.val < j.val) : p i.val ≠ p j.val := by
      have hq : Path G (fun k => p (i.val+k)) (j.val-i.val) := by
        constructor
        · intro k hk
          exact hp.step (i.val+k) (by omega)
        · intro k hk
          exact hp.nb (i.val+k) (by omega)
      simpa only [Nat.add_zero, Nat.add_sub_of_le hij.le] using
        ih _ (by omega) hq (by omega) (by omega)
    apply hg n h3 h
    apply makeCycle (fun i => p i.val)
    · intro i j hij
      rcases lt_trichotomy i.val j.val with hlt|heq|hgt
      · exact (hdiff i j hlt hij).elim
      · exact Fin.ext heq
      · exact (hdiff j i hgt hij.symm).elim
    · intro i
      have ht := hp.step i.val i.isLt
      rw [Fin.val_add, show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt (show 1 < n by omega)]
      by_cases hc : i.val + 1 < n
      · rwa [Nat.mod_eq_of_lt hc]
      · have hh : i.val+1=n := by omega
        rw [hh, Nat.mod_self, he]
        rwa [hh] at ht

lemma Path.fork (hg : Girth G) {p q : ℕ → V} {m n : ℕ}
    (hp : Path G p m) (hq : Path G q n) (h0 : p 0 = q 0)
    (hd : p 1 ≠ q 1) (hm : 0 < m) (hn : 0 < n) (hl : m+n < 20) : p m ≠ q n := by
  let f := fun i => if i < m then p (m-i) else q (i-m)
  have h1 (i) (hi : i ≤ m) : f i = p (m-i) := by
    rcases hi.eq_or_lt with rfl|hh
    · simp [f,h0]
    · simp [f,hh]
  have h2 (i) (hi : m ≤ i) : f i = q (i-m) := by simp [f, not_lt.mpr hi]
  have hf : Path G f (m+n) := by
    constructor
    · intro i hi
      by_cases h : i < m
      · rw [h1 i h.le, h1 (i+1) h, show m-i = m-(i+1)+1 by omega]
        exact (hp.step _ (by omega)).symm
      · rw [h2 i (by omega), h2 (i+1) (by omega), show i+1-m=i-m+1 by omega]
        exact hq.step _ (by omega)
    · intro i hi
      by_cases h : i+2 ≤ m
      · rw [h1 i (by omega), h1 (i+2) h, show m-i = m-(i+2)+2 by omega]
        exact (hp.nb _ (by omega)).symm
      by_cases h' : m ≤ i
      · rw [h2 i h', h2 (i+2) (by omega), show i+2-m=i-m+2 by omega]
        exact hq.nb _ (by omega)
      rw [h1 i (by omega), h2 (i+2) (by omega), show m-i=1 by omega, show i+2-m=1 by omega]
      exact hd
  simpa only [h1 0 (by omega), h2 (m+n) (by omega), Nat.sub_zero, Nat.add_sub_cancel_left]
    using hf.ne hg (by omega) hl

def flip (c : Ring V) : Ring V := fun i => c (-i)
def shift (c : Ring V) : Ring V := fun i => c (i+1)
def rev (c : Ring V) : Ring V := fun i => c (1-i)
lemma Good.flip {c : Ring V} (h : Good G c) : Good G (flip c) := by
  refine ⟨h.inj.comp neg_injective, fun i => ?_⟩
  simpa [Twenty.flip, neg_add, add_comm, add_left_comm, add_assoc] using (h.step (-(i+1))).symm
lemma Good.shift {c : Ring V} (h : Good G c) : Good G (shift c) :=
  ⟨h.inj.comp (add_left_injective 1), fun i => h.step (i+1)⟩
lemma Good.rev {c : Ring V} (h : Good G c) : Good G (rev c) := by
  unfold Twenty.rev
  simp_rw [sub_eq_neg_add]
  exact h.shift.flip
lemma Good.path {c : Ring V} (h : Good G c) (n : ℕ) :
    Path G (fun i => c (i : Fin 20)) n := by
  constructor
  · intro i _
    simpa using h.step (i : Fin 20)
  · intro i _ he
    have := h.inj he
    simp at this

variable {a b c : Ring V}

lemma Good.apart (ha : Good G a) (hb : Good G b) (hg : Girth G)
    (h0 : a 0 = b 0) (h1 : a 1 ≠ b 1) (i j : Fin 20)
    (hi : i ≠ 0) (hj : j ≠ 0) (hl : i.val+j.val < 20) : a i ≠ b j := by
  have h := Path.fork hg (ha.path i.val) (hb.path j.val) (by simpa) (by simpa)
    (by omega) (by omega) hl
  simpa using h

lemma Good.separate (ha : Good G a) (hb : Good G b) (hg : Girth G)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 ≠ b 2) (h9 : a 19 ≠ b 19)
    (i j : Fin 20) (he : a i = b j) : i = 0 ∨ i = 1 := by
  by_contra! hi
  have hj : j ≠ 0 ∧ j ≠ 1 := by
    constructor
    · rintro rfl
      exact hi.1 (ha.inj (he.trans h0.symm))
    · rintro rfl
      exact hi.2 (ha.inj (he.trans h1.symm))
  by_cases h : i.val + j.val < 22
  · have hh : ∀ i j : Fin 20, i ≠ 0 → i ≠ 1 → j ≠ 0 → j ≠ 1 → i.val+j.val < 22 →
        i-1 ≠ 0 ∧ j-1 ≠ 0 ∧ (i-1).val+(j-1).val < 20 := by decide
    obtain ⟨h3,h4,h5⟩ := hh i j hi.1 hi.2 hj.1 hj.2 h
    exact ha.shift.apart hb.shift hg h1 h2 (i-1) (j-1) h3 h4 h5 (by simpa [Twenty.shift] using he)
  · have hh : ∀ i j : Fin 20, i ≠ 0 → j ≠ 0 → 22 ≤ i.val+j.val →
        -i ≠ 0 ∧ -j ≠ 0 ∧ (-i).val+(-j).val < 20 := by decide
    obtain ⟨h3,h4,h5⟩ := hh i j hi.1 hj.1 (by omega)
    exact ha.flip.apart hb.flip hg h0 h9 (-i) (-j) h3 h4 h5 (by simpa [Twenty.flip] using he)

lemma shortRing {n : ℕ} [NeZero n] (hg : Girth G) (f : Fin n → V)
    (hs : ∀ i, G.Adj (f i) (f (i+1))) (ht : ∀ i, f i ≠ f (i+2))
    (hl : ∀ i j : Fin n, i ≠ j → (j-i).val < 20 ∨ (i-j).val < 20) : Injective f := by
  have aux (i j : Fin n) (hne : i ≠ j) (h : (j-i).val < 20) : f i ≠ f j := by
    have hp : Path G (fun k => f (i + (k : Fin n))) (j-i).val := by
      constructor
      · intro k _
        simpa [add_assoc] using hs (i+k)
      · intro k _
        simpa [add_assoc] using ht (i+k)
    have hpos : 0 < (j-i).val := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr hne.symm)
    simpa [add_comm i] using hp.ne hg hpos h
  intro i j he
  by_contra hn
  rcases hl i j hn with h|h
  · exact aux i j hn h he
  · exact aux j i (Ne.symm hn) h he.symm

section LocalDegree
variable [Fintype V] [DecidableRel G.Adj]

lemma three (hd : ∀ v, G.degree v = 3) {x u v w z : V}
    (hu : G.Adj x u) (hv : G.Adj x v) (hw : G.Adj x w) (hz : G.Adj x z)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : z = u ∨ z = v ∨ z = w := by
  have h : ({u,v,w} : Finset V) = G.neighborFinset x := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hu, hv, hw]
    · rw [G.card_neighborFinset_eq_degree, hd]
      simp [huv, huw, hvw]
  have hh : z ∈ ({u,v,w} : Finset V) := h.symm ▸ (G.mem_neighborFinset x z).mpr hz
  simpa using hh

lemma fourth (hd : ∀ v, G.degree v = 3) {x u v : V}
    (_hu : G.Adj x u) (_hv : G.Adj x v) (hne : u ≠ v) :
    ∃ w, G.Adj x w ∧ u ≠ w ∧ v ≠ w := by
  by_contra! hn
  have h : G.neighborFinset x ⊆ ({u,v} : Finset V) := by
    intro z hz
    by_cases hh : u = z
    · simp [hh]
    · simp [hn z ((G.mem_neighborFinset x z).mp hz) hh]
  have := card_le_card h
  rw [G.card_neighborFinset_eq_degree, hd] at this
  simp [hne] at this

end LocalDegree
end Twenty
end

section
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Twenty
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {x y u v w : V}

def atIndex (c : Ring V) (i : Fin 20) : Ring V := fun j => c (j+i)

lemma Good.atIndex (h : Good G c) (i : Fin 20) : Good G (Twenty.atIndex c i) :=
  ⟨h.inj.comp (add_left_injective i), fun j => by
    simpa only [Twenty.atIndex, add_right_comm j 1 i] using h.step (j+i)⟩

lemma Good.map (h : Good G c) (g : G ≃g G) : Good G (g ∘ c) :=
  ⟨g.injective.comp h.inj, fun i => g.map_rel_iff.mpr (h.step i)⟩

end Twenty
end

section
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Twenty.Any
variable {V : Type} {G : SimpleGraph V}

structure Face (G : SimpleGraph V) where
  c : Ring V
  ok : Good G c

def Face.car (A : Face G) := Set.range A.c

lemma Face.mem (A : Face G) (i : Fin 20) : A.c i ∈ A.car := ⟨i,rfl⟩

lemma rot_range (a : Ring V) (i : Fin 20) : Set.range (atIndex a i) = Set.range a := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j+i,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j-i,by simp [atIndex]⟩

lemma flip_range (a : Ring V) : Set.range (flip a) = Set.range a := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨-j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨-j,by simp [flip]⟩

end Twenty.Any
end

section
/-!
# Gluing half-open simple paths

Every route owns its initial vertex and omits its terminal vertex from its
support. A circular list of routes with disjoint supports therefore yields
a simple cycle, whether or not a junction traverses a matching edge.
-/
open SimpleGraph Function Finset
open scoped Classical
namespace Twenty.Any
variable {V : Type} {G : SimpleGraph V}

structure Route (G : SimpleGraph V) where
  n : ℕ
  v : ℕ → V
  pos : 1 ≤ n
  step : ∀ i, i < n → G.Adj (v i) (v (i+1))
  inj : ∀ i j, i < n → j < n → v i = v j → i = j

def Route.sees (P : Route G) (x : V) : Prop := ∃ i, i < P.n ∧ P.v i = x
def Route.last (P : Route G) := P.v P.n

lemma Route.first (P : Route G) : P.sees (P.v 0) := ⟨0,P.pos,rfl⟩

lemma two_routes (A B : Route G) (h : A.last = B.v 0)
    (apart : ∀ x, A.sees x → ¬ B.sees x) :
    ∃ P : Route G, P.n = A.n+B.n ∧ P.v 0 = A.v 0 ∧ P.v 1 = A.v 1 ∧
      P.last = B.last ∧ ∀ x, P.sees x ↔ A.sees x ∨ B.sees x := by
  let v := fun i => if i < A.n then A.v i else B.v (i-A.n)
  have ha (i : ℕ) (hi : i ≤ A.n) : v i = A.v i := by
    rcases hi.eq_or_lt with rfl|hlt
    · simp [v,← h,Route.last]
    · simp [v,hlt]
  have hb (i : ℕ) (hi : A.n ≤ i) : v i = B.v (i-A.n) :=
    if_neg (not_lt.mpr hi)
  have hA := A.pos
  have hB := B.pos
  have hs (i : ℕ) (hi : i < A.n+B.n) : G.Adj (v i) (v (i+1)) := by
    by_cases h' : i < A.n
    · rw [ha i h'.le,ha _ h']
      exact A.step i h'
    rw [hb i (by omega),hb _ (by omega),show i+1-A.n=i-A.n+1 by omega]
    exact B.step _ (by omega)
  have hmix (i j : ℕ) (hi : i < A.n) (hj : A.n ≤ j) (he : j < A.n+B.n) : v i ≠ v j := by
    rw [ha _ hi.le,hb _ hj]
    exact fun eq => apart (A.v i) ⟨i,hi,rfl⟩ ⟨j-A.n,by omega,eq.symm⟩
  have hinj (i j : ℕ) (hi : i < A.n+B.n) (hj : j < A.n+B.n) (he : v i = v j) : i = j := by
    by_cases h1 : i < A.n <;> by_cases h2 : j < A.n
    · rw [ha _ h1.le,ha _ h2.le] at he
      exact A.inj i j h1 h2 he
    · exact (hmix i j h1 (by omega) hj he).elim
    · exact (hmix j i h2 (by omega) hi he.symm).elim
    · rw [hb i (by omega),hb j (by omega)] at he
      have := B.inj _ _ (by omega) (by omega) he
      omega
  let P : Route G := ⟨A.n+B.n,v,by omega,hs,hinj⟩
  refine ⟨P,rfl,ha 0 (by omega),ha 1 hA,?_,?_⟩
  · change v (A.n+B.n) = B.v B.n
    rw [hb _ (by omega),Nat.add_sub_cancel_left]
  · intro x
    change (∃ i, i < A.n+B.n ∧ v i = x) ↔ _
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases he : i < A.n
      · exact Or.inl ⟨i,he,(ha i he.le).symm⟩
      · exact Or.inr ⟨i-A.n,by omega,(hb i (by omega)).symm⟩
    · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
      · exact ⟨i,by omega,ha i hi.le⟩
      · exact ⟨A.n+i,by omega,by rw [hb _ (by omega),Nat.add_sub_cancel_left]⟩

lemma join_routes (f : ℕ → Route G) (n : ℕ)
    (next : ∀ i, i < n → (f i).last = (f (i+1)).v 0)
    (apart : ∀ i j, i < j → j ≤ n → ∀ x, (f i).sees x → ¬ (f j).sees x) :
    ∃ P : Route G, P.n = ∑ i ∈ range (n+1), (f i).n ∧ P.v 0 = (f 0).v 0 ∧
      P.v 1 = (f 0).v 1 ∧ P.last = (f n).last ∧
      ∀ x, P.sees x ↔ ∃ i, i ≤ n ∧ (f i).sees x := by
  induction n with
  | zero => exact ⟨f 0,by simp,rfl,rfl,rfl,fun x => by simp⟩
  | succ n ih =>
    obtain ⟨A,hn,h0,h1,he,hv⟩ := ih (fun i hi => next i (by omega))
      (fun i j hij hj => apart i j hij (by omega))
    have hd (x : V) (hx : A.sees x) : ¬ (f (n+1)).sees x := by
      obtain ⟨i,hi,hx⟩ := (hv x).mp hx
      exact apart i _ (by omega) le_rfl x hx
    obtain ⟨P,hP,hP0,hP1,hPe,hPv⟩ :=
      two_routes A (f (n+1)) (he.trans (next n (Nat.lt_succ_self n))) hd
    refine ⟨P,by rw [sum_range_succ,hP,hn],hP0.trans h0,hP1.trans h1,hPe,?_⟩
    intro x
    rw [hPv,hv]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n+1,le_rfl,h⟩
    · rintro ⟨i,hi,h⟩
      rcases hi.eq_or_lt with rfl|hl
      · exact Or.inr h
      · exact Or.inl ⟨i,by omega,h⟩

lemma Route.wrap (P : Route G) (h : P.last = P.v 0) {n : ℕ} [NeZero n]
    (eq : P.n = n) (hn : 2 ≤ n) :
    ∃ c : Fin n → V, Injective c ∧ (∀ i, G.Adj (c i) (c (i+1))) ∧
      c 0 = P.v 0 ∧ c 1 = P.v 1 ∧ ∀ x, P.sees x → x ∈ Set.range c := by
  refine ⟨fun i => P.v i.val,?_,?_,rfl,?_,?_⟩
  · intro i j he
    exact Fin.ext (P.inj i.val j.val (by omega) (by omega) he)
  · intro i
    have hi := P.step i.val (by omega)
    change G.Adj (P.v i.val) (P.v (i+1).val)
    rw [Fin.val_add, show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt hn]
    by_cases hc : i.val+1 < n
    · rwa [Nat.mod_eq_of_lt hc]
    · rw [show i.val+1 = n by omega,Nat.mod_self]
      rw [show i.val+1 = P.n by omega] at hi
      exact (show P.v P.n = P.v 0 from h) ▸ hi
  · exact congrArg P.v (show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt hn)
  · rintro x ⟨i,hi,rfl⟩
    exact ⟨⟨i,by omega⟩,rfl⟩

lemma Route.cycle (P : Route G) (h : P.last = P.v 0) (hn : 3 ≤ P.n) :
    cycleGraph P.n ⊑ G := by
  let : NeZero P.n := ⟨by omega⟩
  obtain ⟨c,hi,hs,_⟩ := P.wrap h rfl (by omega)
  exact makeCycle c hi hs

end Twenty.Any
end

section
/-!
# Attaching one 20-cycle to a simple closed route

Replace an exposed edge of the route by the other nineteen edges of
a face. If the new face meets the route only at the two ends of this
edge, the resulting closed route is simple. All other boundary edges
remain exposed, so insertions can branch as well as extend a chain.
-/
open SimpleGraph
open Fin.NatCast
namespace Twenty.Any
variable {V : Type} {G : SimpleGraph V}

def Route.edge (P : Route G) (x y : V) : Prop :=
  ∃ i, i < P.n ∧ (P.v i=x ∧ P.v (i+1)=y ∨ P.v i=y ∧ P.v (i+1)=x)

lemma Route.edge_symm {P : Route G} {x y : V} (h : P.edge x y) : P.edge y x := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨i,hi,e.symm⟩

/-- Pairwise equality in either orientation. -/
def Same (x y a b : V) := (x=a ∧ y=b) ∨ (x=b ∧ y=a)

private theorem attach (P : Route G) (hp : P.last=P.v 0) (A : Face G)
    (i : ℕ) (hi : i < P.n) (h0 : P.v i=A.c 0) (h1 : P.v (i+1)=A.c 1)
    (sep : ∀ x, P.sees x → x ∈ A.car → x=A.c 0 ∨ x=A.c 1) :
    ∃ Q : Route G, Q.n=P.n+18 ∧ Q.last=Q.v 0 ∧
      (∀ x, Q.sees x → P.sees x ∨ x ∈ A.car) ∧
      (∀ x y, P.edge x y → ¬Same x y (A.c 0) (A.c 1) → Q.edge x y) ∧
      ∀ k : Fin 20, k ≠ 0 → Q.edge (A.c k) (A.c (k+1)) := by
  let f := fun j => if j ≤ i then P.v j else if j < i+19 then A.c (-↑(j-i : ℕ)) else P.v (j-18)
  have left (j : ℕ) (hj : j ≤ i) : f j=P.v j := if_pos hj
  have right (j : ℕ) (hj : i+19 ≤ j) : f j=P.v (j-18) := by
    simp [f,show ¬ j ≤ i by omega,not_lt.mpr hj]
  have mid (j : ℕ) (hj : i ≤ j) (hj' : j ≤ i+19) : f j=A.c (-↑(j-i : ℕ)) := by
    by_cases h : j=i
    · rw [h,left i le_rfl,h0,Nat.sub_self,Nat.cast_zero,neg_zero]
    by_cases h' : j=i+19
    · rw [h',right _ le_rfl,show i+19-18=i+1 by omega,h1,Nat.add_sub_cancel_left]
      rfl
    simp [f,show ¬j ≤ i by omega,show j < i+19 by omega]
  have steps (j : ℕ) (hj : j < P.n+18) : G.Adj (f j) (f (j+1)) := by
    by_cases h : j < i
    · rw [left _ h.le,left _ h]
      exact P.step _ (by omega)
    by_cases h' : i+19 ≤ j
    · rw [right _ h',right _ (by omega),show j+1-18=j-18+1 by omega]
      exact P.step _ (by omega)
    rw [mid _ (by omega) (by omega),mid _ (by omega) (by omega),
      show j+1-i=j-i+1 by omega,Nat.cast_succ]
    exact A.ok.flip.step _
  have privatePt (j : ℕ) (hj : i<j) (hj' : j < i+19) : ¬ P.sees (f j) := by
    rw [mid _ hj.le hj'.le]
    intro h
    have avoid : ∀ k : Fin 20, 1 ≤ k.val → k.val ≤ 18 → -k ≠ 0 ∧ -k ≠ 1 := by decide
    have hval : ((↑(j-i:ℕ) : Fin 20)).val=j-i := by
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    have hh := avoid (↑(j-i:ℕ)) (by omega) (by omega)
    rcases sep _ h (A.mem _) with e|e
    · exact hh.1 (A.ok.inj e)
    · exact hh.2 (A.ok.inj e)
  have diff (j k : ℕ) (hj : j<k) (hk : k<P.n+18) : f j ≠ f k := by
    intro e
    by_cases h : j ≤ i
    · rw [left _ h] at e
      by_cases h' : k ≤ i
      · rw [left _ h'] at e
        exact hj.ne (P.inj _ _ (by omega) (by omega) e)
      by_cases h'' : k < i+19
      · exact privatePt k (by omega) h'' ⟨j,by omega,e⟩
      rw [right _ (by omega)] at e
      have := P.inj _ _ (by omega) (by omega) e
      omega
    by_cases h' : i+19 ≤ k
    · rw [right _ h'] at e
      by_cases h'' : j < i+19
      · exact privatePt j (by omega) h'' ⟨k-18,by omega,e.symm⟩
      rw [right _ (by omega)] at e
      have := P.inj _ _ (by omega) (by omega) e
      omega
    rw [mid _ (by omega) (by omega),mid _ (by omega) (by omega)] at e
    have hh := congrArg Fin.val (neg_injective (A.ok.inj e))
    rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : j-i < 20),
      Nat.mod_eq_of_lt (by omega : k-i < 20)] at hh
    omega
  have hinj (j k : ℕ) (hj : j<P.n+18) (hk : k<P.n+18) (e : f j=f k) : j=k := by
    rcases lt_trichotomy j k with h|h|h
    · exact (diff j k h hk e).elim
    · exact h
    · exact (diff k j h hj e.symm).elim
  let Q : Route G := ⟨P.n+18,f,by omega,steps,hinj⟩
  refine ⟨Q,rfl,?_,?_,?_,?_⟩
  · change f (P.n+18) = f 0
    rw [right _ (by omega),Nat.add_sub_cancel,left _ (by omega)]
    exact hp
  · rintro _ ⟨j,hj,rfl⟩
    change j<P.n+18 at hj
    change P.sees (f j) ∨ f j ∈ A.car
    by_cases h : j ≤ i
    · exact Or.inl ⟨j,by omega,(left j h).symm⟩
    by_cases h' : i+19 ≤ j
    · exact Or.inl ⟨j-18,by omega,(right j h').symm⟩
    rw [mid _ (by omega) (by omega)]
    exact Or.inr (A.mem _)
  · rintro x y ⟨j,hj,hxy⟩ hn
    rcases lt_trichotomy j i with h|h|h
    · refine ⟨j,show j<P.n+18 by omega,?_⟩
      change f j=x ∧ f (j+1)=y ∨ f j=y ∧ f (j+1)=x
      rwa [left _ h.le,left _ h]
    · rw [h,h0,h1] at hxy
      exact (hn (by unfold Same;tauto)).elim
    · refine ⟨j+18,show j+18<P.n+18 by omega,?_⟩
      change f (j+18)=x ∧ f (j+18+1)=y ∨ f (j+18)=y ∧ f (j+18+1)=x
      rwa [right _ (by omega),right _ (by omega),Nat.add_sub_cancel,show j+18+1-18=j+1 by omega]
  · intro k hk
    let t := 19-k.val
    have ht : t ≤ 18 := by unfold t; omega
    have he : -(↑t:Fin 20)=k+1 ∧ -(↑(t+1):Fin 20)=k :=
      (by decide : ∀ k : Fin 20, k≠0 →
        -(↑(19-k.val:ℕ):Fin 20)=k+1 ∧ -(↑(19-k.val+1:ℕ):Fin 20)=k) k hk
    refine ⟨i+t,show i+t<P.n+18 by omega,Or.inr ?_⟩
    change f (i+t)=A.c (k+1) ∧ f (i+t+1)=A.c k
    rw [mid _ (by omega) (by omega),mid _ (by omega) (by omega),Nat.add_sub_cancel_left,
      show i+t+1-i=t+1 by omega,he.1,he.2]
    exact ⟨rfl,rfl⟩

theorem Route.attach (P : Route G) (hp : P.last=P.v 0) (A : Face G)
    (e : P.edge (A.c 0) (A.c 1))
    (sep : ∀ x, P.sees x → x ∈ A.car → x=A.c 0 ∨ x=A.c 1) :
    ∃ Q : Route G, Q.n=P.n+18 ∧ Q.last=Q.v 0 ∧
      (∀ x, Q.sees x → P.sees x ∨ x ∈ A.car) ∧
      (∀ x y, P.edge x y → ¬Same x y (A.c 0) (A.c 1) → Q.edge x y) ∧
      ∀ k : Fin 20, k ≠ 0 → Q.edge (A.c k) (A.c (k+1)) := by
  obtain ⟨i,hi,⟨h0,h1⟩|⟨h0,h1⟩⟩ := e
  · exact Twenty.Any.attach P hp A i hi h0 h1 sep
  let B : Face G := ⟨_, A.ok.rev⟩
  have car (x : V) (hx : x ∈ B.car) : x ∈ A.car := by
    obtain ⟨j,rfl⟩ := hx
    exact A.mem (1-j)
  obtain ⟨Q,hQ,hc,hv,ho,hn⟩ := Twenty.Any.attach P hp B i hi h0 h1
    (fun x h h' => (sep x h (car x h')).symm)
  refine ⟨Q,hQ,hc,fun x h => (hv x h).imp_right (car x),?_,?_⟩
  · intro x y exy h
    exact ho x y exy (fun e => h (Or.symm e))
  · intro k hk
    have h := Route.edge_symm (hn (-k) (neg_ne_zero.mpr hk))
    change Q.edge (A.c (1-(-k+1))) (A.c (1- -k)) at h
    simpa [add_comm] using h

end Twenty.Any
end

section
/-!
# A tree of seven 20-cycles gives a 128-cycle

The faces may branch. Each new face is numbered starting at the one
edge where it meets a preceding face, called its parent, and must avoid
all other earlier faces. No restriction is placed on the position or
orientation of that edge within the parent.
-/
open SimpleGraph
open Fin.NatCast
namespace Twenty.Any
variable {V : Type} {G : SimpleGraph V} {n m : ℕ} {f : ℕ → Face G}

def Tree (f : ℕ → Face G) (n : ℕ) := ∀ j, j < n →
  ∃ i, i ≤ j ∧ ∃ k : Fin 20,
    Same ((f i).c k) ((f i).c (k+1)) ((f (j+1)).c 0) ((f (j+1)).c 1) ∧
    ∀ l, l ≤ j → ∀ x, x ∈ (f l).car → x ∈ (f (j+1)).car →
      l=i ∧ (x=(f (j+1)).c 0 ∨ x=(f (j+1)).c 1)

theorem Tree.border (h : Tree f n) :
    ∃ Q : Route G, Q.n=20+18*n ∧ Q.last=Q.v 0 ∧
      (∀ x, Q.sees x → ∃ i, i ≤ n ∧ x ∈ (f i).car) ∧
      ∀ i, i ≤ n → ∀ k, (∀ j, j ≤ n → j ≠ i → (f i).c k ∉ (f j).car) →
        Q.edge ((f i).c k) ((f i).c (k+1)) := by
  induction n with
  | zero =>
    let A := f 0
    let Q : Route G := {
      n := 20
      pos := by decide
      v := fun j => A.c (↑j)
      step := (A.ok.path 20).step
      inj := by
        intro i j hi hj he
        have ht := congrArg Fin.val (A.ok.inj he)
        simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using ht
    }
    refine ⟨Q,rfl,congrArg A.c (by decide : ((20:ℕ):Fin 20)=↑(0:ℕ)),?_,?_⟩
    · rintro _ ⟨j,_,rfl⟩
      exact ⟨0,le_rfl,A.mem _⟩
    · intro i hi k _
      rw [show i=0 by omega]
      refine ⟨k.val,k.isLt,Or.inl ?_⟩
      change A.c (↑k.val)=A.c k ∧ A.c (↑(k.val+1 : ℕ))=A.c (k+1)
      simp
  | succ n ih =>
    obtain ⟨P,hP,hc,hv,he⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨i,hi,k,hs,ht⟩ := h n (by omega)
    let A := f (n+1)
    have hy : (f i).c k ∈ A.car := by
      rcases hs with ⟨e,_⟩|⟨e,_⟩
      · rw [e];exact A.mem 0
      · rw [e];exact A.mem 1
    have hp := he i hi k (fun j hj hn hj' =>
      hn (ht j hj _ hj' hy).1)
    have edge : P.edge (A.c 0) (A.c 1) := by
      rcases hs with ⟨e,t⟩|⟨e,t⟩ <;> rw [e,t] at hp
      · exact hp
      · exact Route.edge_symm hp
    have sep (x : V) (hx : P.sees x) (hx' : x ∈ A.car) : x=A.c 0 ∨ x=A.c 1 := by
      obtain ⟨j,hj,hj'⟩ := hv x hx
      exact (ht j hj x hj' hx').2
    obtain ⟨Q,hQ,hclose,hseen,hkeep,hnew⟩ := P.attach hc A edge sep
    refine ⟨Q,by omega,hclose,?_,?_⟩
    · intro x hx
      rcases hseen x hx with hp'|ha
      · obtain ⟨j,hj,hx'⟩ := hv x hp'
        exact ⟨j,by omega,hx'⟩
      · exact ⟨n+1,le_rfl,ha⟩
    · intro j hj t hpriv
      by_cases h : j=n+1
      · subst j
        apply hnew
        rintro rfl
        apply hpriv i (by omega) (by omega)
        rcases hs with ⟨e,_⟩|⟨_,e⟩ <;> rw [← e] <;> exact (f i).mem _
      apply hkeep _ _ (he j (by omega) t (fun l hl => hpriv l (by omega)))
      have hn := hpriv (n+1) le_rfl (by omega)
      rintro (⟨e,_⟩|⟨e,_⟩) <;> apply hn <;> rw [e] <;> exact A.mem _

theorem Tree.perimeter (h : Tree f n) : cycleGraph (20+18*n) ⊑ G := by
  obtain ⟨Q,hQ,hc,_⟩ := h.border
  rw [← hQ]
  exact Q.cycle hc (by omega)

theorem Tree.seven (h : Tree f 6) : cycleGraph 128 ⊑ G := h.perimeter

end Twenty.Any
end

section
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Twenty.Halo
open Any
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}

lemma stepPrev (h : Good G c) (i : Fin 20) : G.Adj (c i) (c (i-1)) := by
  simpa using (h.step (i-1)).symm

def Meets (a b : Ring V) := ∃ x, x ∈ Set.range a ∧ x ∈ Set.range b

lemma Meets.symm (h : Meets a b) : Meets b a := by
  obtain ⟨x,p,q⟩ := h
  exact ⟨x,q,p⟩

variable [Fintype V] [DecidableRel G.Adj]
lemma third {x u v w z : V} (hd : ∀ x, G.degree x=3)
    (hu : G.Adj x u) (hv : G.Adj x v) (hw : G.Adj x w) (hz : G.Adj x z)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w) (huz : u≠z) (hvz : v≠z) : w=z :=
  ((three hd hu hv hw hz huv huw hvw).resolve_left huz.symm).resolve_left hvz.symm |>.symm

end Twenty.Halo
end

section
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace Twenty.Any
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]


omit [Fintype V] [DecidableRel G.Adj] in
lemma first_entrance (A B : Face G) (hne : ¬ A.car ⊆ B.car)
    (hm : ∃ x, x ∈ A.car ∧ x ∈ B.car) :
    ∃ i : Fin 20, A.c i ∈ B.car ∧ A.c (i-1) ∉ B.car := by
  by_contra! h
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := hm
  have go (n : ℕ) : A.c (i-↑n) ∈ B.car := by
    induction n with
    | zero => simpa using hi
    | succ n ih =>
      rw [Nat.cast_succ,← sub_sub]
      exact h _ ih
  apply hne
  rintro _ ⟨j,rfl⟩
  simpa using go (i-j).val

end Twenty.Any
end

section
/-!
# An alternating 20-cycle as ten matching slots

Slot i comprises the two vertices at positions 2i and 2i+1. Contacts
record an aligned interval consisting of m slots. The final edge of
one slot and the first edge of the next are separated by a single
nonmatching edge.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Any Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a b c : Ring V}

def Alternates (G : SimpleGraph V) (M : V → V) :=
  ∀ c, Good G c → ∀ i, c (i+1)=M (c i) ↔ c (i+2) ≠ M (c (i+1))

structure Rules (G : SimpleGraph V) (M : V → V) [Fintype V] [DecidableRel G.Adj]
    : Prop where
  hd : ∀ x, G.degree x=3
  hg : Girth G
  inv : ∀ x, M (M x)=x
  alt : Alternates G M
  no32 : ¬ cycleGraph 32 ⊑ G

abbrev Slot := Fin 10
abbrev Pos := Fin 20

def pos (i : Slot) : Pos := ↑(2*i.val : ℕ)

lemma pos_val (i : Slot) : (pos i).val = 2*i.val := (by decide : ∀ i, (pos i).val=2*i.val) i
lemma pos_add (i j : Slot) : pos (i+j)=pos i + pos j :=
  (by decide : ∀ i j, pos (i+j)=pos i+pos j) i j
lemma pos_sub (i j : Slot) : pos (i-j)=pos i - pos j :=
  (by decide : ∀ i j, pos (i-j)=pos i-pos j) i j
lemma pos_inj : Injective pos := fun i j =>
  (by decide : ∀ i j, pos i=pos j → i=j) i j
lemma even_pos {k : Pos} (h : k.val%2=0) : ∃ i, pos i=k :=
  (by decide : ∀ k : Pos, k.val%2=0 → ∃ i, pos i=k) k h

structure Face (G : SimpleGraph V) (M : V → V) (a : Ring V) : Prop where
  good : Good G a
  entry : a 1=M (a 0)

structure Pin where
  r : Slot
  s : Slot
  w : Fin 5
deriving DecidableEq

def Pin.width (p : Pin) := p.w.val+1
def Pin.size (p : Pin) := 2*p.width
def Pin.sym (p : Pin) : Pin := ⟨p.s,p.r,p.w⟩
def gate (i : Slot) : Pin := ⟨i,0,0⟩

/-- An aligned interval of slots is the entire common support. -/
structure Bond (a b : Ring V) (p : Pin) : Prop where
  eq : ∀ i : Pos, i.val < p.size → a (i+pos p.r)=b (i+pos p.s)
  only : ∀ i j, a i=b j → (i-pos p.r).val < p.size

variable {p q : Pin}

lemma Bond.sym (h : Bond a b p) (hb : Injective b) : Bond b a p.sym := by
  refine ⟨fun i hi => (h.eq i hi).symm,?_⟩
  intro i j e
  have u := h.eq _ (h.only j i e.symm)
  rw [sub_add_cancel,← e] at u
  change (i-pos p.s).val < p.size
  rw [hb u,add_sub_cancel_right]
  exact h.only _ _ e.symm

lemma Bond.matchAt (h : Bond a b p) (hb : Injective b) {i j : Pos}
    (e : a i=b j) : i-pos p.r=j-pos p.s := by
  have u := h.eq _ (h.only _ _ e)
  rw [sub_add_cancel,e] at u
  exact (sub_eq_iff_eq_add.mpr (hb u)).symm

lemma Bond.zero (h : Bond a b p) : a (pos p.r)=b (pos p.s) := by
  simpa using h.eq 0 (by unfold Pin.size Pin.width;omega)

lemma Bond.shift (h : Bond a b p) (i j : Slot) :
    Bond (atIndex a (pos i)) (atIndex b (pos j)) ⟨p.r-i,p.s-j,p.w⟩ := by
  constructor
  · intro k hk
    simpa only [atIndex,pos_sub,add_assoc,sub_add_cancel] using h.eq k hk
  · intro k l e
    have v := h.only _ _ e
    change (k-pos (p.r-i)).val < p.size
    rw [pos_sub,show k-(pos p.r-pos i)=k+pos i-pos p.r by abel]
    exact v

lemma Bond.hit (h : Bond a b p) : Meets a b := ⟨_,⟨_,rfl⟩,⟨_,h.zero.symm⟩⟩

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma Rules.flip_match {x y : V} (h : y=M x) : x=M y := by rw [h,S.inv]

lemma Face.matching (h : Face G M a) (i : Pos) : a (i+1)=M (a i) ↔ i.val%2=0 := by
  have step (j : Pos) : (a (j+1)=M (a j) ↔ j.val%2=0) →
      (a ((j+1)+1)=M (a (j+1)) ↔ (j+1).val%2=0) := by
    intro u
    have t := S.alt _ h.good j
    have v := (by decide : ∀ k : Pos, (k+1).val%2=0 ↔ ¬k.val%2=0) j
    rw [v,← u,t,not_not,(by decide : ∀ k : Pos, k+1+1=k+2) j]
  have all (n : ℕ) : a ((n:Pos)+1)=M (a n) ↔ (n:Pos).val%2=0 := by
    induction n with
    | zero => simpa using h.entry
    | succ n ih =>
      rw [Nat.cast_succ]
      exact step _ ih
  simpa using all i.val

lemma Face.slot (h : Face G M a) (i : Slot) : a (pos i+1)=M (a (pos i)) :=
  (h.matching S _).mpr (by rw [pos_val];omega)

lemma Face.shift (h : Face G M a) (i : Slot) : Face G M (atIndex a (pos i)) :=
  ⟨h.good.atIndex _,by simpa [atIndex,add_comm] using h.slot S i⟩

omit S [Fintype V] [DecidableRel G.Adj] in
lemma Face.rev (h : Face G M a) (inv : ∀ x, M (M x)=x) : Face G M (Twenty.rev a) :=
  ⟨h.good.rev,show a 0=M (a 1) by rw [h.entry,inv]⟩

omit S [Fintype V] [DecidableRel G.Adj] in
lemma Face.before (h : Face G M a) : a 19≠M (a 0) := by
  rw [← h.entry]
  exact h.good.inj.ne (by decide)

omit S [Fintype V] [DecidableRel G.Adj] in
lemma Face.after (h : Face G M a) : a 2 ≠ a 0 := h.good.inj.ne (by decide)

end Twenty.Twin
end

section
/-!
# The intersection of two alternating faces

Starting just after a private edge, the first disagreement stops
the common arc. Girth prevents a second contact. This is the aligned
version of the general 20-cycle overlap argument in Any20Overlap.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a b c : Ring V}
variable {p q : Pin}

lemma Pin.bounds (p : Pin) : 2 ≤ p.size ∧ p.size ≤ 10 := by
  unfold Pin.size Pin.width
  omega

private lemma segment (ga : Good G a) (gb : Good G b) (hg : Girth G)
    {n : ℕ} (small : 2 ≤ n) (big : n ≤ 10) (e : ∀ i : Pos, i.val<n → a i=b i)
    (left : a 19≠b 19) (right : a ↑n ≠ b ↑n) {i j : Pos} (he : a i=b j) :
    i.val<n := by
  by_contra! hi
  have hj : n ≤ j.val := by
    by_contra! lo
    exact hi.not_gt ((ga.inj (he.trans (e _ lo).symm)).symm ▸ lo)
  by_cases h : i.val+j.val>20
  · obtain ⟨x,y,z⟩ := (by decide : ∀ i j : Pos, i.val+j.val>20 →
      -i≠0 ∧ -j≠0 ∧ (-i).val+(-j).val<20) i j h
    exact ga.flip.apart gb.flip hg (e 0 (by omega)) left _ _ x y z
      (by simpa [flip] using he)
  · let l : Pos := ⟨n-1,by omega⟩
    have e1 : atIndex a l 1 ≠ atIndex b l 1 := by
      have u : 1+l=(n:Pos) := by
        apply Fin.ext
        rw [Fin.val_add,Fin.val_natCast,show (1:Pos).val=1 by rfl]
        simp [l,Nat.add_sub_of_le (by omega : 1≤n)]
      simpa only [atIndex,u] using right
    have hl : l.val=n-1 := rfl
    obtain ⟨x,y,z⟩ := (by decide +kernel : ∀ i j k : Pos, k.val < i.val →
      k.val < j.val → ¬i.val+j.val>20 → 0<k.val →
      i-k≠0 ∧ j-k≠0 ∧ (i-k).val+(j-k).val<20) i j l (by omega) (by omega) h (by omega)
    apply (ga.atIndex l).apart (gb.atIndex l) hg
      (by simpa [atIndex] using e l (by omega)) e1 _ _ x y z
    simpa [atIndex] using he

lemma strict (ga : Good G a) (gb : Good G b) (hg : Girth G)
    (e : ∀ i : Pos, i.val < p.size → a (i+pos p.r)=b (i+pos p.s))
    (left : a (19+pos p.r) ≠ b (19+pos p.s))
    (right : a (↑p.size+pos p.r) ≠ b (↑p.size+pos p.s)) : Bond a b p := by
  refine ⟨e,fun i j he => ?_⟩
  apply segment (ga.atIndex (pos p.r)) (gb.atIndex (pos p.s)) hg
    p.bounds.1 p.bounds.2 e left right (j:=j-pos p.s)
  simpa [atIndex] using he

lemma Bond.privateLeft (h : Bond a b p) (i : Pos) : a (19+pos p.r)≠b i := by
  intro e
  have z := h.only _ _ e
  rw [add_sub_cancel_right] at z
  have : (19:Pos).val < p.size := z
  have := p.bounds
  omega

lemma Bond.privateRight (h : Bond a b p) (i : Pos) : a (↑p.size+pos p.r)≠b i := by
  intro e
  have z := h.only _ _ e
  rw [add_sub_cancel_right,Fin.val_natCast,Nat.mod_eq_of_lt
    (show p.size<20 by have := p.bounds;omega)] at z
  omega

lemma Bond.unique (h : Bond a b p) (u : Bond a b q)
    (gb : Injective b) : p=q := by
  have start {c d : Ring V} {v w : Pin} (e : Bond c d v) (f : Bond c d w) : v.r=w.r := by
    have l := f.only _ _ e.zero
    have r := e.only _ _ f.zero
    have m := v.bounds
    have n := w.bounds
    exact (by decide : ∀ i j : Slot, (pos i-pos j).val<10 → (pos j-pos i).val<10 → i=j)
      v.r w.r (by omega) (by omega)
  have hr := start h u
  have hs : p.s=q.s := start (h.sym gb) (u.sym gb)
  have le {v w : Pin} (e : Bond a b v) (f : Bond a b w) (hr : v.r=w.r) : v.size≤w.size := by
    by_contra! lt
    have hi : ((w.size:ℕ):Pos).val < v.size := by
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (show w.size<20 by have := w.bounds;omega)]
      exact lt
    have z := e.eq _ hi
    rw [hr] at z
    exact f.privateRight _ z
  have hw : p.w=q.w := by
    have k := le h u hr
    have z := le u h hr.symm
    unfold Pin.size Pin.width at k z
    omega
  cases p;cases q
  simp_all only

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S


lemma existsAt (ga : Face G M a) (gb : Face G M b) {i j : Pos}
    (e : b j=a i) (out : a (i-1) ∉ Set.range b)
    (ej : j.val%2=0) : ∃ p, Bond a b p := by
  classical
  have ei : i.val%2=0 := by
    by_contra bad
    have u := (ga.matching S (i-1)).mpr
      ((by decide : ∀ z : Pos, z.val%2≠0 → (z-1).val%2=0) i bad)
    have v := (gb.matching S j).mpr ej
    rw [sub_add_cancel] at u
    rw [e,u,S.inv] at v
    exact out ⟨_,v⟩
  obtain ⟨r,rfl⟩ := even_pos ei
  obtain ⟨s,rfl⟩ := even_pos (show j.val%2=0 by omega)
  let A := atIndex a (pos r)
  let B := atIndex b (pos s)
  have ha : Face G M A := ga.shift S r
  have hb : Face G M B := gb.shift S s
  have z0 : A 0=B 0 := by simpa [A,B,atIndex] using e.symm
  have z1 : A 1=B 1 := by rw [ha.entry,hb.entry,z0]
  have z9 : A 19≠B 19 := by
    intro zz
    apply out
    exact ⟨19+pos s,by simpa [A,B,atIndex,show (19:Pos)= -1 by decide,sub_eq_neg_add] using zz.symm⟩
  have stop : A 11≠B 11 :=
    ha.good.flip.apart hb.good.flip S.hg z0 z9 9 9 (by decide) (by decide) (by decide)
  have h : ∃ n : ℕ, A ↑n≠B ↑n := ⟨11,stop⟩
  let n := Nat.find h
  have ne : A ↑n≠B ↑n := Nat.find_spec h
  have low : 2≤n := by
    by_contra! lo
    rcases (show n=0 ∨ n=1 by omega) with v|v
    · rw [v] at ne;exact ne z0
    · rw [v] at ne;exact ne z1
  have high : n ≤ 11 := Nat.find_min' h stop
  have seg (k : Pos) (klo : k.val<n) : A k=B k := by
    by_contra nope
    exact Nat.find_min h klo (by simpa)
  have even : n%2=0 := by
    by_contra bad
    let z : Pos := ⟨n-1,by omega⟩
    have zk : z.val=n-1 := rfl
    have eq : z+1=(n:Pos) := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_natCast,show (1:Pos).val=1 by rfl]
      simp [zk,Nat.sub_add_cancel (by omega : 1≤n)]
    apply ne
    rw [← eq,(ha.matching S z).mpr (by omega),(hb.matching S z).mpr (by omega),seg z (by omega)]
  let p : Pin := ⟨r,s,⟨n/2-1,by omega⟩⟩
  have size : p.size=n := by unfold p Pin.size Pin.width;dsimp;omega
  refine ⟨p,strict ga.good gb.good S.hg ?_ z9 ?_⟩
  · exact fun k lo => seg k (by omega)
  · rw [size]
    exact ne

end Twenty.Twin
end

section
/-!
# Joining arcs into short closed nonbacktracking walks

A turn between two consecutive nonmatching edges cannot occur in an
alternating 20-cycle. This extra restriction matters at length 20,
where girth alone gives no contradiction.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
variable {V : Type} {G : SimpleGraph V} {M : V → V}

structure Stride (G : SimpleGraph V) where
  n : ℕ
  v : ℕ → V
  big : 1 ≤ n
  path : Path G v n

namespace Stride
def front (P : Stride G) := P.v 0
def next (P : Stride G) := P.v 1
def prev (P : Stride G) := P.v (P.n-1)
def back (P : Stride G) := P.v P.n

structure Fits (P Q : Stride G) : Prop where
  meet : P.back = Q.front
  ne : P.prev ≠ Q.next

lemma join (P Q : Stride G) (h : Fits P Q) : ∃ R : Stride G,
    R.n=P.n+Q.n ∧ R.front=P.front ∧ R.next=P.next ∧ R.prev=Q.prev ∧ R.back=Q.back := by
  let v (i : ℕ) := if i < P.n then P.v i else Q.v (i-P.n)
  have p := P.big
  have q := Q.big
  have a (i : ℕ) (hi : i ≤ P.n) : v i=P.v i := by
    rcases hi.eq_or_lt with rfl|lt
    · simp [v,show P.v P.n=Q.v 0 from h.meet]
    · exact if_pos lt
  have b (i : ℕ) (hi : P.n ≤ i) : v i=Q.v (i-P.n) := if_neg (not_lt.mpr hi)
  have path : Path G v (P.n+Q.n) := by
    constructor
    · intro i hi
      by_cases e : i < P.n
      · rw [a i e.le,a _ e]
        exact P.path.step _ e
      rw [b i (by omega),b _ (by omega),show i+1-P.n=i-P.n+1 by omega]
      exact Q.path.step _ (by omega)
    · intro i hi
      by_cases e : i+1 < P.n
      · rw [a i (by omega),a _ e]
        exact P.path.nb _ e
      by_cases f : P.n ≤ i
      · rw [b i f,b _ (by omega),show i+2-P.n=i-P.n+2 by omega]
        exact Q.path.nb _ (by omega)
      rw [a i (by omega),b _ (by omega),show i+2-P.n=1 by omega,show i=P.n-1 by omega]
      exact h.ne
  refine ⟨⟨P.n+Q.n,v,by omega,path⟩,rfl,a _ (by omega),a _ (by omega),?_,?_⟩
  · change v (P.n+Q.n-1)=Q.v (Q.n-1)
    rw [b _ (by omega),show P.n+Q.n-1-P.n=Q.n-1 by omega]
  · change v (P.n+Q.n)=Q.v Q.n
    rw [b _ (by omega),Nat.add_sub_cancel_left]


lemma cycle (P : Stride G) {n : ℕ} [NeZero n] (e : P.n=n)
    (h : Fits P P) (hg : Girth G) (lo : 3 ≤ n) (hi : n < 40) :
    let a := fun i : Fin n => P.v i.val
    Injective a ∧ (∀ i, G.Adj (a i) (a (i+1))) := by
  let a := fun i : Fin n => P.v i.val
  have endp : P.v n=P.v 0 := (congrArg P.v e.symm).trans h.meet
  have v1 : (1 : Fin n).val=1 := Nat.mod_eq_of_lt (by omega : 1<n)
  have v2 : (2 : Fin n).val=2 := Nat.mod_eq_of_lt (by omega : 2<n)
  have hs (i : Fin n) : G.Adj (a i) (a (i+1)) := by
    change G.Adj (P.v i.val) (P.v (i+1).val)
    have z := P.path.step i.val (by omega)
    rw [Fin.val_add,v1]
    by_cases u : i.val+1=n
    · rw [u,Nat.mod_self,← endp]
      rwa [u] at z
    rw [Nat.mod_eq_of_lt (by omega)]
    exact z
  have ht (i : Fin n) : a i ≠ a (i+2) := by
    change P.v i.val ≠ P.v (i+2).val
    rw [Fin.val_add,v2]
    by_cases u : i.val+1=n
    · rw [show i.val+2=n+1 by omega, Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : 1<n),
        show i.val=P.n-1 by omega]
      exact h.ne
    by_cases w : i.val+2=n
    · rw [w,Nat.mod_self,← endp]
      have v := P.path.nb i.val (by omega)
      rwa [w] at v
    rw [Nat.mod_eq_of_lt (by omega)]
    exact P.path.nb _ (by omega)
  refine ⟨shortRing hg a hs ht ?_,hs⟩
  intro i j ne
  rw [Fin.val_sub,Fin.val_sub]
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun u => ne (Fin.ext u)) with lt|gt
  · rw [show n-i.val+j.val = n+(j.val-i.val) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : j.val-i.val<n),Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show n-j.val+i.val = n+(i.val-j.val) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : i.val-j.val<n),Nat.mod_eq_of_lt (by omega)]
    omega

lemma test [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
    (P : Stride G) (h : Fits P P) (lo : 3 ≤ P.n)
    (en : P.next ≠ M P.front) :
    20 ≤ P.n ∧ P.n ≠ 32 ∧ (P.n=20 → P.prev=M P.back) := by
  have cp (l : P.n < 40) : cycleGraph P.n ⊑ G := by
    let : NeZero P.n := ⟨by omega⟩
    obtain ⟨hi,hs⟩ := P.cycle rfl h S.hg lo l
    exact makeCycle _ hi hs
  refine ⟨le_of_not_gt (fun u => S.hg _ lo u (cp (by omega))),?_,?_⟩
  · intro e
    exact S.no32 (e ▸ cp (by omega))
  · intro e
    have g : Good G (fun i : Pos => P.v i.val) := by
      obtain ⟨hi,hs⟩ := P.cycle e h S.hg (by decide) (by decide)
      exact ⟨hi,hs⟩
    have u : P.front=M (P.v 19) := (S.alt _ g 19).mpr en
    rw [h.meet,u,S.inv]
    unfold prev
    rw [e]

end Stride
end Twenty.Twin
end

section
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
end

section
/-!
# Local mixed-cycle tests

Three or four consecutive aligned contacts supply a closed walk for
each choice of directions. Additional contacts are unrestricted.
At length 20 every direction must be the same.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {p q r s : Pin}

def legal (n : ℕ) (x z : Bool) := 20 ≤ n ∧ n ≠ 32 ∧ (n=20 → z=x)
instance (n : ℕ) (x z : Bool) : Decidable (legal n x z) := by unfold legal;infer_instance

def Tri (p q r : Pin) :=
  space r p → space p q → space q r → ∀ x y z : Bool,
    let n := cost r p x y + cost p q y z + cost q r z x
    legal n x z ∧ legal n y x

def Quad (p q r s : Pin) :=
  space s p → space p q → space q r → space r s → ∀ x y z w : Bool,
    let n := cost s p x y + cost p q y z + cost q r z w + cost r s w x
    legal n x w ∧ legal n y x ∧ legal n z y

instance (p q r : Pin) : Decidable (Tri p q r) := by unfold Tri;infer_instance
instance (p q r s : Pin) : Decidable (Quad p q r s) := by unfold Quad;infer_instance

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

private lemma triOne (ga : Face G M a) (gb : Face G M b) (gc : Face G M c)
    (ab : Bond a b p) (bc : Bond b c q) (ca : Bond c a r)
    (A : space r p) (B : space p q) (C : space q r) (x y z : Bool) :
    legal (cost r p x y + cost p q y z + cost q r z x) x z := by
  let P := piece ga A x y
  let Q := piece gb B y z
  let R := piece gc C z x
  have pq : P.Fits Q := fits ga gb A B ab _ _ _
  have qr : Q.Fits R := fits gb gc B C bc _ _ _
  have rp : R.Fits P := fits gc ga C A ca _ _ _
  obtain ⟨T,nT,fT,oT,pT,bT⟩ := P.join Q pq
  have tr : T.Fits R := ⟨by rw [bT,qr.meet],by rw [pT];exact qr.ne⟩
  obtain ⟨U,nU,fU,oU,pU,bU⟩ := T.join R tr
  have cl : U.Fits U := ⟨by rw [bU,fU,fT,rp.meet],by rw [pU,oU,oT];exact rp.ne⟩
  have low : 3 ≤ U.n := by have := P.big; have := Q.big; have := R.big; omega
  obtain ⟨lo,ne,fin⟩ := U.test S cl low (by rw [oU,oT,fU,fT];exact firstN S ga A x y)
  change legal (P.n+Q.n+R.n) _ _
  rw [← nT,← nU]
  refine ⟨lo,ne,fun e => lastN S gc C z x ?_⟩
  change R.prev=M R.back
  simpa only [pU,bU] using fin e

lemma tri (ga : Face G M a) (gb : Face G M b) (gc : Face G M c)
    (ab : Bond a b p) (bc : Bond b c q) (ca : Bond c a r) : Tri p q r := by
  intro A B C x y z
  exact ⟨triOne S ga gb gc ab bc ca A B C x y z,
    by simpa only [add_comm,add_left_comm,add_assoc] using triOne S gb gc ga bc ca ab B C A y z x⟩

private lemma quadOne (ga : Face G M a) (gb : Face G M b) (gc : Face G M c) (gd : Face G M d)
    (ab : Bond a b p) (bc : Bond b c q) (cd : Bond c d r) (da : Bond d a s)
    (A : space s p) (B : space p q) (C : space q r) (D : space r s) (x y z w : Bool) :
    legal (cost s p x y + cost p q y z + cost q r z w + cost r s w x) x w := by
  let P := piece ga A x y
  let Q := piece gb B y z
  let R := piece gc C z w
  let T := piece gd D w x
  have pq : P.Fits Q := fits ga gb A B ab _ _ _
  have qr : Q.Fits R := fits gb gc B C bc _ _ _
  have rt : R.Fits T := fits gc gd C D cd _ _ _
  have tp : T.Fits P := fits gd ga D A da _ _ _
  obtain ⟨U,nU,fU,oU,pU,bU⟩ := P.join Q pq
  obtain ⟨W,nW,fW,oW,pW,bW⟩ := R.join T rt
  have uw : U.Fits W := ⟨by rw [bU,fW,qr.meet],by rw [pU,oW];exact qr.ne⟩
  obtain ⟨Y,nY,fY,oY,pY,bY⟩ := U.join W uw
  have cl : Y.Fits Y := ⟨by rw [bY,bW,fY,fU,tp.meet],by rw [pY,pW,oY,oU];exact tp.ne⟩
  have low : 3 ≤ Y.n := by have := P.big; have := Q.big; have := W.big; omega
  obtain ⟨lo,ne,fin⟩ := Y.test S cl low (by rw [oY,oU,fY,fU];exact firstN S ga A x y)
  change legal (P.n+Q.n+R.n+T.n) _ _
  rw [add_assoc _ R.n T.n,← nU,← nW,← nY]
  refine ⟨lo,ne,fun h => lastN S gd D w x ?_⟩
  change T.prev=M T.back
  simpa only [pY,pW,bY,bW] using fin h

lemma quad (ga : Face G M a) (gb : Face G M b) (gc : Face G M c) (gd : Face G M d)
    (ab : Bond a b p) (bc : Bond b c q) (cd : Bond c d r) (da : Bond d a s) :
    Quad p q r s := by
  intro A B C D x y z w
  refine ⟨quadOne S ga gb gc gd ab bc cd da A B C D x y z w,?_,?_⟩
  · simpa only [add_comm,add_left_comm,add_assoc] using
      quadOne S gb gc gd ga bc cd da ab B C D A y z w x
  · simpa only [add_comm,add_left_comm,add_assoc] using
      quadOne S gc gd ga gb cd da ab bc C D A B z w x y

end Twenty.Twin
end

section
/-!
# All contacts between two exterior neighbors

For distance d along the central face, both degrees of freedom in
the relative positions and the length of the overlap are finite.
The generated list is only an upper bound and is checked below.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin

/-- Candidate contacts at each forward distance in matching slots.
The third coordinate is one less than the number of common slots. -/
def casesFor (d : Slot) : List Pin := match d.val with
  | 1 => []
  | 2 => [⟨5,5,0⟩, ⟨6,4,0⟩]
  | 3 => [⟨5,4,0⟩, ⟨6,3,0⟩, ⟨6,5,0⟩, ⟨7,4,0⟩, ⟨5,4,1⟩, ⟨6,3,1⟩]
  | 4 => [⟨5,3,0⟩, ⟨6,2,0⟩, ⟨6,4,0⟩, ⟨7,3,0⟩, ⟨7,5,0⟩, ⟨8,4,0⟩, ⟨5,3,1⟩, ⟨5,4,1⟩, ⟨6,2,1⟩, ⟨6,4,1⟩, ⟨7,3,1⟩, ⟨5,3,2⟩, ⟨6,2,2⟩]
  | 5 => [⟨2,5,0⟩, ⟨3,6,0⟩, ⟨4,7,0⟩, ⟨5,2,0⟩, ⟨5,5,0⟩, ⟨5,8,0⟩, ⟨6,3,0⟩, ⟨7,4,0⟩, ⟨8,5,0⟩, ⟨2,5,1⟩, ⟨3,6,1⟩, ⟨4,4,1⟩, ⟨4,7,1⟩, ⟨5,2,1⟩, ⟨5,5,1⟩, ⟨6,3,1⟩, ⟨7,4,1⟩, ⟨2,5,2⟩, ⟨3,6,2⟩, ⟨4,4,2⟩, ⟨5,2,2⟩, ⟨6,3,2⟩, ⟨2,5,3⟩, ⟨5,2,3⟩]
  | 6 => [⟨2,6,0⟩, ⟨3,5,0⟩, ⟨3,7,0⟩, ⟨4,6,0⟩, ⟨4,8,0⟩, ⟨5,7,0⟩, ⟨2,6,1⟩, ⟨3,5,1⟩, ⟨3,7,1⟩, ⟨4,5,1⟩, ⟨4,6,1⟩, ⟨2,6,2⟩, ⟨3,5,2⟩]
  | 7 => [⟨3,6,0⟩, ⟨4,5,0⟩, ⟨4,7,0⟩, ⟨5,6,0⟩, ⟨3,6,1⟩, ⟨4,5,1⟩]
  | 8 => [⟨4,6,0⟩, ⟨5,5,0⟩]
  | 9 => []
  | _ => []

def inner (i : Slot) (w : Fin 5) := 1 ≤ i.val ∧ i.val+w.val+1 ≤ 10
instance (i : Slot) (w : Fin 5) : Decidable (inner i w) := by unfold inner;infer_instance

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 4096 in
theorem bounds : ∀ d : Slot, d ≠ 0 → ∀ r s : Slot, ∀ w : Fin 5,
    inner r w → inner s w →
    Tri (gate 0) ⟨r,s,w⟩ (gate d).sym →
    (⟨r,s,w⟩ : Pin) ∈ casesFor d := by
  decide +kernel

end Twenty.Twin
end

section
/-!
# Contacts of two neighbors of a central face
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {p q r : Pin} {i j : Slot}

structure Petal (G : SimpleGraph V) (M : V → V) (a : Ring V) (i : Slot) (b : Ring V)
    : Prop extends Face G M b where
  edge : Bond a b (gate i)

lemma Petal.zero (h : Petal G M a i b) : b 0=a (pos i) := h.edge.zero.symm
lemma Petal.one (h : Petal G M a i b) : b 1=a (pos i+1) := by
  simpa [gate,show pos 0=0 from rfl,add_comm] using
    (h.edge.eq 1 (show (1:Pos).val < 2 by decide)).symm

lemma Petal.shift (h : Petal G M a i b) (k : Slot) : Petal G M (atIndex a (pos k)) (i-k) b := by
  refine ⟨h.toFace,?_⟩
  have z := h.edge.shift k 0
  have t : atIndex b (pos 0) = b := by funext x;simp [atIndex,show pos 0=0 from rfl]
  rw [t] at z
  simpa [gate] using z

lemma Petal.apart (h : Petal G M a i b) {k : Slot} (hn : k≠i) : a (pos k) ∉ Set.range b := by
  rintro ⟨l,e⟩
  have u : (pos k-pos i).val < 2 := h.edge.only _ _ e.symm
  exact hn ((by decide : ∀ i j : Slot, (pos j-pos i).val<2 → j=i) i k u)

lemma Petal.only (h : Petal G M a i b) (x : V) (u : x ∈ Set.range a) (v : x ∈ Set.range b) :
    x=b 0 ∨ x=b 1 := by
  obtain ⟨j,rfl⟩ := v
  obtain ⟨l,e⟩ := u
  have z : (j-0).val<2 := (h.edge.sym h.good.inj).only _ _ e.symm
  rcases (by decide : ∀ k : Pos, (k-0).val<2 → k=0 ∨ k=1) j z with e|e
  · exact Or.inl (congrArg b e)
  · exact Or.inr (congrArg b e)

lemma Bond.bounded (h : Bond a b p) (out : a 0 ∉ Set.range b) : inner p.r p.w := by
  have low : ¬(0-pos p.r).val < p.size := by
    intro l
    exact out ⟨_,by simpa using (h.eq _ l).symm⟩
  exact (by decide : ∀ a : Slot, ∀ b : Fin 5,
    ¬(0-pos a).val<2*(b.val+1) → inner a b) p.r p.w low

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma Petal.candidates (f : Face G M a) (h : Petal G M a i b) (e : Petal G M a j c)
    (hn : i≠j) (z : Bond b c p) : p ∈ casesFor (j-i) := by
  have l := z.bounded (by rw [h.zero]; exact e.apart hn)
  have w := (z.sym e.good.inj).bounded (by rw [e.zero];exact h.apart hn.symm)
  have u : Petal G M (atIndex a (pos i)) 0 b := by simpa using h.shift i
  exact bounds _ (sub_ne_zero.mpr hn.symm) p.r p.s p.w l w
    (tri S (f.shift S i) h.toFace e.toFace u.edge z ((e.shift i).edge.sym e.good.inj))

end Twenty.Twin
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {p q : Pin} {i j : Slot}

def opposite (i : Slot) (w : Fin 5) := -i-(w.val:Slot)
def Pin.mirror (p : Pin) : Pin := ⟨opposite p.r p.w,opposite p.s p.w,p.w⟩
def inverse (k : Pos) (w : Fin 5) := (↑(2*w.val+1:ℕ) : Pos)-k

private lemma mirror_pos : ∀ (i : Slot) (w : Fin 5) (k : Pos),
    1-(k+pos (opposite i w))=inverse k w+pos i := by decide +kernel

private lemma mirror_size : ∀ (w : Fin 5) (k : Pos),
    (inverse k w).val < 2*(w.val+1) ↔ k.val < 2*(w.val+1) := by decide +kernel

lemma Bond.mirror (e : Bond a b p) : Bond (rev a) (rev b) p.mirror := by
  constructor
  · intro k hk
    change a (1-(k+pos (opposite p.r p.w)))=b (1-(k+pos (opposite p.s p.w)))
    rw [mirror_pos,mirror_pos]
    exact e.eq _ ((mirror_size _ _).mpr hk)
  · intro k l h
    have g := e.only (1-k) (1-l) h
    apply (mirror_size p.w _).mp
    change (inverse (k-pos (opposite p.r p.w)) p.w).val < p.size
    have m := mirror_pos p.r p.w (k-pos (opposite p.r p.w))
    rw [sub_add_cancel] at m
    rwa [← sub_eq_of_eq_add m]

lemma Petal.mirror (B : Petal G M a i b) (inv : ∀ x, M (M x)=x) :
    Petal G M (rev a) (-i) (rev b) := by
  refine ⟨B.toFace.rev inv,?_⟩
  have z : (gate i).mirror=gate (-i) :=
    (by decide : ∀ k, (gate k).mirror=gate (-k)) i
  rw [← z]
  exact B.edge.mirror

end Twenty.Twin
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {i : Slot}

lemma sixLeaves (f : Face G M a) (j : Fin 6 → Slot) (D : Fin 6 → Ring V)
    (h : ∀ u, Petal G M a (j u) (D u))
    (dis : ∀ u v, u≠v → ¬ Meets (D u) (D v)) : cycleGraph 128 ⊑ G := by
  let A : Any.Face G := ⟨_,f.good⟩
  let B (i : Fin 6) : Any.Face G := ⟨_,(h i).good⟩
  let F : ℕ → Any.Face G
    | 0 => A
    | n+1 => if t : n<6 then B ⟨n,t⟩ else A
  have atSucc (n : ℕ) (t : n<6) : F (n+1)=B ⟨n,t⟩ := by simp [F,t]
  apply Any.Tree.seven (f:=F)
  intro n hn
  let v : Fin 6 := ⟨n,hn⟩
  rw [atSucc _ hn]
  refine ⟨0,by omega,pos (j v),Or.inl ⟨(h v).zero.symm,(h v).one.symm⟩,?_⟩
  intro l hl x hx hx'
  cases l with
  | zero => exact ⟨rfl,(h v).only x hx hx'⟩
  | succ l =>
    rw [atSucc _ (by omega)] at hx
    exact (dis ⟨l,by omega⟩ v (by intro e; have eq : l=n := congrArg Fin.val e;omega) ⟨x,hx,hx'⟩).elim

end Twenty.Twin
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c : Ring V} {p q r : Pin} {i j : Slot}

def turnPin (r : Pin) : Pin := ⟨opposite r.s r.w,r.r,r.w⟩

def twisted (p q r : Pin) :=
  space (turnPin r) p → space p q → space q (turnPin r) →
    ∀ x y z : Bool, 20 ≤ cost (turnPin r) p x y + cost p q y z + cost q (turnPin r) z (!x)
instance (p q r : Pin) : Decidable (twisted p q r) := by unfold twisted;infer_instance

lemma closeTwist (f : Face G M a) (g : Face G M c) (C : Bond a (rev c) r)
    (l : space q (turnPin r)) (u : space (turnPin r) p) (x y z : Bool) :
    Stride.Fits (piece g l z (!x)) (piece f u x y) := by
  constructor
  · rw [back,front]
    have h := C.eq (start r.w x) ((by decide : ∀ w : Fin 5, ∀ t : Bool,
      (start w t).val < 2*(w.val+1)) _ _)
    change c (start r.w (!x)+pos (opposite r.s r.w)) = a (start r.w x+pos r.r)
    rw [h,rev,(by decide +kernel : ∀ i : Slot, ∀ w : Fin 5, ∀ t,
      1-(start w t+pos i)=start w (!t)+pos (opposite i w)) r.s r.w x]
  · intro e
    have h := C.only (index r.w x 1+pos r.r) (1-(index q.w z
        ((piece g l z (!x)).n-1)+pos q.s)) (by simp only [rev,sub_sub_cancel];exact e.symm)
    rw [add_sub_cancel_right] at h
    exact (by decide : ∀ w : Fin 5, ∀ t, ¬(index w t 1).val < 2*(w.val+1)) r.w x h

lemma twist (f : Face G M a) (g : Face G M b) (k : Face G M c)
    (ab : Bond a b p) (bc : Bond b c q) (ac : Bond a (rev c) r)
    (hg : Girth G) : twisted p q r := by
  intro u v w x y z
  let P := piece f u x y
  let Q := piece g v y z
  let R := piece k w z (!x)
  have pq : P.Fits Q := fits f g u v ab _ _ _
  have qr : Q.Fits R := fits g k v w bc _ _ _
  have rp : R.Fits P := closeTwist f k ac w u _ _ _
  obtain ⟨T,nT,fT,oT,pT,bT⟩ := P.join Q pq
  have tr : T.Fits R := ⟨by rw [bT,qr.meet],by rw [pT];exact qr.ne⟩
  obtain ⟨U,nU,fU,oU,pU,bU⟩ := T.join R tr
  have cl : U.Fits U := ⟨by rw [bU,fU,fT,rp.meet],by rw [pU,oU,oT];exact rp.ne⟩
  have low : 3 ≤ U.n := by have := P.big;have := Q.big;have := R.big;omega
  change 20 ≤ P.n+Q.n+R.n
  rw [← nT,← nU]
  by_contra! h
  let : NeZero U.n := ⟨by omega⟩
  obtain ⟨hi,hs⟩ := U.cycle rfl cl hg low (by omega)
  exact hg _ low h (makeCycle _ hi hs)

lemma revRange (c : Ring V) : Set.range (rev c)=Set.range c := by
  ext x
  exact ⟨fun ⟨j,e⟩ => ⟨1-j,e⟩,fun ⟨j,e⟩ => ⟨1-j,by simpa [rev] using e⟩⟩

def Zone (a b : Ring V) (i : Slot) (w : Fin 5) :=
  ∀ j : Pos, a j ∈ Set.range b ↔ (j-pos i).val < 2*(w.val+1)

lemma Bond.zone (h : Bond a b p) : Zone a b p.r p.w := by
  intro j
  exact ⟨fun ⟨k,e⟩ => h.only _ k e.symm,
    fun l => ⟨_,by simpa using (h.eq _ l).symm⟩⟩

def Empty3 (a b c : Ring V) := ¬ ∃ x, x ∈ Set.range a ∧ x ∈ Set.range b ∧ x ∈ Set.range c

set_option maxHeartbeats 5000000 in
lemma spaceZone : ∀ i j : Slot, ∀ u v : Fin 5,
    (u.val+1 ≤ (j-i).val ∧ (j-i).val+(v.val+1)≤10) ↔
    ∀ k : Pos, (k-pos i).val < 2*(u.val+1) → ¬ (k-pos j).val < 2*(v.val+1) := by decide +kernel

lemma clearZone (h : Zone a b p.s p.w) (e : Zone a c q.r q.w) :
    space p q ↔ Empty3 a b c := by
  rw [space,Pin.width,Pin.width,spaceZone]
  constructor
  · rintro t ⟨_,⟨k,rfl⟩,u,v⟩
    exact t k ((h k).mp u) ((e k).mp v)
  · intro n k u v
    exact n ⟨_,⟨k,rfl⟩,(h k).mpr u,(e k).mpr v⟩

def Allow (p q r : Pin) :=
  (space r p ↔ space p q) ∧ (space p q ↔ space q r)
instance (p q r : Pin) : Decidable (Allow p q r) := by unfold Allow;infer_instance

lemma zones (u : Zone a c r.s r.w) (v : Zone a b p.r p.w)
    (w : Zone b a p.s p.w) (x : Zone b c q.r q.w)
    (y : Zone c b q.s q.w) (z : Zone c a r.r r.w) : Allow p q r := by
  unfold Allow
  rw [clearZone u v, clearZone w x, clearZone y z]
  simp only [Empty3,and_comm,and_left_comm,and_assoc,and_self]

def turns (p q r : Pin) (same : Bool) :=
  if same then Allow p q r.sym ∧ Tri p q r.sym
  else Allow p q (turnPin r) ∧ twisted p q r
instance (p q r : Pin) (same : Bool) : Decidable (turns p q r same) := by
  unfold turns;cases same <;> infer_instance

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma closeSame (f : Face G M a) (g : Face G M b) (k : Face G M c)
    (ab : Bond a b p) (bc : Bond b c q) (ac : Bond a c r) :
    turns p q r true := by
  have ca := ac.sym k.good.inj
  exact ⟨zones ac.zone ab.zone (ab.sym g.good.inj).zone bc.zone
    (bc.sym k.good.inj).zone ca.zone, tri S f g k ab bc ca⟩

lemma closeDiff (f : Face G M a) (g : Face G M b) (k : Face G M c)
    (ab : Bond a b p) (bc : Bond b c q) (ac : Bond a (rev c) r) :
    turns p q r false := by
  have h : Zone a c r.r r.w := by simpa [Zone,revRange] using ac.zone
  have v := (ac.mirror.sym k.good.rev.rev.inj).zone
  have z : Zone c a (opposite r.s r.w) r.w := by
    simpa [Zone,revRange,show rev (rev c)=c by funext j;simp [rev],Pin.mirror,Pin.sym] using v
  exact ⟨zones h ab.zone (ab.sym g.good.inj).zone bc.zone
    (bc.sym k.good.inj).zone z,twist f g k ab bc ac S.hg⟩
end Twenty.Twin
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
abbrev Contact := Bool × Pin
def choices (d : Slot) : List Contact := match d.val with
  | 2 => [(true,⟨5,6,0⟩), (false,⟨5,5,0⟩), (true,⟨5,5,0⟩), (false,⟨6,4,0⟩), (true,⟨6,5,0⟩)]
  | 3 => [(true,⟨4,6,0⟩), (true,⟨4,5,0⟩), (true,⟨5,7,0⟩), (false,⟨5,4,0⟩), (true,⟨5,6,0⟩), (true,⟨5,5,0⟩), (true,⟨5,4,0⟩), (false,⟨6,3,0⟩), (true,⟨6,6,0⟩), (false,⟨6,5,0⟩), (true,⟨6,5,0⟩), (true,⟨6,4,0⟩), (false,⟨7,4,0⟩), (true,⟨7,5,0⟩), (true,⟨4,6,1⟩), (true,⟨4,5,1⟩), (false,⟨5,4,1⟩), (true,⟨5,5,1⟩), (true,⟨5,4,1⟩), (false,⟨6,3,1⟩), (true,⟨6,4,1⟩)]
  | 4 => [(true,⟨3,6,0⟩), (true,⟨3,5,0⟩), (true,⟨4,7,0⟩), (true,⟨4,6,0⟩), (true,⟨4,5,0⟩), (true,⟨4,4,0⟩), (true,⟨5,8,0⟩), (false,⟨5,3,0⟩), (true,⟨5,7,0⟩), (true,⟨5,6,0⟩), (true,⟨5,5,0⟩), (true,⟨5,4,0⟩), (true,⟨5,3,0⟩), (false,⟨6,2,0⟩), (true,⟨6,7,0⟩), (false,⟨6,4,0⟩), (true,⟨6,6,0⟩), (true,⟨6,5,0⟩), (true,⟨6,4,0⟩), (true,⟨6,3,0⟩), (false,⟨7,3,0⟩), (true,⟨7,6,0⟩), (false,⟨7,5,0⟩), (true,⟨7,5,0⟩), (true,⟨7,4,0⟩), (false,⟨8,4,0⟩), (true,⟨8,5,0⟩), (true,⟨3,6,1⟩), (true,⟨3,5,1⟩), (true,⟨4,7,1⟩), (true,⟨4,6,1⟩), (true,⟨4,5,1⟩), (true,⟨4,4,1⟩), (false,⟨5,3,1⟩), (true,⟨5,6,1⟩), (false,⟨5,4,1⟩), (true,⟨5,5,1⟩), (true,⟨5,4,1⟩), (true,⟨5,3,1⟩), (false,⟨6,2,1⟩), (false,⟨6,4,1⟩), (true,⟨6,5,1⟩), (true,⟨6,4,1⟩), (true,⟨6,3,1⟩), (false,⟨7,3,1⟩), (true,⟨7,4,1⟩), (true,⟨3,6,2⟩), (true,⟨3,5,2⟩), (true,⟨4,5,2⟩), (true,⟨4,4,2⟩), (false,⟨5,3,2⟩), (true,⟨5,4,2⟩), (true,⟨5,3,2⟩), (false,⟨6,2,2⟩), (true,⟨6,3,2⟩)]
  | 5 => [(true,⟨2,6,0⟩), (false,⟨2,5,0⟩), (true,⟨2,5,0⟩), (true,⟨3,7,0⟩), (true,⟨3,6,0⟩), (true,⟨3,5,0⟩), (false,⟨3,6,0⟩), (true,⟨3,4,0⟩), (true,⟨4,8,0⟩), (true,⟨4,7,0⟩), (true,⟨4,6,0⟩), (true,⟨4,5,0⟩), (true,⟨4,4,0⟩), (false,⟨4,7,0⟩), (true,⟨4,3,0⟩), (false,⟨5,2,0⟩), (true,⟨5,8,0⟩), (true,⟨5,7,0⟩), (true,⟨5,6,0⟩), (false,⟨5,5,0⟩), (true,⟨5,5,0⟩), (true,⟨5,4,0⟩), (true,⟨5,3,0⟩), (false,⟨5,8,0⟩), (true,⟨5,2,0⟩), (false,⟨6,3,0⟩), (true,⟨6,7,0⟩), (true,⟨6,6,0⟩), (true,⟨6,5,0⟩), (true,⟨6,4,0⟩), (true,⟨6,3,0⟩), (true,⟨6,2,0⟩), (false,⟨7,4,0⟩), (true,⟨7,6,0⟩), (true,⟨7,5,0⟩), (true,⟨7,4,0⟩), (true,⟨7,3,0⟩), (false,⟨8,5,0⟩), (true,⟨8,5,0⟩), (true,⟨8,4,0⟩), (true,⟨2,6,1⟩), (true,⟨2,5,1⟩), (false,⟨2,5,1⟩), (true,⟨3,7,1⟩), (true,⟨3,6,1⟩), (true,⟨3,5,1⟩), (true,⟨3,4,1⟩), (false,⟨3,6,1⟩), (true,⟨4,7,1⟩), (true,⟨4,6,1⟩), (false,⟨4,4,1⟩), (true,⟨4,5,1⟩), (true,⟨4,4,1⟩), (true,⟨4,3,1⟩), (false,⟨4,7,1⟩), (false,⟨5,2,1⟩), (true,⟨5,6,1⟩), (true,⟨5,5,1⟩), (false,⟨5,5,1⟩), (true,⟨5,4,1⟩), (true,⟨5,3,1⟩), (true,⟨5,2,1⟩), (false,⟨6,3,1⟩), (true,⟨6,5,1⟩), (true,⟨6,4,1⟩), (true,⟨6,3,1⟩), (true,⟨6,2,1⟩), (false,⟨7,4,1⟩), (true,⟨7,4,1⟩), (true,⟨7,3,1⟩), (true,⟨2,6,2⟩), (true,⟨2,5,2⟩), (false,⟨2,5,2⟩), (true,⟨3,6,2⟩), (true,⟨3,5,2⟩), (true,⟨3,4,2⟩), (false,⟨3,6,2⟩), (true,⟨4,5,2⟩), (false,⟨4,4,2⟩), (true,⟨4,4,2⟩), (true,⟨4,3,2⟩), (false,⟨5,2,2⟩), (true,⟨5,4,2⟩), (true,⟨5,3,2⟩), (true,⟨5,2,2⟩), (false,⟨6,3,2⟩), (true,⟨6,3,2⟩), (true,⟨6,2,2⟩), (true,⟨2,5,3⟩), (false,⟨2,5,3⟩), (true,⟨3,4,3⟩), (true,⟨4,3,3⟩), (false,⟨5,2,3⟩), (true,⟨5,2,3⟩)]
  | 8 => [(true,⟨4,5,0⟩), (false,⟨4,6,0⟩), (false,⟨5,5,0⟩), (true,⟨5,5,0⟩), (true,⟨5,4,0⟩)]
  | _ => []

def Dist (d : Slot) := d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=8 ∨ d=9
instance (d : Slot) : Decidable (Dist d) := by unfold Dist;infer_instance
def test (d : Slot) (p : Contact) :=
  if p.1 then twisted (gate 0) p.2 (gate d)
  else Tri (gate 0) p.2 (gate d).sym
instance (d : Slot) (p : Contact) : Decidable (test d p) := by unfold test;infer_instance
def leftS : Pin := ⟨8,8,3⟩
def crossS : Pin := ⟨9,9,2⟩
def rightS : Pin := ⟨9,9,3⟩
def longS : Pin := ⟨9,9,4⟩
def paired (s : Pin) (p q : Contact) := turns s q.2 p.2 (p.1 == q.1)
instance (s : Pin) (p q : Contact) : Decidable (paired s p q) := by unfold paired;infer_instance
def available (d : Slot) (s : Pin) (p : Contact) := ∃ q ∈ choices d, paired s p q
instance (d : Slot) (s : Pin) (p : Contact) : Decidable (available d s p) :=
  by unfold available;infer_instance
def allWays (p : Contact) :=
  available 5 leftS p ∧ available 5 crossS p ∧
  (available 5 rightS p ∨ available 5 longS p)
instance (p : Contact) : Decidable (allWays p) := by unfold allWays;infer_instance

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxSize 16384 in
theorem findContact : ∀ d : Slot, Dist d → ∀ r s : Slot, ∀ w : Fin 5,
    inner r w → inner s w → ∀ t : Bool,
    test d (t,⟨r,s,w⟩) → (t,⟨r,s,w⟩) ∈ choices d := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxSize 16384 in
theorem oneOnly : ∀ d : Slot, d=2 ∨ d=3 ∨ d=8 →
    ∀ p ∈ choices d, ∀ q ∈ choices d, ¬paired leftS p q ∧ ¬paired crossS p q ∧
     ¬paired rightS p q ∧ ¬paired longS p q := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxSize 16384 in
theorem twoOnly : ∀ p ∈ choices 4, available 4 leftS p → ¬available 4 crossS p := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxSize 16384 in
theorem threeOnly : ∀ p ∈ choices 5, allWays p → ∀ q ∈ choices 5,
    paired crossS p q → ¬ allWays q := by
  decide +kernel

end Twenty.Twin
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c e : Ring V} {p q r : Pin} {i j : Slot}

def hits (b c : Ring V) (p : Contact) := Bond b (if p.1 then rev c else c) p.2

lemma rr (c : Ring V) : rev (rev c)=c := by funext k;simp [rev]
variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma paired_of (f : Face G M a) (g : Face G M b) (k : Face G M c)
    (ab : Bond a b r) {u v : Contact}
    (ac : hits a c u) (bc : hits b c v) : paired r u v := by
  rcases u with ⟨x,u⟩
  rcases v with ⟨y,v⟩
  cases x <;> cases y
  · exact closeSame S f g k ab bc ac
  · have t : Bond a (rev (rev c)) u := by rw [rr];exact ac
    exact closeDiff S f g (k.rev S.inv) ab bc t
  · exact closeDiff S f g k ab bc ac
  · exact closeSame S f g (k.rev S.inv) ab bc ac

lemma Petal.options (f : Face G M a) (B : Petal G M a i b) (C : Petal G M a j c)
    (di : Dist (j-i)) (m : Meets b c) : ∃ p ∈ choices (j-i), hits b c p := by
  have hn : i≠j := fun e => by rw [e,sub_self] at di; exact (by decide : ¬Dist 0) di
  have out : ¬ Set.range b ⊆ Set.range c := by
    intro g
    exact C.apart hn (g ⟨0,B.zero⟩)
  obtain ⟨u,⟨v,z⟩,t⟩ := Any.first_entrance ⟨b,B.good⟩ ⟨c,C.good⟩ out m
  change c v=b u at z
  change b (u-1) ∉ Set.range c at t
  by_cases w : v.val%2=0
  · obtain ⟨p,h⟩ := existsAt S B.toFace C.toFace z t w
    have l := h.bounded (by rw [B.zero];exact C.apart hn)
    have r := (h.sym C.good.inj).bounded (by rw [C.zero];exact B.apart hn.symm)
    have A : Petal G M (atIndex a (pos i)) 0 b := by simpa using B.shift i
    exact ⟨(false,p),findContact _ di p.r p.s p.w l r false
      (tri S (f.shift S i) B.toFace C.toFace A.edge h ((C.shift i).edge.sym C.good.inj)),h⟩
  · have eq : rev c (1-v)=b u := by simpa [rev]
    obtain ⟨p,h⟩ := existsAt S B.toFace (C.toFace.rev S.inv) eq (by rwa [revRange])
      ((by decide : ∀ k : Pos, k.val%2≠0 → (1-k).val%2=0) v w)
    have l := h.bounded (by rw [B.zero,revRange];exact C.apart hn)
    have r := (h.sym C.good.rev.inj).bounded (by
      change c 1 ∉ Set.range b
      intro e
      obtain ⟨k,v⟩ := e
      rw [C.one] at v
      have low : (pos j+1-pos i).val < 2 := B.edge.only _ _ v.symm
      exact hn ((by decide : ∀ i j : Slot, (pos j+1-pos i).val < 2 → i=j) _ _ low))
    have A : Petal G M (atIndex a (pos i)) 0 b := by simpa using B.shift i
    have U : Bond (atIndex a (pos i)) (rev (rev c)) (gate (j-i)) :=
      by rw [rr]; exact (C.shift i).edge
    exact ⟨(true,p),findContact _ di p.r p.s p.w l r true
      (twist (f.shift S i) B.toFace (C.toFace.rev S.inv) A.edge h U S.hg),h⟩

abbrev Four := Bool × Bool
def L (u : Four) : Four := (u.1,!u.2)
def R (u : Four) : Four := (!u.1,u.2)
def X (u : Four) : Four := (!u.1,!u.2)

structure Grid (G : SimpleGraph V) (M : V → V) (a : Ring V) (i : Slot)
    (D : Four → Ring V) : Prop where
  leaves : ∀ u, Petal G M a i (D u)
  left : ∀ u, Bond (D u) (D (L u)) leftS
  cross : ∀ u, Bond (D u) (D (X u)) crossS
  right : ∀ u, Bond (D u) (D (R u)) rightS ∨ Bond (D u) (D (R u)) longS

variable {D : Four → Ring V} (f : Face G M a) (A : Grid G M a i D)
include f A

lemma Grid.forbid (C : Petal G M a j c) (di : j-i=1 ∨ j-i=9)
    (u : Four) : ¬Meets (D u) c := by
  intro m
  obtain ⟨p,h,-⟩ := (A.leaves u).options S f C (by unfold Dist;tauto) m
  rcases di with z|z <;> rw [z] at h <;> exact List.not_mem_nil h

lemma Grid.single (C : Petal G M a j c) (di : j-i=2 ∨ j-i=3 ∨ j-i=8)
    (u v : Four) (mu : Meets (D u) c) (mv : Meets (D v) c) : u=v := by
  have d : Dist (j-i) := by unfold Dist;tauto
  obtain ⟨p,h,b⟩ := (A.leaves u).options S f C d mu
  obtain ⟨q,t,e⟩ := (A.leaves v).options S f C d mv
  have k {s : Pin} (r : Bond (D u) (D v) s) :=
    paired_of S (A.leaves u).toFace (A.leaves v).toFace C.toFace r b e
  obtain ⟨l,x,r,y⟩ := oneOnly _ di _ h _ t
  rcases (by decide : ∀ u v, u=v ∨ v=L u ∨ v=X u ∨ v=R u) u v with a|a|a|a
  · exact a
  · subst v;exact (l (k (A.left u))).elim
  · subst v;exact (x (k (A.cross u))).elim
  · subst v
    rcases A.right u with w|w
    · exact (r (k w)).elim
    · exact (y (k w)).elim

lemma Grid.branch (C : Petal G M a j c) (di : Dist (j-i))
    (u v : Four) {p : Contact} (b : hits (D u) c p)
    (m : Meets (D v) c) {s : Pin} (r : Bond (D u) (D v) s) :
    available (j-i) s p := by
  obtain ⟨q,t,e⟩ := (A.leaves v).options S f C di m
  exact ⟨q,t,paired_of S (A.leaves u).toFace (A.leaves v).toFace C.toFace r b e⟩

lemma Grid.double (C : Petal G M a j c) (di : j-i=4)
    (u : Four) (mu : Meets (D u) c) (ml : Meets (D (L u)) c) (mx : Meets (D (X u)) c) :
    False := by
  have d : Dist (j-i) := by rw [di];decide
  obtain ⟨p,h,b⟩ := (A.leaves u).options S f C d mu
  have l := A.branch S f C d u _ b ml (A.left u)
  have x := A.branch S f C d u _ b mx (A.cross u)
  rw [di] at h l x
  exact twoOnly _ h l x

lemma Grid.existsFree (C : Petal G M a j c) (di : j-i=5) :
    ∃ u, ¬Meets (D u) c := by
  by_contra! m
  have d : Dist (j-i) := by rw [di];decide
  have ways (u : Four) {p : Contact} (b : hits (D u) c p) : allWays p := by
    unfold allWays
    rw [← di]
    refine ⟨A.branch S f C d _ _ b (m _) (A.left u),
      A.branch S f C d _ _ b (m _) (A.cross u),?_⟩
    exact (A.right u).imp (A.branch S f C d _ _ b (m _)) (A.branch S f C d _ _ b (m _))
  let u : Four := (false,false)
  obtain ⟨p,h,b⟩ := (A.leaves u).options S f C d (m _)
  obtain ⟨q,t,e⟩ := (A.leaves (X u)).options S f C d (m _)
  rw [di] at h t
  exact threeOnly _ h (ways _ b) _ t
    (paired_of S (A.leaves u).toFace (A.leaves (X u)).toFace C.toFace (A.cross u) b e)
    (ways _ e)
end Twenty.Twin
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {i j k l : Slot}

lemma notSymm (h : ¬Meets a b) : ¬Meets b a := fun m => h m.symm

lemma notRev (h : ¬Meets (rev a) (rev b)) : ¬Meets a b := by
  simpa [Meets,revRange] using h

lemma Petal.back (B : Petal G M (rev a) (-i) b) (inv : ∀ x, M (M x)=x) :
    Petal G M a i (rev b) := by simpa [rr] using B.mirror inv

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
variable {D : Four → Ring V} (f : Face G M a) (A : Grid G M a i D)
include S f A

lemma Grid.except (C : Petal G M a j c) (di : j-i=2 ∨ j-i=3 ∨ j-i=8) :
    ∃ w : Four, ∀ u, u≠w → ¬Meets (D u) c := by
  by_cases h : ∃ u, Meets (D u) c
  · obtain ⟨w,m⟩ := h
    exact ⟨w,fun u n e => n (A.single S f C di _ _ e m)⟩
  · exact ⟨(false,false),fun u _ e => h ⟨u,e⟩⟩

lemma Grid.avoid (C : Petal G M a j c) (di : j-i=4) (w : Four) :
    ∃ u, u≠w ∧ ¬Meets (D u) c := by
  obtain ⟨u,p,q,r⟩ := (by decide : ∀ w, ∃ u, u≠w ∧ L u≠w ∧ X u≠w) w
  by_contra! m
  exact A.double S f C di u (m _ p) (m _ q) (m _ r)

lemma Grid.choose3 (B : Petal G M a j b) (C : Petal G M a k c) (E : Petal G M a l d)
    (h : j-i=2) (w : k-i=3) (z : l-i=8) :
    ∃ u, ¬Meets (D u) b ∧ ¬Meets (D u) c ∧ ¬Meets (D u) d := by
  obtain ⟨x,hx⟩ := A.except S f B (.inl h)
  obtain ⟨y,hy⟩ := A.except S f C (.inr (.inl w))
  obtain ⟨v,hv⟩ := A.except S f E (.inr (.inr z))
  obtain ⟨u,p,q,r⟩ := (by decide : ∀ x y z : Four, ∃ u, u≠x ∧ u≠y ∧ u≠z) x y v
  exact ⟨u,hx _ p,hy _ q,hv _ r⟩

omit A in
lemma Grid.nextTo (B : Petal G M a i b) (C : Petal G M a j c)
    (di : j-i=1 ∨ j-i=9) : ¬ Meets b c := by
  intro m
  obtain ⟨p,h,-⟩ := B.options S f C (by unfold Dist;tauto) m
  rcases di with z|z <;> rw [z] at h <;> exact List.not_mem_nil h

def Grids (G : SimpleGraph V) (M : V → V) :=
  ∀ (a : Ring V), Face G M a → ∀ i, ∃ D, Grid G M a i D

omit A in
lemma Grids.six (H : Grids G M) : cycleGraph 128 ⊑ G := by
  obtain ⟨D0,h0⟩ := H _ f 0
  obtain ⟨D1,h1⟩ := H _ f 1
  obtain ⟨D2,h2⟩ := H _ f 2
  obtain ⟨D5,h5⟩ := H _ f 5
  let g := f.rev S.inv
  obtain ⟨D3,h3⟩ := H _ g (-3)
  obtain ⟨D4,h4⟩ := H _ g (-4)
  let B0 := h0.leaves (false,false)
  obtain ⟨v5,e50⟩ := h5.existsFree S f B0 (by decide)
  let B5 := h5.leaves v5
  obtain ⟨v1,_,e15⟩ := h1.avoid S f B5 (by decide) (false,false)
  let B1 := h1.leaves v1
  obtain ⟨w,ex⟩ := h4.except S g (B1.mirror S.inv) (by decide)
  obtain ⟨v4,vn,n40⟩ := h4.avoid S g (B0.mirror S.inv) (by decide) w
  let B4 := (h4.leaves v4).back S.inv
  have e40 : ¬ Meets (rev (D4 v4)) (D0 (false,false)) := notRev (a:=rev (D4 v4)) (by rw [rr];exact n40)
  have e41 : ¬ Meets (rev (D4 v4)) (D1 v1) := notRev (a:=rev (D4 v4)) (by rw [rr];exact ex v4 vn)
  obtain ⟨v2,e24,e25,e20⟩ := h2.choose3 S f B4 B5 B0 (by decide) (by decide) (by decide)
  let B2 := h2.leaves v2
  obtain ⟨v3,n31,n30,n35⟩ := h3.choose3 S g (B1.mirror S.inv) (B0.mirror S.inv)
    (B5.mirror S.inv) (by decide) (by decide) (by decide)
  let B3 := (h3.leaves v3).back S.inv
  have e31 : ¬ Meets (rev (D3 v3)) (D1 v1) := notRev (a:=rev (D3 v3)) (by rw [rr];exact n31)
  have e30 : ¬ Meets (rev (D3 v3)) (D0 (false,false)) := notRev (a:=rev (D3 v3)) (by rw [rr];exact n30)
  have e35 : ¬ Meets (rev (D3 v3)) (D5 v5) := notRev (a:=rev (D3 v3)) (by rw [rr];exact n35)
  have e01 := Grid.nextTo S f B0 B1 (by decide)
  have e12 := Grid.nextTo S f B1 B2 (by decide)
  have e23 := Grid.nextTo S f B2 B3 (by decide)
  have e34 := Grid.nextTo S f B3 B4 (by decide)
  have e45 := Grid.nextTo S f B4 B5 (by decide)
  let q : Fin 6 → Slot := ![0,1,2,3,4,5]
  let y : Fin 6 → Ring V := ![D0 (false,false),D1 v1,D2 v2,rev (D3 v3),rev (D4 v4),D5 v5]
  apply sixLeaves f q y
  · intro u
    fin_cases u
    · exact B0
    · exact B1
    · exact B2
    · exact B3
    · exact B4
    · exact B5
  · intro u v h
    fin_cases u <;> fin_cases v <;> simp [y] <;>
      first | exact (h rfl).elim | assumption | apply notSymm;assumption

end Twenty.Twin
end

section
/-!
# Extending alternating paths of seven edges

An alternating path of the relevant kind is
s — M u — u — x — M x — v — M v — t,
with four nonmatching edges. Its first and last edges may be chosen
independently. Re-center one slot earlier to separate the preceding
choices on the two resulting cycles.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c : Ring V} {x u v s t : V} {i : Slot}

def Fixed (G : SimpleGraph V) (M : V → V) (x u v s t : V) (b : Ring V) :=
  Face G M b ∧ b 0=x ∧ b 19=u ∧ b 2=v ∧ b 17=s ∧ b 4=t

def Rich (G : SimpleGraph V) (M : V → V) :=
  ∀ x u v s t, G.Adj x u → u≠M x → G.Adj (M x) v → v≠x →
    G.Adj (M u) s → s≠u → G.Adj (M v) t → t≠v →
    ∃ b, Fixed G M x u v s t b

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma Face.nextPair (h : Face G M a) {k : Pos} (e : k.val%2=0) :
    a (k+1)=M (a k) := (h.matching S k).mpr e

lemma Face.beforePair (h : Face G M a) {k : Pos} (e : k.val%2=0) :
    a k=M (a (k+1)) := S.flip_match (h.nextPair S e)

lemma twoOptions (ma : ∀ x, G.Adj x (M x)) (x : V) :
    ∃ t : Bool → V, Injective t ∧ ∀ k, G.Adj (M x) (t k) ∧ t k≠x := by
  have h : ∃ z, G.Adj (M x) z ∧ z≠x := by
    by_contra! p
    have q : G.neighborFinset (M x) ⊆ ({x} : Finset V) := by
      intro y hy
      exact Finset.mem_singleton.mpr (p y ((G.mem_neighborFinset _ _).mp hy))
    have b := Finset.card_le_card q
    rw [G.card_neighborFinset_eq_degree,S.hd,Finset.card_singleton] at b
    omega
  obtain ⟨y,hy,n⟩ := h
  obtain ⟨z,hz,xz,yz⟩ := fourth S.hd (ma x).symm hy n.symm
  refine ⟨fun k => if k then z else y,?_,?_⟩
  · intro i j
    cases i <;> cases j <;> simp [yz,yz.symm]
  · intro i
    cases i
    · exact ⟨hy,n⟩
    · exact ⟨hz,xz.symm⟩

lemma offset (H : Rich G M) (xu : G.Adj x u) (ux : u≠M x)
    (xv : G.Adj (M x) v) (vx : v≠x) (us : G.Adj (M u) s) (su : s≠u)
    (B : Fixed G M x u v s t b) :
    ∃ z d, Fixed G M x u v s z d ∧ b 15≠d 15 ∧ G.Adj (M v) z ∧ z≠v := by
  obtain ⟨f,-,-,-,e,-⟩ := B
  obtain ⟨w,h,hw,ne⟩ := fourth S.hd (f.good.step 16) (f.good.step 15).symm
    (f.good.inj.ne (by decide))
  have y : b 16=M s := (f.beforePair S (k:=16) (by decide)).trans (congrArg M e)
  rw [y] at h
  change b 17≠w at hw
  rw [e] at hw
  obtain ⟨a,g,z,j,k,o,l⟩ := H (M u) s x w v us (by rwa [S.inv])
    (by rw [S.inv];exact xu.symm) (by intro e;exact ux (by rw [e,S.inv]))
    h hw.symm xv vx
  let d := atIndex a (pos 1)
  have gd : Face G M d := g.shift S 1
  have d2 : d 2=v := l
  have d3 : d 3=M v := (gd.slot S 1).trans (congrArg M d2)
  refine ⟨d 4,d,⟨gd,k,?_,d2,j,rfl⟩,?_,?_,?_⟩
  · change a 1=u
    rw [g.entry,z,S.inv]
  · change b 15≠a 17
    rwa [o]
  · rw [← d3];exact gd.good.step 3
  · rw [← d2];exact gd.good.inj.ne (by decide)

lemma forkRow (H : Rich G M) (xu : G.Adj x u) (ux : u≠M x)
    (xv : G.Adj (M x) v) (vx : v≠x) (us : G.Adj (M u) s) (su : s≠u)
    {T : Bool → V} (ti : Injective T) (ht : ∀ k, G.Adj (M v) (T k) ∧ T k≠v) :
    ∃ D : Bool → Ring V, (∀ k, Fixed G M x u v s (T k) (D k)) ∧
      D false 15≠D true 15 := by
  obtain ⟨b,B⟩ := H x u v s (T false) xu ux xv vx us su (ht _).1 (ht _).2
  obtain ⟨c,C⟩ := H x u v s (T true) xu ux xv vx us su (ht _).1 (ht _).2
  have pair {m n : Ring V} (p : Fixed G M x u v s (T false) m)
      (q : Fixed G M x u v s (T true) n) (l : m 15≠n 15) :
      ∃ D : Bool → Ring V, (∀ k, Fixed G M x u v s (T k) (D k)) ∧ D false 15≠D true 15 :=
    ⟨fun k => if k then n else m,by intro k;cases k;exact p;exact q,l⟩
  by_cases h : b 15=c 15
  · obtain ⟨z,d,P,e,w,n⟩ := offset S H xu ux xv vx us su B
    have f : G.Adj (M v) v := by
      obtain ⟨g,-,-,t,-⟩ := B
      have r : b 3=M v := (g.slot S 1).trans (congrArg M t)
      rw [← r,← t];exact (g.good.step 2).symm
    rcases three S.hd f (ht false).1 (ht true).1 w (ht _).2.symm (ht _).2.symm
        (ti.ne (by decide)) with q|q|q
    · exact (n q).elim
    · exact pair (q ▸ P) C (by rw [← h];exact e.symm)
    · exact pair B (q ▸ P) e
  · exact pair B C h

end Twenty.Twin
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c : Ring V} {x u v s t l m : V} {i : Slot}
variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma common (B : Fixed G M x u v s t b) (C : Fixed G M x u v l m c) :
    b 18=c 18 ∧ b 19=c 19 ∧ b 0=c 0 ∧ b 1=c 1 ∧ b 2=c 2 ∧ b 3=c 3 := by
  obtain ⟨f,z,h,q,-⟩ := B
  obtain ⟨g,r,k,p,-⟩ := C
  have left : b 18=c 18 := (f.beforePair S (k:=18) (by decide)).trans
    ((congrArg M (h.trans k.symm)).trans (g.beforePair S (k:=18) (by decide)).symm)
  have right : b 3=c 3 := (f.slot S 1).trans
    ((congrArg M (q.trans p.symm)).trans (g.slot S 1).symm)
  exact ⟨left,h.trans k.symm,z.trans r.symm,
    f.entry.trans ((congrArg M (z.trans r.symm)).trans g.entry.symm),q.trans p.symm,right⟩

lemma crossPair (B : Fixed G M x u v s t b) (C : Fixed G M x u v l m c)
    (h : s≠l) (q : t≠m) : Bond b c crossS := by
  obtain ⟨e18,e19,e0,e1,e2,e3⟩ := common S B C
  refine strict B.1.good C.1.good S.hg ?_ ?_ ?_
  · intro j hj
    change j.val<6 at hj
    rcases (by decide : ∀ j : Pos, j.val<6 → j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) j hj with
      rfl|rfl|rfl|rfl|rfl|rfl
    · exact e18
    · exact e19
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  · change b 17≠c 17
    rw [B.2.2.2.2.1,C.2.2.2.2.1]
    exact h
  · change b 4≠c 4
    rw [B.2.2.2.2.2,C.2.2.2.2.2]
    exact q

lemma leftPair (B : Fixed G M x u v s t b) (C : Fixed G M x u v s m c)
    (h : b 15≠c 15) (q : t≠m) : Bond b c leftS := by
  obtain ⟨e18,e19,e0,e1,e2,e3⟩ := common S B C
  have e17 := B.2.2.2.2.1.trans C.2.2.2.2.1.symm
  have e16 : b 16=c 16 := (B.1.beforePair S (k:=16) (by decide)).trans
    ((congrArg M e17).trans (C.1.beforePair S (k:=16) (by decide)).symm)
  refine strict B.1.good C.1.good S.hg ?_ h ?_
  · intro j hj
    change j.val<8 at hj
    rcases (by decide : ∀ j : Pos, j.val<8 → j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨
      j=6 ∨ j=7) j hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact e16
    · exact e17
    · exact e18
    · exact e19
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  · change b 4≠c 4
    rw [B.2.2.2.2.2,C.2.2.2.2.2]
    exact q

lemma rightPair (B : Fixed G M x u v s t b) (C : Fixed G M x u v l t c)
    (h : s≠l) : Bond b c rightS ∨ Bond b c longS := by
  obtain ⟨e18,e19,e0,e1,e2,e3⟩ := common S B C
  have e4 := B.2.2.2.2.2.trans C.2.2.2.2.2.symm
  have e5 : b 5=c 5 := (B.1.slot S 2).trans
    ((congrArg M e4).trans (C.1.slot S 2).symm)
  have n : b 17≠c 17 := by rw [B.2.2.2.2.1,C.2.2.2.2.1];exact h
  have prev (j : Pos) (hj : j.val<8) : b (j+18)=c (j+18) := by
    rcases (by decide : ∀ j : Pos, j.val<8 → j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨
      j=6 ∨ j=7) j hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact e18
    · exact e19
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
  by_cases e6 : b 6=c 6
  · have e7 : b 7=c 7 := (B.1.slot S 3).trans
      ((congrArg M e6).trans (C.1.slot S 3).symm)
    right
    refine strict B.1.good C.1.good S.hg ?_ n ?_
    · intro j hj
      change j.val<10 at hj
      rcases (by decide : ∀ j : Pos, j.val<10 → j.val<8 ∨ j=8 ∨ j=9) j hj with z|rfl|rfl
      · exact prev _ z
      · exact e6
      · exact e7
    · change b 8 ≠ c 8
      intro e8
      have e9 : b 9=c 9 := (B.1.slot S 4).trans
        ((congrArg M e8).trans (C.1.slot S 4).symm)
      exact (B.1.good.atIndex 18).flip.apart (C.1.good.atIndex 18).flip S.hg
        e18 n 9 9 (by decide) (by decide) (by decide) e9
  · exact .inl (strict B.1.good C.1.good S.hg prev n e6)

lemma setupGrid (H : Rich G M) (ma : ∀ x, G.Adj x (M x)) :
    Grids G M := by
  intro a f i
  let z := atIndex a (pos i)
  have g : Face G M z := f.shift S i
  obtain ⟨u,hu,n1,n9⟩ := fourth S.hd (g.good.step 0) (g.good.step 19).symm
    (g.good.inj.ne (by decide))
  obtain ⟨v,hv,n0,n2⟩ := fourth S.hd (g.good.step 0).symm (g.good.step 1)
    (g.good.inj.ne (by decide))
  obtain ⟨P,pi,hp⟩ := twoOptions S ma u
  obtain ⟨Q,qi,hq⟩ := twoOptions S ma v
  have ex (r : Bool) : ∃ D : Bool → Ring V,
      (∀ k, Fixed G M (z 0) u v (P r) (Q k) (D k)) ∧ D false 15≠D true 15 :=
    forkRow S H hu (by rw [←g.entry];exact n1.symm) (by rw [←g.entry];exact hv)
      n0.symm (hp r).1 (hp r).2 qi hq
  choose D fixed ne using ex
  refine ⟨fun k => D k.1 k.2,?_,?_,?_,?_⟩
  · rintro ⟨r,k⟩
    obtain ⟨B,e0,e9,e2,-⟩ := fixed r k
    refine ⟨B,strict f.good B.good S.hg ?_ ?_ ?_⟩
    · intro j hj
      change j.val<2 at hj
      rcases (by decide : ∀ j : Pos, j.val<2 → j=0 ∨ j=1) j hj with rfl|rfl
      · exact e0.symm
      · exact g.entry.trans (B.entry.trans (congrArg M e0)).symm
    · exact fun e => n9 (e.trans e9)
    · exact fun e => n2 (e.trans e2)
  · rintro ⟨r,k⟩
    apply leftPair S (fixed r k) (fixed r (!k))
    · cases k
      · exact ne _
      · exact (ne _).symm
    · exact qi.ne (by cases k <;> decide)
  · rintro ⟨r,k⟩
    exact crossPair S (fixed r k) (fixed (!r) (!k))
      (pi.ne (by cases r <;> decide)) (qi.ne (by cases k <;> decide))
  · rintro ⟨r,k⟩
    exact rightPair S (fixed r k) (fixed (!r) k) (pi.ne (by cases r <;> decide))

omit S in
theorem local_seven (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (ma : ∀ x, G.Adj x (M x)) (inv : ∀ x, M (M x)=x)
    (alt : Alternates G M) (H : Rich G M) (ga : Good G a) :
    cycleGraph 32 ⊑ G ∨ cycleGraph 128 ⊑ G := by
  by_cases h : cycleGraph 32 ⊑ G
  · exact .inl h
  have S : Rules G M := ⟨hd,hg,inv,alt,h⟩
  have P := setupGrid S H ma
  by_cases e : a 1=M (a 0)
  · exact .inr (P.six S ⟨ga,e⟩)
  have y : a 2=M (a 1) := Classical.byContradiction (fun u => e ((alt _ ga 0).mpr u))
  exact .inr (P.six S ⟨ga.atIndex 1,y⟩)

end Twenty.Twin
end
#print axioms Twenty.Twin.local_seven
