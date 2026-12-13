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
# A local sufficient condition at girth twenty

Let a finite cubic graph of girth twenty with no odd cycle carry a
perfect matching. Suppose every shortest cycle alternates with respect
to this matching. Assume that every ordered three-edge path whose middle
edge belongs to the matching has two shortest cycle completions differing
at the first free exit after the next forced matching edge. Then there
is a cycle of length 32 or 128. No symmetry hypothesis is used.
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
  ma : ∀ x, G.Adj x (M x)
  inv : ∀ x, M (M x)=x
  alt : Alternates G M
  odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G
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
# Aligning all the matching slots around one central face

In a graph with no odd cycle, the length parity of a walk is determined
by its endpoints. The proof cuts any repeated vertex out of a shortest
odd closed walk.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {x y z : V} {n m : ℕ} {a b : Ring V}

def Reach (G : SimpleGraph V) (x y : V) (n : ℕ) :=
  ∃ f : ℕ → V, f 0=x ∧ f n=y ∧ ∀ i, i<n → G.Adj (f i) (f (i+1))

lemma Reach.trans (A : Reach G x y n) (B : Reach G y z m) : Reach G x z (n+m) := by
  obtain ⟨f,rfl,rfl,hf⟩ := A
  obtain ⟨g,e,rfl,hg⟩ := B
  let p (i : ℕ) := if i<n then f i else g (i-n)
  have left (i : ℕ) (h : i≤n) : p i=f i := by
    rcases h.eq_or_lt with rfl|l
    · simp [p,e]
    · exact if_pos l
  have right (i : ℕ) (h : n ≤ i) : p i=g (i-n) := if_neg (not_lt.mpr h)
  refine ⟨p,left 0 (by omega),by rw [right _ (by omega),Nat.add_sub_cancel_left],?_⟩
  intro i hi
  by_cases h : i<n
  · rw [left _ h.le,left _ h]
    exact hf i h
  rw [right _ (by omega),right _ (by omega),show i+1-n=i-n+1 by omega]
  exact hg _ (by omega)

lemma Reach.symm (A : Reach G x y n) : Reach G y x n := by
  obtain ⟨f,rfl,rfl,hf⟩ := A
  refine ⟨fun i => f (n-i),by simp,by simp,?_⟩
  intro i hi
  dsimp only
  rw [show n-i=n-(i+1)+1 by omega]
  exact (hf _ (by omega)).symm

lemma Reach.ring (h : Good G a) (i : Pos) : Reach G (a 0) (a i) i.val :=
  ⟨fun j => a ↑j,by simp,by simp,(h.path i.val).step⟩

def Based (G : SimpleGraph V) (x : V) (a : Ring V) :=
  ∃ n, n%2=0 ∧ Reach G x (a 0) n

lemma Based.root (x : V) (h : a 0=x) : Based G x a :=
  ⟨0,rfl,fun _ => x,rfl,h.symm,fun i e => by omega⟩

lemma Based.shift (h : Based G x a) (ga : Good G a) (i : Slot) :
    Based G x (atIndex a (pos i)) := by
  obtain ⟨n,e,p⟩ := h
  refine ⟨n+(pos i).val,by rw [pos_val];omega,?_⟩
  simpa [atIndex] using p.trans (Reach.ring ga (pos i))

lemma Based.neighbor (h : Based G x a) (ga : Good G a) {i : Slot}
    (e : b 0=a (pos i)) : Based G x b := by
  obtain ⟨n,t,p⟩ := h
  exact ⟨n+(pos i).val,by rw [pos_val];omega,e.symm ▸ p.trans (Reach.ring ga (pos i))⟩

lemma Reach.even (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G)
    (h : Reach G x x n) : n%2=0 := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    obtain ⟨f,rfl,e,hf⟩ := h
    by_contra no
    by_cases rep : ∃ i j, i<j ∧ j<n ∧ f i=f j
    · obtain ⟨i,j,ij,jn,s⟩ := rep
      have p : Reach G (f i) (f i) (j-i) := by
        refine ⟨fun l => f (i+l),by simp,?_,fun k hk => ?_⟩
        · simpa [Nat.add_sub_of_le ij.le] using s.symm
        · dsimp only
          rw [← add_assoc]
          exact hf _ (by omega)
      have q : Reach G (f 0) (f i) i := ⟨f,rfl,rfl,fun k hk => hf k (by omega)⟩
      have r : Reach G (f i) (f 0) (n-j) := by
        refine ⟨fun l => f (j+l),by simpa using s.symm,?_,fun k hk => ?_⟩
        · simpa [Nat.add_sub_of_le jn.le] using e
        · dsimp only
          rw [← add_assoc]
          exact hf _ (by omega)
      have := ih _ (by omega) p
      have := ih _ (by omega) (q.trans r)
      omega
    have n3 : 3≤n := by
      by_contra! v
      have e1 : n=1 := by omega
      subst n
      exact (hf 0 (by decide)).ne e.symm
    let : NeZero n := ⟨by omega⟩
    have cyc : cycleGraph n ⊑ G := by
      apply makeCycle (fun i => f i.val)
      · intro i j eij
        rcases lt_trichotomy i.val j.val with l|l|l
        · exact (rep ⟨_,_,l,j.isLt,eij⟩).elim
        · exact Fin.ext l
        · exact (rep ⟨_,_,l,i.isLt,eij.symm⟩).elim
      · intro i
        have hv := hf i.val i.isLt
        rw [Fin.val_add,show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt (show 1 < n by omega)]
        by_cases z : i.val+1<n
        · rwa [Nat.mod_eq_of_lt z]
        rw [show i.val+1=n by omega,Nat.mod_self]
        rwa [show i.val+1=n by omega,e] at hv
    exact (odd (n/2) (by omega)) ((show n=2*(n/2)+1 by omega) ▸ cyc)

lemma Based.parity [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
    (ha : Based G x a) (hb : Based G x b) (ga : Good G a) (gb : Good G b) {i j : Pos}
    (e : a i=b j) : i.val%2 = j.val%2 := by
  obtain ⟨n,hn,p⟩ := ha
  obtain ⟨m,hm,q⟩ := hb
  have l := p.trans (Reach.ring ga i)
  have r := q.trans (Reach.ring gb j)
  rw [e] at l
  have := (l.trans r.symm).even S.odd
  omega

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

lemma existsBond {x : V} (ga : Face G M a) (gb : Face G M b)
    (aa : Based G x a) (ab : Based G x b) (hne : ¬ Set.range a ⊆ Set.range b)
    (hm : Meets a b) : ∃ p, Bond a b p := by
  classical
  obtain ⟨i,⟨j,e⟩,out⟩ := Any.first_entrance ⟨a,ga.good⟩ ⟨b,gb.good⟩ hne hm
  change b j=a i at e
  change a (i-1) ∉ Set.range b at out
  have par := aa.parity S ab ga.good gb.good e.symm
  have ei : i.val%2=0 := by
    by_contra bad
    have f : ∀ z : Pos, z.val%2≠0 → (z-1).val%2=0 := by decide
    have u := (ga.matching S (i-1)).mpr (f i bad)
    have v := (gb.matching S (j-1)).mpr (f j (by omega))
    rw [sub_add_cancel] at u v
    rw [e,u] at v
    have eq := congrArg M v
    rw [S.inv,S.inv] at eq
    exact out ⟨_,eq.symm⟩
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

lemma Petal.contact (f : Face G M a) (h : Petal G M a i b) (e : Petal G M a j c)
    (hn : i≠j) (m : Meets b c) : ∃ p ∈ casesFor (j-i), Bond b c p := by
  have root : Based G (a 0) a := Based.root _ rfl
  have out : ¬ Set.range b ⊆ Set.range c := by
    intro g
    exact e.apart hn (g ⟨0,h.zero⟩)
  obtain ⟨p,hp⟩ := existsBond S h.toFace e.toFace
    (root.neighbor f.good h.zero) (root.neighbor f.good e.zero) out m
  exact ⟨p,h.candidates S f e hn hp,hp⟩

end Twenty.Twin
end

section
/-!
# Three mutually contacting neighbors are impossible

The tests only inspect the alignment of equal vertices and the mixed
lengths around triangles and quadrangles. The auxiliary test 'coherent'
says that the first common vertex of A and B has only one name on C.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin

def coherent (p q r : Pin) : Prop :=
  (p.r-q.r).val < q.width →
    (p.s-r.r).val < r.width ∧ p.s-r.r=p.r-q.r+q.s-r.s

def compatible (p q r : Pin) : Prop :=
  coherent p q r ∧ coherent q p r.sym ∧
  coherent p.sym r q ∧ coherent r p.sym q.sym ∧
  coherent q.sym r.sym p ∧ coherent r.sym q.sym p.sym ∧
  Tri p r q.sym

def possible (i j : Slot) (p q r : Pin) : Prop :=
  compatible p q r ∧
  Quad (gate 0) p r (gate j).sym ∧
  Quad (gate 0) q r.sym (gate i).sym ∧
  Quad (gate i) p.sym q (gate j).sym

def sibling : Pin := ⟨9,9,2⟩

instance (p q r : Pin) : Decidable (coherent p q r) := by unfold coherent;infer_instance
instance (p q r : Pin) : Decidable (compatible p q r) := by unfold compatible;infer_instance
instance (i j : Slot) (p q r : Pin) : Decidable (possible i j p q r) := by unfold possible;infer_instance

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 8192 in
theorem noSibling : ∀ d : Slot, ∀ p ∈ casesFor d, ∀ q ∈ casesFor d,
    ¬ compatible sibling p q := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 8192 in
theorem noThree : ∀ i j : Slot, i.val < j.val →
    ∀ p ∈ casesFor i, ∀ q ∈ casesFor j, ∀ r ∈ casesFor (j-i),
    ¬ possible i j p q r := by
  decide +kernel

end Twenty.Twin
end

section
/-!
# Triangle-free intersection graphs of exterior faces

At most two choices are marked at each slot. When both are marked
their intersection must be the interval of three slots centered on the
attachment. Reuse a triangle or a quadrangle through the central face
to exclude every three pairwise meeting choices.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {p q r : Pin} {i j k : Slot}

lemma consistent (gc : Injective c) (ab : Bond a b p) (ac : Bond a c q) (bc : Bond b c r) :
    coherent p q r := by
  intro h
  have w := ac.eq (pos (p.r-q.r))
    (by rw [pos_val];unfold Pin.size;omega)
  rw [← pos_add,sub_add_cancel,← pos_add,ab.zero] at w
  have l := bc.only _ _ w
  have m := bc.matchAt gc w
  rw [← pos_sub,pos_val] at l
  rw [← pos_sub,← pos_sub] at m
  exact ⟨by unfold Pin.size at l;omega, pos_inj m⟩

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma compatible_of (ga : Face G M a) (gb : Face G M b) (gc : Face G M c)
    (ab : Bond a b p) (ac : Bond a c q) (bc : Bond b c r) : compatible p q r := by
  have x := ga.good.inj
  have y := gb.good.inj
  have z := gc.good.inj
  have ba := ab.sym y
  have ca := ac.sym z
  have cb := bc.sym z
  exact ⟨consistent z ab ac bc,consistent y ac ab cb,
    consistent z ba bc ac,consistent x bc ba ca,
    consistent y ca cb ab,consistent x cb ca ba,tri S ga gb gc ab bc ca⟩

lemma excludeSibling (f : Face G M a) (B : Petal G M a i b)
    (C : Petal G M a i c) (D : Petal G M a j d) (ne : i ≠ j)
    (bc : Bond b c sibling) (bd : Meets b d) (cd : Meets c d) : False := by
  obtain ⟨q,hq,e⟩ := B.contact S f D ne bd
  obtain ⟨r,hr,t⟩ := C.contact S f D ne cd
  exact noSibling _ _ hq _ hr (compatible_of S B.toFace C.toFace D.toFace bc e t)

lemma excludeOrdered (f : Face G M a) (B : Petal G M a i b)
    (C : Petal G M a j c) (D : Petal G M a k d)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (lt : (j-i).val < (k-i).val)
    (bc : Meets b c) (bd : Meets b d) (cd : Meets c d) : False := by
  obtain ⟨p,hp,t⟩ := B.contact S f C ij bc
  obtain ⟨q,hq,u⟩ := B.contact S f D ik bd
  obtain ⟨r,hr,v⟩ := C.contact S f D jk cd
  have e : (k-i)-(j-i)=k-j := by abel
  rw [← e] at hr
  apply noThree _ _ lt p hp q hq r hr
  let F := f.shift S i
  have X : Petal G M (atIndex a (pos i)) 0 b := by simpa using B.shift i
  have Y := C.shift i
  have Z := D.shift i
  have w := Y.edge.sym C.good.inj
  have z := Z.edge.sym D.good.inj
  exact ⟨compatible_of S B.toFace C.toFace D.toFace t u v,
    quad S F B.toFace C.toFace D.toFace X.edge t v z,
    quad S F B.toFace D.toFace C.toFace X.edge u (v.sym D.good.inj) w,
    quad S F C.toFace B.toFace D.toFace Y.edge (t.sym C.good.inj) u z⟩

lemma excludeTriple (f : Face G M a) (B : Petal G M a i b)
    (C : Petal G M a j c) (D : Petal G M a k d)
    (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (bc : Meets b c) (bd : Meets b d) (cd : Meets c d) : False := by
  rcases lt_or_gt_of_ne (show (j-i).val ≠ (k-i).val from
      fun h => jk (sub_left_inj.mp (Fin.ext h))) with l|l
  · exact excludeOrdered S f B C D ij ik jk l bc bd cd
  · exact excludeOrdered S f B D C ik ij jk.symm l bd bc cd.symm

omit S [Fintype V] [DecidableRel G.Adj] in
def slotOf (i : Pos) : Slot := ⟨i.val/2,by omega⟩

omit S [Fintype V] [DecidableRel G.Adj] in
def twinOf (i : Pos) : Bool := decide (i.val%2=1)

structure Twins (G : SimpleGraph V) (M : V → V) (a : Ring V) (D : Pos → Ring V) : Prop where
  leaves : ∀ i, Petal G M a (slotOf i) (D i)
  twins : ∀ i j, i≠j → slotOf i=slotOf j → Bond (D i) (D j) sibling

lemma Twins.free {D : Pos → Ring V} (f : Face G M a) (T : Twins G M a D)
    (i j k : Pos) (ij : i≠j) (ik : i≠k) (jk : j≠k) (e : Meets (D i) (D j))
    (h : Meets (D i) (D k)) (l : Meets (D j) (D k)) : False := by
  have ni : slotOf i ≠ slotOf j ∨ slotOf i ≠ slotOf k := by
    exact (by decide +kernel : ∀ u v w : Pos, u≠v → u≠w → v≠w →
      slotOf u ≠ slotOf v ∨ slotOf u ≠ slotOf w) i j k ij ik jk
  by_cases p : slotOf i=slotOf j
  · exact excludeSibling S f (T.leaves i) (p.symm ▸ T.leaves j) (T.leaves k)
      (ni.resolve_left (not_not.mpr p)) (T.twins i j ij p) h l
  by_cases q : slotOf i=slotOf k
  · exact excludeSibling S f (T.leaves i) (q.symm ▸ T.leaves k) (T.leaves j)
      p (T.twins i k ik q) e l.symm
  by_cases r : slotOf j=slotOf k
  · exact excludeSibling S f (T.leaves j) (r.symm ▸ T.leaves k) (T.leaves i)
      (Ne.symm p) (T.twins j k jk r) e.symm h.symm
  exact excludeTriple S f (T.leaves i) (T.leaves j) (T.leaves k) p q r e h l

end Twenty.Twin
end

section
/-!
# One matching edge and its two incident nonmatching edges

-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {i : Slot}

structure Frame (a b : Ring V) : Prop where
  zero : a 0=b 0
  one : a 1=b 1
  left : a 19=b 19
  right : a 2=b 2

def Extend (G : SimpleGraph V) (M : V → V) :=
  ∀ x u v, G.Adj x u → u ≠ M x → G.Adj (M x) v → v ≠ x →
    ∃ b c, Face G M b ∧ Face G M c ∧ b 0=x ∧ b 19=u ∧ b 2=v ∧ Frame b c ∧ b 4 ≠ c 4

lemma Frame.sym (h : Frame a b) : Frame b a :=
  ⟨h.zero.symm,h.one.symm,h.left.symm,h.right.symm⟩

lemma Frame.trans (h : Frame a b) (k : Frame b c) : Frame a c :=
  ⟨h.zero.trans k.zero,h.one.trans k.one,h.left.trans k.left,h.right.trans k.right⟩

lemma Frame.rev (h : Frame a b) : Frame (Twenty.rev a) (Twenty.rev b) :=
  ⟨h.one,h.zero,h.right,h.left⟩

lemma Frame.transfer (h : Frame b c) (P : Petal G M a i b) (f : Face G M c)
    (g : Face G M a) (hg : Girth G) : Petal G M a i c := by
  refine ⟨f,strict g.good f.good hg ?_ ?_ ?_⟩
  · intro z hz
    change z.val<2 at hz
    rcases (by decide : ∀ z : Pos, z.val<2 → z=0 ∨ z=1) z hz with rfl|rfl
    · exact (P.edge.eq 0 (show (0:Pos).val<2 by decide)).trans h.zero
    · exact (P.edge.eq 1 (show (1:Pos).val<2 by decide)).trans h.one
  · exact fun u => P.edge.privateLeft 19 (u.trans h.left.symm)
  · exact fun u => P.edge.privateRight 2 (u.trans h.right.symm)

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma exterior (F : Extend G M) (f : Face G M a) (i : Slot) : ∃ b, Petal G M a i b := by
  let c := atIndex a (pos i)
  have g : Face G M c := f.shift S i
  obtain ⟨u,hu,h1,h9⟩ := fourth S.hd (g.good.step 0) (g.good.step 19).symm
    (g.good.inj.ne (by decide))
  obtain ⟨v,hv,h0,h2⟩ := fourth S.hd (g.good.step 0).symm (g.good.step 1)
    (g.good.inj.ne (by decide))
  obtain ⟨b,-,fb,-,e0,e9,e2,-⟩ := F (c 0) u v hu (by rw [← g.entry];exact h1.symm)
    (by rw [← g.entry];exact hv) h0.symm
  refine ⟨b,fb,strict f.good fb.good S.hg ?_ ?_ ?_⟩
  · intro z hz
    change z.val<2 at hz
    rcases (by decide : ∀ z : Pos, z.val<2 → z=0 ∨ z=1) z hz with rfl|rfl
    · exact e0.symm
    · exact g.entry.trans (fb.entry.trans (congrArg M e0)).symm
  · exact fun e => h9 (e.trans e9)
  · exact fun e => h2 (e.trans e2)

lemma Frame.more (f : Face G M a) (g : Face G M b) (h : Frame a b) :
    a 3=b 3 ∧ a 18=b 18 := by
  have p : a 3=M (a 2) := f.slot S 1
  have q : b 3=M (b 2) := g.slot S 1
  have u : a 18=M (a 19) := S.flip_match (f.slot S 9)
  have v : b 18=M (b 19) := S.flip_match (g.slot S 9)
  exact ⟨by rw [p,q,h.right],by rw [u,v,h.left]⟩

end Twenty.Twin
end

section
/-!
# Six disjoint choices from twenty

The classical triangle-free Ramsey recurrence. The improvement at
nine vertices uses that an odd order graph has an even-degree vertex.
-/
open SimpleGraph Function
namespace Twenty.Twin

private def Bound (n k : ℕ) :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    n ≤ Fintype.card V →
    (∀ i j l, G.Adj i j → G.Adj i l → G.Adj j l → False) →
    ∃ f : Fin k → V, Injective f ∧ ∀ i j, i≠j → ¬G.Adj (f i) (f j)

private theorem step {n k m : ℕ} (prev : Bound n k) (hm : 0 < m)
    (enough : n+k+1 ≤ m ∨ (n+k=m ∧ Odd m ∧ Odd k)) : Bound m (k+1) := by
  classical
  intro V _ G size free
  have pick : ∃ x : V, G.degree x ≥ k+1 ∨ n ≤ Gᶜ.degree x := by
    by_contra! h
    have card : m=Fintype.card V ∧ Odd m ∧ Odd k := by
      obtain ⟨x⟩ := Fintype.card_pos_iff.mp (hm.trans_le size)
      obtain ⟨a,b⟩ := h x
      rw [G.degree_compl] at b
      rcases enough with e|⟨e,p,q⟩
      · omega
      · exact ⟨by omega,p,q⟩
    obtain ⟨r,hr⟩ := G.even_card_odd_degree_vertices
    have all : (Finset.univ.filter fun x => Odd (G.degree x))=Finset.univ := by
      apply Finset.filter_true_of_mem
      intro x _
      obtain ⟨a,b⟩ := h x
      rw [G.degree_compl] at b
      have e : G.degree x=k := by rcases enough with e|⟨e,-⟩ <;> omega
      exact e.symm ▸ card.2.2
    rw [all,Finset.card_univ,← card.1] at hr
    obtain ⟨s,hs⟩ := card.2.1
    omega
  obtain ⟨x,hx⟩ := pick
  rcases hx with high|low
  · obtain ⟨g⟩ := Embedding.nonempty_of_card_le (α:=Fin (k+1)) (β:=G.neighborSet x)
      (by rw [Fintype.card_fin,G.card_neighborSet_eq_degree];exact high)
    exact ⟨fun i => (g i).val,Subtype.val_injective.comp g.injective,
      fun i j _ => free x _ _ (g i).property (g j).property⟩
  · let s := Gᶜ.neighborSet x
    obtain ⟨g,inj,ind⟩ := prev s (G.induce s)
      (by unfold s; rw [Gᶜ.card_neighborSet_eq_degree];exact low)
      (fun _ _ _ => free _ _ _)
    have p (i) : x≠(g i).val ∧ ¬G.Adj x (g i).val :=
      (G.compl_adj _ _).mp (g i).property
    refine ⟨Fin.cons x (fun i => (g i).val),Fin.cons_injective_iff.mpr
      ⟨?_,Subtype.val_injective.comp inj⟩,?_⟩
    · rintro ⟨i,e⟩
      exact (p i).1 e.symm
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
      · exact (hij rfl).elim
      · exact (p _).2
      · exact fun e => (p _).2 e.symm
      · exact ind _ _ (fun e => hij (congrArg Fin.succ e))

theorem six (R : Fin 20 → Fin 20 → Prop) (sym : ∀ i j, R i j → R j i)
    (free : ∀ i j k, i≠j → i≠k → j≠k → R i j → R i k → R j k → False) :
    ∃ f : Fin 6 → Fin 20, Injective f ∧ ∀ i j, i≠j → ¬R (f i) (f j) := by
  have b1 : Bound 1 1 := by
    intro V _ G h _
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp h
    exact ⟨fun _ => x,fun i j _ => Subsingleton.elim i j,
      fun i j ne => (ne (Subsingleton.elim i j)).elim⟩
  have b2 : Bound 3 2 := step b1 (by decide) (.inl (by decide))
  have b3 : Bound 6 3 := step b2 (by decide) (.inl (by decide))
  have b4 : Bound 9 4 := step b3 (by decide) (.inr ⟨rfl,⟨4,rfl⟩,⟨1,rfl⟩⟩)
  have b5 : Bound 14 5 := step b4 (by decide) (.inl (by decide))
  have b6 : Bound 20 6 := step b5 (by decide) (.inl (by decide))
  let G : SimpleGraph (Fin 20) := {
    Adj := fun i j => i≠j ∧ R i j
    symm := ⟨fun i j h => ⟨h.1.symm,sym i j h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  obtain ⟨f,inj,ind⟩ := b6 _ G (by simp)
    (fun i j k a b c => free i j k a.1 b.1 c.1 a.2 b.2 c.2)
  exact ⟨f,inj,fun i j ne h => ind i j ne ⟨inj.ne ne,h⟩⟩

end Twenty.Twin
end

section
/-!
# Multiple completions of one frame force a 128-cycle

Mark two exterior neighbors at each matching slot. Choose them so that
their intersection is the five-edge path forced by the frame.
The resulting twenty faces have a triangle-free intersection graph.
The elementary Ramsey bound gives six disjoint ones.
-/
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

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

omit S [Fintype V] [DecidableRel G.Adj] in
lemma fork_right (nr : Extend G M) (f : Face G M a) :
    ∃ b c, Face G M b ∧ Face G M c ∧ Frame a b ∧ Frame a c ∧ b 4≠c 4 := by
  obtain ⟨b,c,h,k,e,u,v,t,n⟩ := nr (a 0) (a 19) (a 2) (f.good.step 19).symm
    f.before (by rw [← f.entry];exact f.good.step 1) f.after
  have q : Frame a b := ⟨e.symm,by rw [h.entry,f.entry,e],u.symm,v.symm⟩
  exact ⟨b,c,h,k,q,q.trans t,n⟩

lemma fork (nr : Extend G M) (f : Face G M a) :
    ∃ b c, Face G M b ∧ Face G M c ∧ Frame a b ∧ Frame a c ∧ b 4≠c 4 ∧ b 17≠c 17 := by
  obtain ⟨b,c,h,k,u,v,n⟩ := fork_right nr f
  by_cases eq : b 17=c 17
  · obtain ⟨d,e,gd,ge,fd,fe,ne⟩ := fork_right nr (f.rev S.inv)
    have rd : Frame a (rev d) := by simpa [show rev (rev a)=a by funext i;simp [rev]] using fd.rev
    have re : Frame a (rev e) := by simpa [show rev (rev a)=a by funext i;simp [rev]] using fe.rev
    have one : ∃ z, Face G M z ∧ Frame a z ∧ b 17≠z 17 := by
      by_cases hd : b 17=d 4
      · exact ⟨rev e,ge.rev S.inv,re,show b 17≠e 4 by rwa [hd]⟩
      · exact ⟨rev d,gd.rev S.inv,rd,hd⟩
    obtain ⟨z,oz,fz,q⟩ := one
    by_cases bz : b 4=z 4
    · exact ⟨c,z,k,oz,v,fz,by rw [← bz];exact n.symm,by rwa [← eq]⟩
    · exact ⟨b,z,h,oz,u,fz,bz,q⟩
  · exact ⟨b,c,h,k,u,v,n,eq⟩

lemma twin_pair (nr : Extend G M) (f : Face G M a) (i : Slot) :
    ∃ b c, Petal G M a i b ∧ Petal G M a i c ∧ Bond b c sibling := by
  obtain ⟨d,gd⟩ := exterior S nr f i
  obtain ⟨b,c,h,k,u,v,n,e⟩ := fork S nr gd.toFace
  have w := u.sym.trans v
  have ext := w.more S h k
  refine ⟨b,c,u.transfer gd h f S.hg,v.transfer gd k f S.hg,strict h.good k.good S.hg ?_ e n⟩
  intro j hj
  change j.val < 6 at hj
  rcases (by decide : ∀ j : Pos, j.val < 6 →
    j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) j hj with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ext.2
  · exact w.left
  · exact w.zero
  · exact w.one
  · exact w.right
  · exact ext.1

lemma chooseTwins (nr : Extend G M) (f : Face G M a) : ∃ D, Twins G M a D := by
  choose b c B C t using twin_pair S nr f
  let D (i : Pos) := if twinOf i then b (slotOf i) else c (slotOf i)
  refine ⟨D,fun i => ?_,?_⟩
  · unfold D
    split
    · exact B _
    · exact C _
  · intro i j h k
    have e := (by decide : ∀ i j : Pos, i≠j → slotOf i=slotOf j → twinOf i≠twinOf j) i j h k
    unfold D
    rw [k]
    cases v : twinOf i <;> cases w : twinOf j
    · exact (e (v.trans w.symm)).elim
    · exact (t _).sym (C _).good.inj
    · exact t _
    · exact (e (v.trans w.symm)).elim

theorem multiple (nr : Extend G M) (f : Face G M a) : cycleGraph 128 ⊑ G := by
  obtain ⟨D,T⟩ := chooseTwins S nr f
  obtain ⟨u,_,sep⟩ := six (fun i j => Meets (D i) (D j)) (fun _ _ h => h.symm) (T.free S f)
  exact sixLeaves f (slotOf ∘ u) (D ∘ u) (fun _ => T.leaves _) sep

end Twenty.Twin
end

open SimpleGraph
namespace Twenty.Twin
theorem local_dyadic {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {M : V → V} (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (ma : ∀ x, G.Adj x (M x)) (inv : ∀ x, M (M x)=x)
    (alt : Alternates G M) (F : Extend G M)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    {a : Ring V} (g : Good G a) : cycleGraph 32 ⊑ G ∨ cycleGraph 128 ⊑ G := by
  by_cases h : cycleGraph 32 ⊑ G
  · exact Or.inl h
  have S : Rules G M := ⟨hd,hg,ma,inv,alt,odd,h⟩
  by_cases e : a 1=M (a 0)
  · exact Or.inr (multiple S F ⟨g,e⟩)
  have y : a 2=M (a 1) := Classical.byContradiction (fun u => e ((alt _ g 0).mpr u))
  exact Or.inr (multiple S F ⟨g.atIndex 1,y⟩)
end Twenty.Twin
#print axioms Twenty.Twin.local_dyadic
