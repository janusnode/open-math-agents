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
# Cubic girth twenty with an independent matching action and two omitted lengths

Suppose every 20-cycle uses at least one matching edge. An independent
action on the ends of the matching forces a cycle of length 32, 64 or
128 provided cycles of lengths 23 and 27 are absent. No bipartiteness
assumption is used. All bounded arithmetic is checked in the kernel.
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
open SimpleGraph Function
open Fin.NatCast
/- Adapted from the matching-action lemmas for girth fourteen. -/
namespace Twenty.Ports
variable {V : Type} {G : SimpleGraph V} {M : V → V}
structure Action (G : SimpleGraph V) (M : V → V) [Fintype V] [DecidableRel G.Adj] : Prop where
  hd : ∀ x, G.degree x=3
  hg : Girth G
  ma : ∀ x, G.Adj x (M x)
  inv : ∀ x, M (M x) = x
  equiv : ∀ g : G ≃g G, ∀ x, M (g x)=g (M x)
  nt : ∀ x u y v, G.Adj x u → u ≠ M x → G.Adj y v → v ≠ M y →
    ∃ g : G ≃g G, g x = y ∧ g u = v

end Twenty.Ports
end

section
/- Adapted from the matching action lemmas in G18Close. -/


open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Ports
variable {V : Type} {G : SimpleGraph V} {M : V → V}
def Coupled (G : SimpleGraph V) (M : V → V) :=
  ∀ x u v, G.Adj x u → u ≠ M x → G.Adj (M x) v → v ≠ x →
    ∀ g : G ≃g G, g x=x → g u=u → g v=v

def Independent (G : SimpleGraph V) (M : V → V) :=
  ∀ x u v y z w, G.Adj x u → u ≠ M x → G.Adj (M x) v → v ≠ x →
    G.Adj y z → z ≠ M y → G.Adj (M y) w → w ≠ y →
      ∃ g : G ≃g G, g x=y ∧ g u=z ∧ g v=w

variable [Fintype V] [DecidableRel G.Adj] {a b : Ring V} {x y z : V}

lemma Action.independent (S : Action G M) (hn : ¬ Coupled G M) : Independent G M := by
  unfold Coupled at hn
  push Not at hn
  obtain ⟨x,u,v,hx,hu,hv,hne,g,gx,gu,gv⟩ := hn
  have reach (y z w) (hy : G.Adj y z) (hz : z ≠ M y)
      (hw : G.Adj (M y) w) (hne' : w ≠ y) :
      ∃ f : G ≃g G, f x=y ∧ f u=z ∧ f v=w := by
    obtain ⟨f,rfl,rfl⟩ := S.nt x u y z hx hu hy hz
    have fg : G.Adj (M (f x)) (f (g v)) := by
      rw [S.equiv,f.map_rel_iff,← gx, S.equiv,g.map_rel_iff]
      exact hv
    have fv : G.Adj (M (f x)) (f v) := by rw [S.equiv,f.map_rel_iff]; exact hv
    rcases three S.hd (S.ma _).symm fv fg hw (f.injective.ne hne.symm)
        (f.injective.ne (show x ≠ g v by exact fun he => hne (g.injective (he.symm.trans gx.symm))))
        (f.injective.ne gv.symm) with e|e|e
    · exact (hne' e).elim
    · exact ⟨f,rfl,rfl,e.symm⟩
    · exact ⟨g.trans f,congrArg f gx,congrArg f gu,e.symm⟩
  intro a b c d e k ab bn ac cn de en dk kn
  obtain ⟨f,rfl,rfl,rfl⟩ := reach a b c ab bn ac cn
  obtain ⟨j,jx,ju,jv⟩ := reach d e k de en dk kn
  exact ⟨f.symm.trans j,by simp [jx],by simp [ju],by simp [jv]⟩

lemma Action.flip_non (S : Action G M) (h : y ≠ M x) : x ≠ M y := by
  intro e
  exact h (by rw [e,S.inv])

lemma Action.flip_match (S : Action G M) (h : y=M x) : x=M y := by rw [h,S.inv]

lemma Action.other (S : Action G M) (h : G.Adj x y) (hn : y ≠ M x)
    (k : G.Adj x z) (kn : z ≠ M x) {u : V} (f : G.Adj x u) (fn : u ≠ M x)
    (ne : y ≠ z) (un : y ≠ u) : u = z :=
  ((three S.hd (S.ma _) h k f hn.symm kn.symm ne).resolve_left fn).resolve_left un.symm

end Twenty.Ports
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
open Ports Any Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a b c : Ring V}

def Alternates (G : SimpleGraph V) (M : V → V) :=
  ∀ c, Good G c → ∀ i, c (i+1)=M (c i) ↔ c (i+2) ≠ M (c (i+1))

structure Rules (G : SimpleGraph V) (M : V → V) [Fintype V] [DecidableRel G.Adj]
    extends Action G M where
  act : Independent G M
  alt : Alternates G M
  odd : ¬cycleGraph 23 ⊑ G ∧ ¬cycleGraph 27 ⊑ G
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

lemma Face.map (h : Face G M a) (g : G ≃g G) : Face G M (g ∘ a) :=
  ⟨h.good.map g,by simp [h.entry,S.equiv]⟩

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
/-!
# Reverse contacts force a 23-cycle or a 27-cycle

Two neighbors of a central alternating cycle may initially meet in
either orientation. For an orientation-reversing contact, join one
arc from each of the three cycles in each of the eight possible ways.
One choice gives length less than 20, length 23 or length 27. These
closed walks are nonbacktracking, hence simple at those lengths.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c : Ring V} {p q : Pin} {i j : Slot}

def admissible (n : ℕ) := 20 ≤ n ∧ n ≠ 23 ∧ n ≠ 27
instance (n : ℕ) : Decidable (admissible n) := by unfold admissible;infer_instance

def triangle (j : Slot) (p : Pin) :=
  space (gate j).sym (gate 0) → space (gate 0) p → space p (gate j).sym →
    ∀ x y z : Bool, admissible (cost (gate j).sym (gate 0) x y +
      cost (gate 0) p y z + cost p (gate j).sym z (!x))
instance (j : Slot) (p : Pin) : Decidable (triangle j p) := by unfold triangle;infer_instance

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 8192 in
theorem obstruction : ∀ j : Slot, j ≠ 0 → ∀ r s : Slot, ∀ w : Fin 5,
    inner r w → inner s w → ¬ triangle j ⟨r,s,w⟩ := by
  decide +kernel

lemma twistedFits (f : Face G M a) (g : Face G M (rev c)) (C : Petal G M a j c)
    (l : space p (gate j).sym) (r : space (gate j).sym q) (x y z : Bool) :
    Stride.Fits (piece g l z (!x)) (piece f r x y) := by
  constructor
  · rw [back,front]
    change c (1-(start 0 (!x)+pos 0)) = a (start 0 x+pos j)
    rw [(by decide : ∀ t, 1-(start 0 (!t)+pos 0)=start 0 t) x]
    cases x
    · rw [show start 0 false=0 by decide,zero_add]
      exact C.zero
    · rw [show start 0 true=1 by decide,add_comm]
      exact C.one
  · intro e
    have u := C.edge.only (index 0 x 1+pos j) (1-(index p.w z
        ((piece g l z (!x)).n-1)+pos p.s)) e.symm
    change (index 0 x 1+pos j-pos j).val < 2 at u
    rw [add_sub_cancel_right] at u
    exact (by decide : ∀ t, ¬(index 0 t 1).val < 2) x u

lemma revRange (c : Ring V) : Set.range (rev c)=Set.range c := by
  ext x
  exact ⟨fun ⟨j,e⟩ => ⟨1-j,e⟩,fun ⟨j,e⟩ => ⟨1-j,by simpa [rev] using e⟩⟩

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma twisted (f : Face G M a) (B : Petal G M a 0 b) (C : Petal G M a j c)
    (h : Bond b (rev c) p) : triangle j p := by
  intro u v w x y z
  let g := C.toFace.rev S.inv
  let P := piece f u x y
  let Q := piece B.toFace v y z
  let R := piece g w z (!x)
  have pq : P.Fits Q := fits f B.toFace u v B.edge _ _ _
  have qr : Q.Fits R := fits B.toFace g v w h _ _ _
  have rp : R.Fits P := twistedFits f g C w u _ _ _
  obtain ⟨T,nT,fT,oT,pT,bT⟩ := P.join Q pq
  have tr : T.Fits R := ⟨by rw [bT,qr.meet],by rw [pT];exact qr.ne⟩
  obtain ⟨U,nU,fU,oU,pU,bU⟩ := T.join R tr
  have cl : U.Fits U := ⟨by rw [bU,fU,fT,rp.meet],by rw [pU,oU,oT];exact rp.ne⟩
  have low : 3 ≤ U.n := by have := P.big;have := Q.big;have := R.big;omega
  have cp (l : U.n < 40) : cycleGraph U.n ⊑ G := by
    let : NeZero U.n := ⟨by omega⟩
    obtain ⟨hi,hs⟩ := U.cycle rfl cl S.hg low l
    exact makeCycle _ hi hs
  change admissible (P.n+Q.n+R.n)
  rw [← nT,← nU]
  exact ⟨le_of_not_gt (fun h => S.hg _ low h (cp (by omega))),
    fun e => S.odd.1 (e ▸ cp (by omega)),fun e => S.odd.2 (e ▸ cp (by omega))⟩

lemma Petal.noTwist (f : Face G M a) (B : Petal G M a i b) (C : Petal G M a j c)
    (hn : i≠j) (h : Bond b (rev c) p) : False := by
  have l := h.bounded (by rw [B.zero,revRange];exact C.apart hn)
  have r := (h.sym C.good.rev.inj).bounded (by
    change c 1 ∉ Set.range b
    intro e
    obtain ⟨k,v⟩ := e
    rw [C.one] at v
    have low : (pos j+1-pos i).val < 2 := B.edge.only _ _ v.symm
    exact hn ((by decide : ∀ i j : Slot, (pos j+1-pos i).val < 2 → i=j) _ _ low))
  have u : Petal G M (atIndex a (pos i)) 0 b := by simpa using B.shift i
  exact obstruction _ (sub_ne_zero.mpr hn.symm) p.r p.s p.w l r
    (twisted S (f.shift S i) u (C.shift i) h)

lemma Petal.contact (f : Face G M a) (h : Petal G M a i b) (e : Petal G M a j c)
    (hn : i≠j) (m : Meets b c) : ∃ p ∈ casesFor (j-i), Bond b c p := by
  have out : ¬ Set.range b ⊆ Set.range c := by
    intro g
    exact e.apart hn (g ⟨0,h.zero⟩)
  obtain ⟨u,⟨v,z⟩,t⟩ := Any.first_entrance ⟨b,h.good⟩ ⟨c,e.good⟩ out m
  change c v=b u at z
  change b (u-1) ∉ Set.range c at t
  by_cases w : v.val%2=0
  · obtain ⟨p,hp⟩ := existsAt S h.toFace e.toFace z t w
    exact ⟨p,h.candidates S f e hn hp,hp⟩
  · have eq : rev c (1-v)=b u := by simpa [rev]
    obtain ⟨p,hp⟩ := existsAt S h.toFace (e.toFace.rev S.inv) eq (by rwa [revRange])
      ((by decide : ∀ k : Pos, k.val%2≠0 → (1-k).val%2=0) v w)
    exact (h.noTwist S f e hn hp).elim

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

Independence lets us place any oriented alternating face on any such
frame. If all completions agree at the first free exit then advancing
one matching slot at a time proves that completions are unique.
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

def Rigid (G : SimpleGraph V) (M : V → V) :=
  ∀ a b, Face G M a → Face G M b → Frame a b → a=b

lemma Frame.sym (h : Frame a b) : Frame b a :=
  ⟨h.zero.symm,h.one.symm,h.left.symm,h.right.symm⟩

lemma Frame.trans (h : Frame a b) (k : Frame b c) : Frame a c :=
  ⟨h.zero.trans k.zero,h.one.trans k.one,h.left.trans k.left,h.right.trans k.right⟩

lemma Frame.map (h : Frame a b) (g : G ≃g G) : Frame (g ∘ a) (g ∘ b) :=
  ⟨congrArg g h.zero,congrArg g h.one,congrArg g h.left,congrArg g h.right⟩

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

lemma Face.place (f : Face G M a) (x u v : V) (hu : G.Adj x u)
    (nu : u≠M x) (hv : G.Adj (M x) v) (nv : v≠x) :
    ∃ g : G ≃g G, g (a 0)=x ∧ g (a 1)=M x ∧ g (a 19)=u ∧ g (a 2)=v := by
  obtain ⟨g,h0,h9,h2⟩ := S.act (a 0) (a 19) (a 2) x u v (f.good.step 19).symm f.before
    (by rw [← f.entry];exact f.good.step 1) f.after hu nu hv nv
  exact ⟨g,h0,by rw [f.entry,← S.equiv,h0],h9,h2⟩

lemma Face.align (f : Face G M a) (g : Face G M b) :
    ∃ u : G ≃g G, Frame (u ∘ a) b := by
  obtain ⟨u,h0,h1,h9,h2⟩ := f.place S (b 0) (b 19) (b 2) (g.good.step 19).symm g.before
    (by rw [← g.entry];exact g.good.step 1) g.after
  exact ⟨u,h0,h1.trans g.entry.symm,h9,h2⟩

lemma Rigid.moves (h : Rigid G M) (f : Face G M a) (g : Face G M b) :
    ∃ u : G ≃g G, u ∘ a=b := by
  obtain ⟨u,e⟩ := f.align S g
  exact ⟨u,h _ _ (f.map S u) g e⟩

lemma exterior (f : Face G M a) (i : Slot) : ∃ b, Petal G M a i b := by
  let c := atIndex a (pos i)
  have g : Face G M c := f.shift S i
  obtain ⟨u,hu,h1,h9⟩ := fourth S.hd (g.good.step 0) (g.good.step 19).symm
    (g.good.inj.ne (by decide))
  obtain ⟨v,hv,h0,h2⟩ := fourth S.hd (g.good.step 0).symm (g.good.step 1)
    (g.good.inj.ne (by decide))
  obtain ⟨t,e0,e1,e9,e2⟩ := f.place S (c 0) u v hu (by rw [← g.entry];exact h1.symm)
    (by rw [← g.entry];exact hv) h0.symm
  refine ⟨t ∘ a,f.map S t,strict f.good (f.map S t).good S.hg ?_ ?_ ?_⟩
  · intro z hz
    change z.val<2 at hz
    rcases (by decide : ∀ z : Pos, z.val<2 → z=0 ∨ z=1) z hz with rfl|rfl
    · exact e0.symm
    · exact g.entry.trans e1.symm
  · exact fun e => h9 (e.trans e9)
  · exact fun e => h2 (e.trans e2)

lemma Frame.more (f : Face G M a) (g : Face G M b) (h : Frame a b) :
    a 3=b 3 ∧ a 18=b 18 := by
  have p : a 3=M (a 2) := f.slot S 1
  have q : b 3=M (b 2) := g.slot S 1
  have u : a 18=M (a 19) := S.flip_match (f.slot S 9)
  have v : b 18=M (b 19) := S.flip_match (g.slot S 9)
  exact ⟨by rw [p,q,h.right],by rw [u,v,h.left]⟩

lemma rigid_of_step (step : ∀ a b, Face G M a → Face G M b → Frame a b → a 4=b 4) :
    Rigid G M := by
  intro a b f g h
  have all (n : ℕ) : Frame (atIndex a (pos ↑n)) (atIndex b (pos ↑n)) := by
    induction n with
    | zero =>
      have t (z : Ring V) : atIndex z 0=z := by funext w;simp [atIndex]
      simpa [t,show pos 0=0 from rfl] using h
    | succ n ih =>
      have ff := f.shift S ↑n
      have gg := g.shift S ↑n
      have x := (ih.more S ff gg).1
      have y := step _ _ ff gg ih
      have inc (z : Pos) : z+pos ↑(n+1:ℕ)=z+2+pos ↑n := by
        rw [Nat.cast_succ,pos_add,show pos 1=2 by decide]
        abel
      constructor
      all_goals
        rw [atIndex,atIndex,inc]
        first | exact ih.right | exact ih.one | exact x | exact y
  funext z
  obtain ⟨i,e|e⟩ := (by decide : ∀ j : Pos, ∃ i : Slot, j=0+pos i ∨ j=1+pos i) z
  · rw [e]
    have H := all i.val
    simp only [Fin.cast_val_eq_self] at H
    exact H.zero
  · rw [e]
    have H := all i.val
    simp only [Fin.cast_val_eq_self] at H
    exact H.one

end Twenty.Twin
end

section
/-!
# Reflection and the unique-frame case

A reflection reverses the order of a common interval of matching slots.
If an N–M–N frame has only one completion then every two faces can be
identified by an automorphism, and an exterior neighbor is determined
by its attachment slot.
-/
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

lemma Bond.map (e : Bond a b p) (g : G ≃g G) : Bond (g ∘ a) (g ∘ b) p :=
  ⟨fun i h => congrArg g (e.eq i h),fun _ _ h => e.only _ _ (g.injective h)⟩

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma Petal.map (B : Petal G M a i b) (g : G ≃g G) :
    Petal G M (g ∘ a) i (g ∘ b) := ⟨B.toFace.map S g,B.edge.map g⟩

lemma Rigid.only (L : Rigid G M) (f : Face G M a)
    (B : Petal G M a i b) (C : Petal G M a i c) : b=c := by
  have v : b 0=c 0 := B.zero.trans C.zero.symm
  have u : b 1=c 1 := B.one.trans C.one.symm
  have h1 : b 19 ≠ a (pos i-1) := (B.edge.sym B.good.inj).privateLeft _
  have h2 : c 19 ≠ a (pos i-1) := (C.edge.sym C.good.inj).privateLeft _
  have k1 : b 2 ≠ a (pos i+1+1) := (B.edge.sym B.good.inj).privateRight _
  have k2 : c 2 ≠ a (pos i+1+1) := (C.edge.sym C.good.inj).privateRight _
  refine L _ _ B.toFace C.toFace ⟨v,u,?_,?_⟩
  · have q : G.Adj (a (pos i)) (b 19) := by rw [← B.zero];exact (B.good.step 19).symm
    have r : G.Adj (a (pos i)) (c 19) := by rw [← C.zero];exact (C.good.step 19).symm
    apply third S.hd (f.good.step (pos i)) (stepPrev f.good _) q r
      (f.good.inj.ne ((by decide : ∀ k : Pos, k+1≠k-1) _)) _ h1.symm _ h2.symm
    · rw [← B.one];exact B.good.inj.ne (by decide)
    · rw [← C.one];exact C.good.inj.ne (by decide)
  · have q : G.Adj (a (pos i+1)) (b 2) := by rw [← B.one];exact B.good.step 1
    have r : G.Adj (a (pos i+1)) (c 2) := by rw [← C.one];exact C.good.step 1
    apply third S.hd (f.good.step (pos i)).symm (f.good.step _) q r
      (f.good.inj.ne ((by decide : ∀ k : Pos, k≠k+1+1) _)) _ k1.symm _ k2.symm
    · rw [← B.zero];exact B.good.inj.ne (by decide)
    · rw [← C.zero];exact C.good.inj.ne (by decide)

lemma Rigid.transport (L : Rigid G M)
    (f : Face G M a) (B : Petal G M a i b) (C : Petal G M a j c)
    {x y z : Ring V} {u v : Slot}
    (g : Face G M x) (Y : Petal G M x u y) (Z : Petal G M x v z)
    (e : j-i=v-u) (h : Bond b c p) : Bond y z p := by
  let k := i-u
  obtain ⟨t,et⟩ := L.moves S (f.shift S k) g
  have byT := (B.shift k).map S t
  have czT := (C.shift k).map S t
  rw [et,show i-k=u by unfold k;abel] at byT
  rw [et,show j-k=v by unfold k; rw [show j-(i-u)=j-i+u by abel,e,sub_add_cancel]] at czT
  have bh := h.map t
  rwa [L.only S g byT Y,L.only S g czT Z] at bh

lemma Rigid.reflect (L : Rigid G M)
    (f : Face G M a) (B : Petal G M a i b) (C : Petal G M a j c)
    (h : Bond b c p) : p=p.mirror.sym := by
  have u := h.mirror.sym (C.toFace.rev S.inv).good.inj
  have m := L.transport S (f.rev S.inv) (C.mirror S.inv) (B.mirror S.inv)
    f B C (by abel) u
  exact h.unique m C.good.inj

lemma Rigid.short (L : Rigid G M) (f : Face G M a) (g : Face G M b)
    (e : Bond a b p) : p.w.val ≤ 1 := by
  by_contra! h
  have lo : 6 ≤ p.size := by unfold Pin.size Pin.width; omega
  have pt (i : Pos) (lt : (i+2).val < 6) :
      atIndex a (pos (p.r+1)) i=atIndex b (pos (p.s+1)) i := by
    simpa only [atIndex,pos_add,show pos 1=2 from rfl,add_assoc,add_comm (2:Pos)]
      using e.eq (i+2) (lt.trans_le lo)
  have eq := L _ _ (f.shift S (p.r+1)) (g.shift S (p.s+1))
    ⟨pt 0 (by decide),pt 1 (by decide),pt 19 (by decide),pt 2 (by decide)⟩
  have hh := congrArg Set.range eq
  rw [Any.rot_range,Any.rot_range] at hh
  obtain ⟨i,u⟩ := (show a (19+pos p.r) ∈ Set.range b by rw [← hh];exact ⟨_,rfl⟩)
  exact e.privateLeft i u.symm

end Twenty.Twin
end

section
/-!
# The last possible contact in the unique-frame case

A common interval and its reflection must have the same slot data.
An opposite pair is also invariant under swapping. Non-opposite
pairs generate a translated contact whose interval at the intervening
face is disjoint from the first one. A contact of just one slot
can also be re-centered on a neighboring face.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin

set_option synthInstance.maxSize 4096 in
theorem remaining : ∀ i : Slot, ∀ p ∈ casesFor i, p.w.val ≤ 1 →
    p=p.mirror.sym →
    (i+i=0 → p=p.sym) →
    (i+i≠0 → space p p) →
    (p.w=0 → i=p.s) →
    Quad (gate 0) p p (gate (i+i)).sym →
    i=5 ∧ p=⟨5,5,0⟩ := by
  decide +kernel

end Twenty.Twin
end

section
/-!
# Classification of contacts when a frame has a unique completion

Reflect a pair of neighboring faces, translate it by the difference
between its two slots, and re-center whenever their bond has one slot.
The sole surviving contact joins diametrically opposite neighbors,
meeting at the diametrically opposite matching slots of both.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {p q : Pin} {i j : Slot}

lemma clearance (h : Bond b c p) (t : Bond c d p) (n : ¬ Meets b d) : space p p := by
  have l : p.width ≤ (p.r-p.s).val := by
    by_contra! l
    have e := h.eq (pos (p.r-p.s)) (by rw [pos_val];unfold Pin.size;omega)
    rw [← pos_add (p.r-p.s) p.s,sub_add_cancel,t.zero] at e
    exact n ⟨_,⟨_,e⟩,⟨_,rfl⟩⟩
  have r : p.width ≤ (p.s-p.r).val := by
    by_contra! r
    have e := t.eq (pos (p.s-p.r)) (by rw [pos_val];unfold Pin.size;omega)
    rw [← pos_add (p.s-p.r) p.r,sub_add_cancel,← h.zero] at e
    exact n ⟨_,⟨_,e⟩,⟨_,rfl⟩⟩
  exact ⟨l,(by decide : ∀ u v : Slot, ∀ w : Fin 5, w.val+1 ≤ (v-u).val →
    (u-v).val+(w.val+1) ≤ 10) _ _ _ r⟩

variable [Fintype V] [DecidableRel G.Adj] (S : Rules G M)
include S

lemma Rigid.recenter (L : Rigid G M) (f : Face G M a)
    (B : Petal G M a i b) (C : Petal G M a j c)
    (h : Bond b c p) (w : p.w=0) : j-i=p.s := by
  have X : Petal G M (atIndex a (pos i)) 0 b := by simpa using B.shift i
  have A : Petal G M b 0 (atIndex a (pos i)) :=
    ⟨f.shift S i,X.edge.sym B.good.inj⟩
  have U : Petal G M b p.r (atIndex c (pos p.s)) := by
    refine ⟨C.toFace.shift S p.s,?_⟩
    have u := h.shift 0 p.s
    have e : atIndex b (pos 0)=b := by funext k;simp [atIndex,show pos 0=0 from rfl]
    simpa [e,gate,w] using u
  have z := L.reflect S B.toFace A U (C.edge.shift i p.s)
  exact (by decide : ∀ u v : Slot,
    (⟨u,0-v,0⟩:Pin)=(⟨u,0-v,0⟩:Pin).mirror.sym → u=v) (j-i) p.s z

lemma Rigid.opposite (L : Rigid G M) (f : Face G M a)
    (B : Petal G M a i b) (C : Petal G M a j c) (ne : i≠j) (h : Bond b c p) :
    j-i=5 ∧ p=⟨5,5,0⟩ := by
  obtain ⟨d,D⟩ := exterior S f ((j-i)+j)
  have t := L.transport S f B C f C D (by abel) h
  refine remaining _ p (B.candidates S f C ne h)
    (L.short S B.toFace C.toFace h) (L.reflect S f B C h) ?_ ?_ (L.recenter S f B C h) ?_
  · intro e
    have eq := (by decide : ∀ i j : Slot, j-i+(j-i)=0 → j-i=i-j) i j e
    exact (L.transport S f B C f C B eq h).unique (h.sym C.good.inj) B.good.inj
  · intro e
    have ik := (by decide : ∀ i j : Slot, j-i+(j-i)≠0 → i≠j-i+j) i j e
    have jk := (by decide : ∀ i j : Slot, i≠j → j≠j-i+j) i j ne
    exact clearance h t (fun v => excludeTriple S f B C D ne ik jk h.hit v t.hit)
  · have X : Petal G M (atIndex a (pos i)) 0 b := by simpa using B.shift i
    have Y := D.shift i
    rw [show j-i+j-i=j-i+(j-i) by abel] at Y
    exact quad S (f.shift S i) B.toFace C.toFace D.toFace X.edge h t (Y.edge.sym D.good.inj)

lemma Rigid.apart (L : Rigid G M) (f : Face G M a)
    (B : Petal G M a i b) (C : Petal G M a j c) (ne : i≠j) (n : j-i≠5) :
    ¬ Meets b c := by
  intro m
  obtain ⟨_,_,h⟩ := B.contact S f C ne m
  exact n (L.opposite S f B C ne h).1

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

lemma fork_right (nr : ¬ Rigid G M) (f : Face G M a) :
    ∃ b c, Face G M b ∧ Face G M c ∧ Frame a b ∧ Frame a c ∧ b 4≠c 4 := by
  have v : ¬ ∀ b c, Face G M b → Face G M c → Frame b c → b 4=c 4 :=
    fun h => nr (rigid_of_step S h)
  push Not at v
  obtain ⟨b,c,h,k,e,u⟩ := v
  obtain ⟨g,z⟩ := h.align S f
  exact ⟨_,_,h.map S g,k.map S g,z.sym,z.sym.trans (e.map g),g.injective.ne u⟩

lemma fork (nr : ¬ Rigid G M) (f : Face G M a) :
    ∃ b c, Face G M b ∧ Face G M c ∧ Frame a b ∧ Frame a c ∧ b 4≠c 4 ∧ b 17≠c 17 := by
  obtain ⟨b,c,h,k,u,v,n⟩ := fork_right S nr f
  by_cases eq : b 17=c 17
  · obtain ⟨d,e,gd,ge,fd,fe,ne⟩ := fork_right S nr (f.rev S.inv)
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

lemma twin_pair (nr : ¬ Rigid G M) (f : Face G M a) (i : Slot) :
    ∃ b c, Petal G M a i b ∧ Petal G M a i c ∧ Bond b c sibling := by
  obtain ⟨d,gd⟩ := exterior S f i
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

lemma chooseTwins (nr : ¬ Rigid G M) (f : Face G M a) : ∃ D, Twins G M a D := by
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

theorem multiple (nr : ¬ Rigid G M) (f : Face G M a) : cycleGraph 128 ⊑ G := by
  obtain ⟨D,T⟩ := chooseTwins S nr f
  obtain ⟨u,_,sep⟩ := six (fun i j => Meets (D i) (D j)) (fun _ _ h => h.symm) (T.free S f)
  exact sixLeaves f (slotOf ∘ u) (D ∘ u) (fun _ => T.leaves _) sep

end Twenty.Twin
end

section
/-!
# Opposite single contacts

Use the central arc from 1 to 10, go backwards from 0 to 11 on the
opposite face and return from 11 to 1 on the first one. The resulting
28-cycle still exposes the two interior matching edges at slots 1
and 2, to which we can add 18 edges apiece.
-/
open SimpleGraph
open Fin.NatCast
namespace Twenty.Twin
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a b c d e : Ring V}

private def arc (a b c : Ring V) (i : ℕ) :=
  if i < 9 then a (i+1) else if i < 18 then c (9-i) else b (29-i)

private theorem petals (f : Face G M a) (B : Petal G M a 0 b) (C : Petal G M a 5 c)
    (h : Bond b c ⟨5,5,0⟩) :
    ∃ P : Any.Route G, P.n = 28 ∧ P.last = P.v 0 ∧
      P.edge (a 2) (a 3) ∧ P.edge (a 4) (a 5) ∧
      ∀ x, P.sees x → x ∈ Set.range a ∨ x ∈ Set.range b ∨ x ∈ Set.range c := by
  have end1 : b 1=a 1 := B.one
  have end2 : c 0=a 10 := C.zero
  have end3 : b 11=c 11 := h.eq 1 (by decide)
  have steps (i : ℕ) (hi : i < 28) : G.Adj (arc a b c i) (arc a b c (i+1)) := by
    unfold arc
    by_cases t : i < 8
    · rw [if_pos (by omega),if_pos (by omega),Nat.cast_succ]
      exact f.good.step _
    by_cases t' : i=8
    · subst i
      change G.Adj (a 9) (c 0)
      rw [end2]
      exact f.good.step 9
    by_cases u : i < 17
    · rw [if_neg (by omega),if_pos (by omega),if_neg (by omega),if_pos (by omega),
        Nat.cast_succ,show (9:Pos)-i=9-(i+1)+1 by abel]
      exact (C.good.step _).symm
    by_cases u' : i=17
    · subst i
      change G.Adj (c 12) (b 11)
      rw [end3]
      exact (C.good.step 11).symm
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      Nat.cast_succ,show (29:Pos)-i=29-(i+1)+1 by abel]
    exact (B.good.step _).symm
  have unique (i j : ℕ) (hi : i < 28) (hj : j < 28) (e : arc a b c i = arc a b c j) :
      i=j := by
    let I : Fin 28 := ⟨i,hi⟩
    let J : Fin 28 := ⟨j,hj⟩
    have cross1 (m : ℕ) (hm : m<9) (l : Pos) (e : a (m+1)=c l) : False :=
      (by decide : ∀ u : Fin 28, u.val<9 → ¬(↑u.val+1-pos (gate 5).r).val < (gate 5).size)
        ⟨m,by omega⟩ hm (C.edge.only _ _ e)
    have cross2 (m : ℕ) (hm : 18 ≤ m) (hm' : m<28) (l : Pos) (e : b (29-m)=a l) : False :=
      (by decide : ∀ u : Fin 28, 18≤u.val → ¬((29:Pos)-u.val-pos (gate 0).sym.r).val < (gate 0).sym.size)
        ⟨m,hm'⟩ hm ((B.edge.sym B.good.inj).only _ _ e)
    have cross3 (m : ℕ) (hm : ¬m<9) (hm' : m<18) (l : Pos) (e : c (9-m)=b l) : False :=
      (by decide : ∀ u : Fin 28, ¬u.val<9 → u.val<18 →
        ¬((9:Pos)-u.val-pos (Pin.mk 5 5 0).sym.r).val < (Pin.mk 5 5 0).sym.size)
        ⟨m,by omega⟩ hm hm' ((h.sym C.good.inj).only _ _ e)
    unfold arc at e
    split at e <;> split at e
    · exact (by decide : ∀ u v : Fin 28, u.val<9 → v.val<9 →
        (↑u.val+1:Pos)=↑v.val+1 → u.val=v.val) I J (by assumption) (by assumption) (f.good.inj e)
    · split at e
      · exact (cross1 i (by assumption) _ e).elim
      · exact (cross2 j (by omega) hj _ e.symm).elim
    · split at e
      · exact (cross1 j (by assumption) _ e.symm).elim
      · split at e
        · exact (by decide : ∀ u v : Fin 28, u.val<18 → v.val<18 →
            (9:Pos)-u.val=9-v.val → u.val=v.val) I J (by assumption) (by assumption) (C.good.inj e)
        · exact (cross3 i (by assumption) (by assumption) _ e).elim
    · split at e
      · exact (cross2 i (by omega) hi _ e).elim
      · split at e
        · exact (cross3 j (by assumption) (by assumption) _ e.symm).elim
        · exact (by decide : ∀ u v : Fin 28, 18≤u.val → 18≤v.val →
            (29:Pos)-u.val=29-v.val → u.val=v.val) I J (by dsimp [I];omega)
              (by dsimp [J];omega) (B.good.inj e)
  refine ⟨⟨28,arc a b c,by decide,steps,unique⟩,rfl,?_,
    ⟨1,by exact (by decide : 1<28),.inl ⟨rfl,rfl⟩⟩,⟨3,by exact (by decide : 3<28),.inl ⟨rfl,rfl⟩⟩,?_⟩
  · change arc a b c 28 = arc a b c 0
    simpa [arc,show (29:Pos)-↑(28:ℕ) = 1 by decide] using end1
  rintro x ⟨i,_,rfl⟩
  change arc a b c i ∈ _ ∨ _ ∨ _
  simp only [arc]
  split
  · exact .inl ⟨_,rfl⟩
  · split
    · exact .inr (.inr ⟨_,rfl⟩)
    · exact .inr (.inl ⟨_,rfl⟩)

theorem close64 [Fintype V] [DecidableRel G.Adj] (_S : Rules G M)
    (f : Face G M a) (B : Petal G M a 0 b) (C : Petal G M a 5 c)
    (D : Petal G M a 1 d) (E : Petal G M a 2 e) (h : Bond b c ⟨5,5,0⟩)
    (bd : ¬Halo.Meets b d) (be : ¬Halo.Meets b e)
    (cd : ¬Halo.Meets c d) (ce : ¬Halo.Meets c e) (de : ¬Halo.Meets d e) :
    cycleGraph 64 ⊑ G := by
  obtain ⟨P,n,p,h1,h2,seen⟩ := petals f B C h
  have q : P.edge (d 0) (d 1) := by rw [D.zero,D.one];exact h1
  have r : P.edge (e 0) (e 1) := by rw [E.zero,E.one];exact h2
  obtain ⟨Q,m,u,s,t,-⟩ := P.attach p ⟨d,D.good⟩ q (by
    intro x hx xd
    rcases seen x hx with x0|x1|x2
    · exact D.only x x0 xd
    · exact (bd ⟨x,x1,xd⟩).elim
    · exact (cd ⟨x,x2,xd⟩).elim)
  have keep : ¬Any.Same (e 0) (e 1) (d 0) (d 1) := by
    rintro (⟨eq,-⟩|⟨eq,-⟩)
    · exact de ⟨e 0,⟨0,eq.symm⟩,⟨0,rfl⟩⟩
    · exact de ⟨e 0,⟨1,eq.symm⟩,⟨0,rfl⟩⟩
  obtain ⟨R,l,w,-⟩ := Q.attach u ⟨e,E.good⟩ (t _ _ r keep) (by
    intro x hx xe
    rcases s x hx with xP|xd
    · rcases seen x xP with x0|x1|x2
      · exact E.only x x0 xe
      · exact (be ⟨x,x1,xe⟩).elim
      · exact (ce ⟨x,x2,xe⟩).elim
    · exact (de ⟨x,xd,xe⟩).elim)
  have cyc := R.cycle w (by omega)
  rwa [show R.n=64 by omega] at cyc

end Twenty.Twin
end

section
/-!
# Independent matching stabilizers with alternating shortest cycles

When every frame determines a face, six consecutive exterior neighbors
are disjoint unless the first and sixth meet exactly opposite the
central face. The two configurations give cycles of length 128 and 64.
When some frame has more than one completion, the triangle-free
intersection graph argument gives a cycle of length 128.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Twin
open Halo
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a : Ring V}
variable [Fintype V] [DecidableRel G.Adj]

def firstSix (u : Fin 6) : Slot := ⟨u.val,by omega⟩

theorem rigid_case (S : Rules G M) (L : Rigid G M) (f : Face G M a) :
    cycleGraph 64 ⊑ G ∨ cycleGraph 128 ⊑ G := by
  choose D h using exterior S f
  by_cases e : Meets (D 0) (D 5)
  · obtain ⟨p,-,b⟩ := (h 0).contact S f (h 5) (by decide) e
    rw [(L.opposite S f (h 0) (h 5) (by decide) b).2] at b
    exact .inl (close64 S f (h 0) (h 5) (h 1) (h 2) b
      (L.apart S f (h 0) (h 1) (by decide) (by decide))
      (L.apart S f (h 0) (h 2) (by decide) (by decide))
      (L.apart S f (h 5) (h 1) (by decide) (by decide))
      (L.apart S f (h 5) (h 2) (by decide) (by decide))
      (L.apart S f (h 1) (h 2) (by decide) (by decide)))
  · right
    apply sixLeaves f firstSix (D ∘ firstSix) (fun _ => h _)
    intro u v ne m
    have n := (by decide : ∀ u v, u≠v → firstSix u ≠ firstSix v) u v ne
    obtain ⟨_,_,b⟩ := (h _).contact S f (h _) n m
    have z := (L.opposite S f (h _) (h _) n b).1
    rcases (by decide : ∀ u v, firstSix v-firstSix u=5 →
        u=0 ∧ v=5 ∨ u=5 ∧ v=0) u v z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e m
    · exact e m.symm

theorem independent_alternating (S : Ports.Action G M) (I : Ports.Independent G M)
    (alt : Alternates G M) (odd : ¬cycleGraph 23 ⊑ G ∧ ¬cycleGraph 27 ⊑ G)
    {a : Ring V} (g : Good G a) :
    cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G ∨ cycleGraph 128 ⊑ G := by
  by_cases h : cycleGraph 32 ⊑ G
  · exact .inl h
  have R : Rules G M := ⟨S,I,alt,odd,h⟩
  have ex : ∃ b, Face G M b := by
    by_cases e : a 1=M (a 0)
    · exact ⟨_,g,e⟩
    · exact ⟨_,g.atIndex 1,show a 2=M (a 1) from
        Classical.byContradiction (fun u => e ((alt _ g 0).mpr u))⟩
  obtain ⟨b,f⟩ := ex
  by_cases k : Rigid G M
  · exact .inr (rigid_case R k f)
  · exact .inr (.inr (multiple R k f))

end Twenty.Twin
end

section
open SimpleGraph
open Fin.NatCast
namespace Twenty

variable {V : Type} {G : SimpleGraph V}

/-- If two 20-cycles share a four-edge path and diverge at both ends, their
remaining arcs form a nonbacktracking closed 32-step walk. It is simple by
girth, since the shorter of the arcs between any two positions has at most
16 edges. -/
theorem Good.hover {c d : Ring V} (gc : Good G c) (gd : Good G d)
    (hg : Girth G) (h32 : ¬ cycleGraph 32 ⊑ G)
    (h0 : c 0 = d 0) (_h1 : c 1 = d 1) (_h2 : c 2 = d 2)
    (_h3 : c 3 = d 3) (h4 : c 4 = d 4) :
    c 5 = d 5 ∨ c 19 = d 19 := by
  by_contra! h
  apply h32
  let f : Fin 32 → V := ![c 4, c 5, c 6, c 7, c 8, c 9, c 10, c 11, c 12, c 13, c 14, c 15, c 16, c 17, c 18, c 19,
    d 0, d 19, d 18, d 17, d 16, d 15, d 14, d 13, d 12, d 11, d 10, d 9, d 8, d 7, d 6, d 5]
  have hs (i : Fin 32) : G.Adj (f i) (f (i+1)) := by
    fin_cases i
    · exact gc.step 4
    · exact gc.step 5
    · exact gc.step 6
    · exact gc.step 7
    · exact gc.step 8
    · exact gc.step 9
    · exact gc.step 10
    · exact gc.step 11
    · exact gc.step 12
    · exact gc.step 13
    · exact gc.step 14
    · exact gc.step 15
    · exact gc.step 16
    · exact gc.step 17
    · exact gc.step 18
    · change G.Adj (c 19) (d 0)
      rw [← h0]
      exact gc.step 19
    · exact (gd.step 19).symm
    · exact (gd.step 18).symm
    · exact (gd.step 17).symm
    · exact (gd.step 16).symm
    · exact (gd.step 15).symm
    · exact (gd.step 14).symm
    · exact (gd.step 13).symm
    · exact (gd.step 12).symm
    · exact (gd.step 11).symm
    · exact (gd.step 10).symm
    · exact (gd.step 9).symm
    · exact (gd.step 8).symm
    · exact (gd.step 7).symm
    · exact (gd.step 6).symm
    · exact (gd.step 5).symm
    · change G.Adj (d 5) (c 4)
      rw [h4]
      exact (gd.step 4).symm
  have ht (i : Fin 32) : f i ≠ f (i+2) := by
    fin_cases i
    · exact gc.inj.ne (by decide : (4 : Fin 20) ≠ 6)
    · exact gc.inj.ne (by decide : (5 : Fin 20) ≠ 7)
    · exact gc.inj.ne (by decide : (6 : Fin 20) ≠ 8)
    · exact gc.inj.ne (by decide : (7 : Fin 20) ≠ 9)
    · exact gc.inj.ne (by decide : (8 : Fin 20) ≠ 10)
    · exact gc.inj.ne (by decide : (9 : Fin 20) ≠ 11)
    · exact gc.inj.ne (by decide : (10 : Fin 20) ≠ 12)
    · exact gc.inj.ne (by decide : (11 : Fin 20) ≠ 13)
    · exact gc.inj.ne (by decide : (12 : Fin 20) ≠ 14)
    · exact gc.inj.ne (by decide : (13 : Fin 20) ≠ 15)
    · exact gc.inj.ne (by decide : (14 : Fin 20) ≠ 16)
    · exact gc.inj.ne (by decide : (15 : Fin 20) ≠ 17)
    · exact gc.inj.ne (by decide : (16 : Fin 20) ≠ 18)
    · exact gc.inj.ne (by decide : (17 : Fin 20) ≠ 19)
    · change c 18 ≠ d 0
      rw [← h0]
      exact gc.inj.ne (by decide)
    · exact h.2
    · exact gd.inj.ne (by decide : (0 : Fin 20) ≠ 18)
    · exact gd.inj.ne (by decide : (19 : Fin 20) ≠ 17)
    · exact gd.inj.ne (by decide : (18 : Fin 20) ≠ 16)
    · exact gd.inj.ne (by decide : (17 : Fin 20) ≠ 15)
    · exact gd.inj.ne (by decide : (16 : Fin 20) ≠ 14)
    · exact gd.inj.ne (by decide : (15 : Fin 20) ≠ 13)
    · exact gd.inj.ne (by decide : (14 : Fin 20) ≠ 12)
    · exact gd.inj.ne (by decide : (13 : Fin 20) ≠ 11)
    · exact gd.inj.ne (by decide : (12 : Fin 20) ≠ 10)
    · exact gd.inj.ne (by decide : (11 : Fin 20) ≠ 9)
    · exact gd.inj.ne (by decide : (10 : Fin 20) ≠ 8)
    · exact gd.inj.ne (by decide : (9 : Fin 20) ≠ 7)
    · exact gd.inj.ne (by decide : (8 : Fin 20) ≠ 6)
    · exact gd.inj.ne (by decide : (7 : Fin 20) ≠ 5)
    · change d 6 ≠ c 4
      rw [h4]
      exact gd.inj.ne (by decide)
    · exact h.1.symm
  have hi := shortRing hg f hs ht (by decide)
  exact makeCycle f hi hs

lemma goodCopy (C : (cycleGraph 20).Copy G) : Good G C :=
  ⟨C.injective,fun i => C.toHom.map_rel'
    ((by decide : ∀ i : Fin 20, (cycleGraph 20).Adj i (i+1)) i)⟩

theorem hover_of_no32 (hg : Girth G) (h32 : ¬ cycleGraph 32 ⊑ G)
    (c d : (cycleGraph 20).Copy G) (h0 : c 0 = d 0) (h1 : c 1 = d 1) (h2 : c 2 = d 2)
    (h3 : c 3 = d 3) (h4 : c 4 = d 4) :
    c 5 = d 5 ∨ c 19 = d 19 :=
  (goodCopy c).hover (goodCopy d) hg h32 h0 h1 h2 h3 h4

end Twenty
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Twenty
variable {V : Type} {G : SimpleGraph V} {c : Ring V}

def Span (G : SimpleGraph V) (x u v y : V) (n : ℕ) :=
  0 < n ∧ ∃ p, Path G p n ∧ p 0=x ∧ p 1=u ∧ p (n-1)=v ∧ p n=y

variable {x u v y a b z : V} {n m : ℕ}

lemma Span.append (p : Span G x u v y n) (q : Span G y a b z m) (hn : v≠a) :
    Span G x u b z (n+m) := by
  obtain ⟨hl,p,hp,h0,h1,he,hy⟩ := p
  obtain ⟨hr,q,hq,g0,g1,ge,gz⟩ := q
  let f := fun i => if i<n then p i else q (i-n)
  have left (i) (hi : i ≤ n) : f i=p i := by
    rcases hi.eq_or_lt with rfl|h
    · simp [f,hy,g0]
    · exact if_pos h
  have right (i) (hi : n ≤ i) : f i=q (i-n) := if_neg (not_lt.mpr hi)
  refine ⟨by omega,f,⟨?_,?_⟩,(left _ (by omega)).trans h0,(left _ hl).trans h1,?_,?_⟩
  · intro i hi
    by_cases h : i<n
    · rw [left _ h.le,left _ h]
      exact hp.step _ h
    rw [right _ (by omega),right _ (by omega),show i+1-n=i-n+1 by omega]
    exact hq.step _ (by omega)
  · intro i hi
    by_cases h : i+2 ≤ n
    · rw [left _ (by omega),left _ h]
      exact hp.nb _ (by omega)
    by_cases h' : n ≤ i
    · rw [right _ h',right _ (by omega),show i+2-n=i-n+2 by omega]
      exact hq.nb _ (by omega)
    rw [left _ (by omega),right _ (by omega),show i+2-n=1 by omega,show i=n-1 by omega,he,g1]
    exact hn
  · rw [right _ (by omega),show n+m-1-n=m-1 by omega,ge]
  · rw [right _ (by omega),Nat.add_sub_cancel_left,gz]

private lemma cast_sub {s t : ℕ} (h : t ≤ s) :
    (↑(s-t : ℕ) : Fin 20) = ↑s-↑t := by
  apply eq_sub_iff_add_eq.mpr
  rw [← Nat.cast_add,Nat.sub_add_cancel h]

lemma Good.span (gc : Good G c) (i : Fin 20) {n : ℕ} (hn : 0<n) :
    Span G (c i) (c (i+1)) (c (i+↑n-1)) (c (i+↑n)) n := by
  refine ⟨hn,_,(gc.atIndex i).path n,?_,?_,?_,?_⟩
  · simp [Twenty.atIndex]
  · simp [Twenty.atIndex,add_comm]
  · simp only [Twenty.atIndex,cast_sub hn,Nat.cast_one]
    apply congrArg c
    abel
  · simp [Twenty.atIndex,add_comm]

end Twenty
end

section
/-!
# Common intervals and parallel simple paths

The ends determine every common arc of length at most nine. At the
first unmatched vertex on each side, the girth separates the two faces.
-/
open SimpleGraph
open Fin.NatCast
namespace Twenty
variable {V : Type} {G : SimpleGraph V} {a b : Ring V} {r : ℕ}

structure Hub (G : SimpleGraph V) (a b : Ring V) (r : ℕ) : Prop where
  ga : Good G a
  gb : Good G b
  h0 : a 0=b 0
  he : a ↑r=b ↑r
  before : a 19≠b 19
  after : a (↑r+1)≠b (↑r+1)

lemma Hub.symm (h : Hub G a b r) : Hub G b a r :=
  ⟨h.gb,h.ga,h.h0.symm,h.he.symm,h.before.symm,h.after.symm⟩

lemma Hub.common (h : Hub G a b r) (hg : Girth G) (hr : r ≤ 9)
    (i : ℕ) (hi : i ≤ r) : a ↑i=b ↑i := by
  induction i with
  | zero => exact h.h0
  | succ i ih =>
    have he : atIndex a ↑i 0=atIndex b ↑i 0 := by simpa [atIndex] using ih (by omega)
    by_contra hn
    have hd : atIndex a ↑i 1≠atIndex b ↑i 1 := by simpa [atIndex,add_comm] using hn
    let k : Fin 20 := ↑(r-i:ℕ)
    have hk : k.val=r-i := by
      change (↑(r-i:ℕ):Fin 20).val=r-i
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    have hne : k≠0 := by omega
    apply (h.ga.atIndex ↑i).apart (h.gb.atIndex ↑i) hg he hd k k hne hne (by omega)
    simpa [atIndex,k,← Nat.cast_add,Nat.sub_add_cancel (by omega : i ≤ r)] using h.he

lemma Hub.only (h : Hub G a b r) (hg : Girth G) (hr : 0<r) (hr' : r ≤ 9)
    {i j : Fin 20} (e : a i=b j) : i.val ≤ r := by
  by_contra! hi
  have hj : r<j.val := by
    by_contra! hj
    have f : a j=b j := by simpa using h.common hg hr' j.val hj
    exact hi.not_ge ((h.ga.inj (e.trans f.symm)).symm ▸ hj)
  by_cases hh : 20 < i.val+j.val
  · obtain ⟨h1,h2,h3⟩ := (by decide : ∀ i j : Fin 20, 20 < i.val+j.val →
        -i ≠ 0 ∧ -j ≠ 0 ∧ (-i).val+(-j).val < 20) i j hh
    exact h.ga.flip.apart h.gb.flip hg h.h0 h.before _ _ h1 h2 h3 (by simpa [flip] using e)
  · have hv : (↑r : Fin 20).val=r := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    have ei : (i-↑r).val=i.val-r := by rw [Fin.sub_val_of_le (by omega),hv]
    have ej : (j-↑r).val=j.val-r := by rw [Fin.sub_val_of_le (by omega),hv]
    apply (h.ga.atIndex ↑r).apart (h.gb.atIndex ↑r) hg
      (by simpa [atIndex] using h.he) (by simpa [atIndex,add_comm] using h.after)
      (i-↑r) (j-↑r) (by omega) (by omega) (by omega)
    simpa [atIndex] using e

def wing (c : Ring V) : Ring V := flip (atIndex c 19)

lemma Good.wing (h : Good G a) : Good G (Twenty.wing a) := (h.atIndex 19).flip

lemma wing_eq (a : Ring V) (i : Fin 20) : wing a i = a (19-i) := by
  simp [wing,atIndex,flip,sub_eq_neg_add]

namespace Any
lemma Route.parallel (P Q : Route G) (h0 : P.v 0=Q.v 0) (he : P.last=Q.last)
    (p : ¬ P.sees P.last) (q : ¬ Q.sees Q.last)
    (h : ∀ x, P.sees x → Q.sees x → x=P.v 0)
    (hn : 3 ≤ P.n+Q.n) : cycleGraph (P.n+Q.n) ⊑ G := by
  have inj (i j : ℕ) (hi : i ≤ Q.n) (hj : j ≤ Q.n) (e : Q.v i=Q.v j) : i=j := by
    rcases hi.eq_or_lt with rfl|hi <;> rcases hj.eq_or_lt with rfl|hj
    · rfl
    · exact (q ⟨j,hj,e.symm⟩).elim
    · exact (q ⟨i,hi,e⟩).elim
    · exact Q.inj i j hi hj e
  let R : Route G := {
    n := Q.n
    pos := Q.pos
    v := fun i => Q.v (Q.n-i)
    step := by
      intro i hi
      rw [show Q.n-i=Q.n-(i+1)+1 by omega]
      exact (Q.step _ (by omega)).symm
    inj := by
      intro i j hi hj e
      have := inj _ _ (Nat.sub_le _ _) (Nat.sub_le _ _) e
      omega
  }
  have sep (x : V) (hx : P.sees x) (h' : R.sees x) : False := by
    obtain ⟨i,hi,rfl⟩ := h'
    change i<Q.n at hi
    change P.sees (Q.v (Q.n-i)) at hx
    by_cases hz : i=0
    · subst i
      exact p (he.symm ▸ hx)
    have eq := (h _ hx ⟨Q.n-i,by omega,rfl⟩).trans h0
    have := inj _ _ (by omega) (by omega) eq
    omega
  have hlast : R.last=Q.v 0 := by simp [R,Route.last]
  obtain ⟨T,hT,hT0,_,hTe,_⟩ := two_routes P R he sep
  change T.n=P.n+Q.n at hT
  rw [← hT]
  exact T.cycle (hTe.trans (hlast.trans (h0.symm.trans hT0.symm))) (by omega)

end Any
end Twenty
end

section
/-!
# One side of the four-face perimeter

Starting at vertex zero of the base cycle, travel to vertex nineteen,
replace a common interval by its complementary arc on the outer cycle,
and continue backward to the other end of the central interval.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty
open Any
variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V} {x y z : ℕ}

/-- A downward half-open arc. The start may be 20, meaning vertex 0. -/
private lemma down (gc : Good G c) {lo hi : ℕ} (hl : lo < hi) (hh : hi ≤ 20) :
    ∃ P : Route G, P.n=hi-lo ∧ P.v 0=c ↑hi ∧ P.last=c ↑lo ∧
      ∀ t, P.sees t → ∃ i : ℕ, lo < i ∧ i ≤ hi ∧ c ↑i=t := by
  let P : Route G := {
    n := hi-lo
    pos := by omega
    v := fun i => c ↑(hi-i : ℕ)
    step := by
      intro i h
      rw [show hi-i=hi-(i+1)+1 by omega,Nat.cast_succ]
      exact (gc.step _).symm
    inj := by
      intro i j h k e
      have w := congrArg Fin.val (gc.inj e)
      rw [Fin.val_natCast,Fin.val_natCast] at w
      omega
  }
  refine ⟨P,rfl,rfl,?_,?_⟩
  · change c ↑(hi-(hi-lo):ℕ)=c ↑lo
    rw [show hi-(hi-lo)=lo by omega]
  · rintro _ ⟨i,h,rfl⟩
    change i < hi-lo at h
    exact ⟨hi-i,by omega,by omega,rfl⟩

lemma arm (hg : Girth G) (gb : Good G b) (h : Hub G (wing b) a y)
    (hx : 0<x) (hx' : x ≤ 9) (hy : 0<y) (hy' : y ≤ 9) :
    ∃ P : Route G, P.n=40-x-2*y ∧ P.v 0=b 0 ∧ P.last=b ↑x ∧ ¬P.sees P.last ∧
      ∀ t, P.sees t → (t=b 0 ∨ ∃ i : Fin 20, x < i.val ∧ b i=t) ∨ t ∈ Set.range a := by
  obtain ⟨U,hU,hU0,hUe,u⟩ := down gb (by decide : 19<20) le_rfl
  obtain ⟨W,hW,hW0,hWe,w⟩ := down h.gb (show y<20 by omega) le_rfl
  obtain ⟨T,hT,hT0,hTe,t⟩ := down gb (show x<19-y by omega) (by omega)
  have u0 : U.v 0=b 0 := hU0
  have us (v : V) (hv : U.sees v) : v=b 0 := by
    obtain ⟨i,hi,hi',rfl⟩ := u v hv
    rw [show i=20 by omega]
    rfl
  have f0 : b 19=a 0 := h.h0
  have ws (v : V) (hv : W.sees v) : v ∈ Set.range a := by
    obtain ⟨i,_,_,rfl⟩ := w v hv
    exact ⟨_,rfl⟩
  have cross (i : Fin 20) (e : W.sees (b i)) : i=19 := by
    obtain ⟨j,hj,hj',e⟩ := w _ e
    by_cases h20 : j=20
    · subst j
      exact gb.inj (e.symm.trans f0.symm)
    have h' := h.symm.only hg hy hy' (j := 19-i)
      (by simpa [wing_eq] using e : a ↑j=wing b (19-i))
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)] at h'
    omega
  have ts (v : V) (hv : T.sees v) : ∃ i : Fin 20, x < i.val ∧ i.val < 19 ∧ b i=v := by
    obtain ⟨i,hi,hi',e⟩ := t v hv
    have val : (↑i:Fin 20).val=i := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    exact ⟨_,by omega,by omega,e⟩
  have e0 : U.last=W.v 0 := hUe.trans (f0.trans hW0.symm)
  have e1 : W.last=T.v 0 := by
    rw [hWe,hT0,← h.he,wing_eq]
    apply congrArg b
    symm
    apply eq_sub_iff_add_eq.mpr
    rw [← Nat.cast_add,Nat.sub_add_cancel (by omega)]
    rfl
  obtain ⟨L,hL,hL0,_,hLe,l⟩ := two_routes U W e0 (by
    intro v hu hw
    rw [us v hu] at hw
    exact (by decide : (0:Fin 20) ≠ 19) (cross 0 hw))
  obtain ⟨P,hP,hP0,_,hPe,p⟩ := two_routes L T (hLe.trans e1) (by
    intro v hl ht
    obtain ⟨i,hi,hi',rfl⟩ := ts v ht
    rcases (l _).mp hl with hu|hw
    · have := gb.inj (us _ hu)
      omega
    · have := cross i hw
      omega)
  have he := hPe.trans hTe
  refine ⟨P,by omega,hP0.trans (hL0.trans u0),he,?_,?_⟩
  · rw [he]
    intro hv
    have vv : (↑x:Fin 20).val=x := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    rcases (p _).mp hv with hl|ht
    · rcases (l _).mp hl with hu|hw
      · have := gb.inj (us _ hu)
        omega
      · have := cross ↑x hw
        omega
    · obtain ⟨i,hi,_,ei⟩ := ts _ ht
      have := gb.inj ei
      omega
  · intro v hv
    rcases (p _).mp hv with hl|ht
    · rcases (l _).mp hl with hu|hw
      · exact Or.inl (Or.inl (us _ hu))
      · exact Or.inr (ws _ hw)
    · obtain ⟨i,hi,_,ei⟩ := ts v ht
      exact Or.inl (Or.inr ⟨i,hi,ei⟩)

theorem chain64 (hg : Girth G) (mid : Hub G b c x)
    (left : Hub G (wing b) a y) (right : Hub G (wing c) d z)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (sum : x+y+z=8)
    (ac : Disjoint (Set.range a) (Set.range c))
    (bd : Disjoint (Set.range b) (Set.range d))
    (ad : Disjoint (Set.range a) (Set.range d)) : cycleGraph 64 ⊑ G := by
  obtain ⟨P,hP,hP0,hPe,hP',p⟩ := arm hg mid.ga left hx (by omega) hy (by omega)
  obtain ⟨Q,hQ,hQ0,hQe,hQ',q⟩ := arm hg mid.gb right hx (by omega) hz (by omega)
  rw [show 64=P.n+Q.n by omega]
  apply P.parallel Q (hP0.trans (mid.h0.trans hQ0.symm))
    (hPe.trans (mid.he.trans hQe.symm)) hP' hQ' _ (by omega)
  intro v hv hv'
  rw [hP0]
  rcases p v hv with (u|⟨i,hi,ei⟩)|u
  · exact u
  · rcases q v hv' with (f|⟨j,_,ej⟩)|w
    · exact f.trans mid.h0.symm
    · exact (hi.not_ge (mid.only hg hx (by omega) (ei.trans ej.symm))).elim
    · exact (Set.disjoint_left.mp bd ⟨i,ei⟩ w).elim
  · rcases q v hv' with (f|⟨j,_,ej⟩)|w
    · exact f.trans mid.h0.symm
    · exact (Set.disjoint_left.mp ac u ⟨j,ej⟩).elim
    · exact (Set.disjoint_left.mp ad u w).elim

end Twenty
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Twenty
variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V} {x y z : ℕ}

lemma Span.one {u v : V} (h : G.Adj u v) : Span G u v u v 1 := by
  refine ⟨by decide,fun k => if k=0 then u else v,⟨?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · intro i hi
    rw [show i=0 by omega]
    exact h
  · intro i hi
    omega

lemma Hub.external (h : Hub G (wing b) a y) (hg : Girth G) (hy : 0<y) (hy' : y ≤ 9) :
    a 0=b 19 ∧ b 0≠a 1 ∧ b 0≠a 19 := by
  have e : b 18=a 1 := h.common hg hy' 1 hy
  exact ⟨h.h0.symm,e ▸ h.ga.inj.ne (by decide : (19:Fin 20) ≠ 1),h.before⟩

end Twenty
end

section
/-!
# Aligning runs outside an invariant matching

At a vertex reached by a nonmatching edge there is exactly one other
nonmatching continuation. Consequently two aligned nonmatching paths
agree as far as they both continue. At a matching edge, independence
lets us arrange either continuation on either end.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b : Ring V}

def Mark (M : V → V) (a : Ring V) (i : Fin 20) := a (i+1) = M (a i)

variable [Fintype V] [DecidableRel G.Adj]

structure Setting (G : SimpleGraph V) (M : V → V) [Fintype V] [DecidableRel G.Adj]
    : Prop extends Action G M where
  indep : Independent G M
  h32 : ¬ cycleGraph 32 ⊑ G

variable (S : Setting G M)
include S
lemma match_map (g : G ≃g G) (i : Fin 20) : Mark M (g ∘ a) i ↔ Mark M a i := by
  simp only [Mark,Function.comp_apply,S.equiv,g.injective.eq_iff]

lemma next_not (ha : Good G a) {i : Fin 20} (h : Mark M a i) :
    ¬ Mark M a (i+1) := by
  intro h'
  have e := S.flip_match h
  apply ha.inj.ne (show i+1+1≠i from (by decide : ∀ i : Fin 20, i+1+1≠i) i)
  exact h'.trans e.symm

lemma before_ne {i : Fin 20} (m : Mark M a (i-1)) : a (i-1) = M (a i) := by
  unfold Mark at m
  rw [sub_add_cancel] at m
  exact S.flip_match m

lemma after_ne {i : Fin 20} (m : ¬ Mark M a (i-1)) : a (i-1) ≠ M (a i) := by
  unfold Mark at m
  rw [sub_add_cancel] at m
  exact S.flip_non m

lemma line (ha : Good G a) (hb : Good G b) (i : Fin 20)
    (e0 : a i=b i) (e1 : a (i+1)=b (i+1))
    (p : ¬ Mark M a i) (u : Mark M a (i+1) ↔ Mark M b (i+1)) :
    a (i+1+1)=b (i+1+1) := by
  by_cases h : Mark M a (i+1)
  · exact h.trans ((congrArg M e1).trans (u.mp h).symm)
  have h' := u.not.mp h
  have ad : G.Adj (a (i+1)) (b (i+1+1)) := e1.symm ▸ hb.step (i+1)
  have neq : a i ≠ a (i+1+1) := ha.inj.ne ((by decide : ∀ i : Fin 20, i≠i+1+1) i)
  apply (S.other (ha.step i).symm (S.flip_non p) (ha.step (i+1)) h ad _ neq _).symm
  · rw [e1]; exact h'
  · rw [e0]; exact hb.inj.ne ((by decide : ∀ i : Fin 20, i≠i+1+1) i)

lemma startM (ha : Good G a) (hb : Good G b)
    (ma : Mark M a 0) (mb : Mark M b 0) (alt : Bool) :
    ∃ g : G ≃g G, a 0=g (b 0) ∧ a 1=g (b 1) ∧
       a 19≠g (b 19) ∧ (if alt then a 2=g (b 2) else a 2≠g (b 2)) := by
  have eq : a 1=M (a 0) := ma
  have eq' : b 1=M (b 0) := mb
  obtain ⟨y,hy,ny,dy⟩ := fourth S.hd (ha.step 0) (ha.step 19).symm
    (ha.inj.ne (by decide : (0:Fin 20)+1≠19))
  have choice : ∃ w, G.Adj (a 1) w ∧ w ≠ a 0 ∧ (if alt then a 2=w else a 2≠w) := by
    cases alt
    · obtain ⟨w,hw,nw,dw⟩ := fourth S.hd (ha.step 0).symm (ha.step 1)
        (ha.inj.ne (by decide : (0:Fin 20)≠1+1))
      exact ⟨w,hw,nw.symm,dw⟩
    · exact ⟨_,ha.step 1,ha.inj.ne (by decide : (1:Fin 20)+1≠0),rfl⟩
  obtain ⟨w,hw,nw,dw⟩ := choice
  have bn : b 19≠M (b 0) := by rw [← eq']; exact hb.inj.ne (by decide)
  have yn : y ≠ M (a 0) := by rw [← eq];exact ny.symm
  have be : G.Adj (M (b 0)) (b 2) := by rw [← eq'];exact hb.step 1
  obtain ⟨g,hg,gy,gw⟩ := S.indep (b 0) (b 19) (b 2) (a 0) y w
    (hb.step 19).symm bn be (hb.inj.ne (by decide)) hy yn (eq ▸ hw) nw
  refine ⟨g,hg.symm,?_,?_,?_⟩
  · rw [eq,eq',← S.equiv,hg]
  · rw [gy]; exact dy
  · rw [gw]; exact dw

theorem edge (ha : Good G a) (hb : Good G b) (ma : Mark M a 0) (mb : Mark M b 0) :
    ∃ g : G ≃g G, Hub G a (g ∘ b) 1 := by
  obtain ⟨g,h0,h1,hn,h2⟩ := startM S ha hb ma mb false
  exact ⟨g,ha,hb.map g,h0,h1,hn,h2⟩

lemma first (ha : Good G a) (hb : Good G b) (ma : Mark M a 0) (mb : Mark M b 0)
    (p : Mark M a 2) (q : ¬ Mark M b 2) : ∃ g : G ≃g G, Hub G a (g ∘ b) 2 := by
  obtain ⟨g,h0,_,hn,h2⟩ := startM S ha hb ma mb true
  change a 2=g (b 2) at h2
  refine ⟨g,ha,hb.map g,h0,h2,hn,?_⟩
  change a 3≠g (b 3)
  intro e
  exact q ((match_map S g 2).mp (e.symm.trans ((show a 3=M (a 2) from p).trans (congrArg M h2))))

end Twenty.Ports.Run
end

section
/-!
# Opposite continuations across a full gap
If two matching edges delimit a nonmatching run, an automorphism can
hold that segment fixed and change the exits at both ends. In particular
a two-edge run is forbidden in the absence of a 32-cycle.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b : Ring V} {r : ℕ}

structure Gap (M : V → V) (a : Ring V) (r : ℕ) : Prop where
  lo : 3 ≤ r
  first : Mark M a 0
  inside : ∀ i : ℕ, 1 ≤ i → i+1 < r → ¬ Mark M a (↑i)
  last : Mark M a (↑r-1)

variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M)
include S

lemma turnMark (a : Ring V) (m i : Fin 20) :
    Mark M (flip (atIndex a m)) i ↔ Mark M a (m-i-1) := by
  simp only [Mark,flip,atIndex]
  rw [show -(i+1)+m=m-i-1 by abel,show -i+m=m-i by abel,sub_add_cancel]
  exact ⟨fun h => S.flip_match h,fun h => S.flip_match h⟩

lemma mirror (h : Gap M a r) : Gap M (flip (atIndex a ↑r)) r := by
  refine ⟨h.lo,?_,?_,?_⟩
  · rw [turnMark S,sub_zero]; exact h.last
  · intro i hi hi'
    rw [turnMark S,sub_sub,← Nat.cast_succ,show ((↑r:Fin 20)-↑i.succ) = ↑(r-i.succ:ℕ) by
      symm; apply eq_sub_iff_add_eq.mpr; rw [← Nat.cast_add,Nat.sub_add_cancel (by omega : i.succ ≤ r)]]
    exact h.inside _ (by omega) (by omega)
  · rw [turnMark S,show (↑r:Fin 20)-(↑r-1)-1=0 by abel]
    exact h.first

lemma fix (ha : Good G a) (h : Gap M a r) :
    ∃ g : G ≃g G, g (a 0)=a 0 ∧ g (a ↑r)=a ↑r ∧ g (a 19)≠a 19 := by
  obtain ⟨g,e0,e1,en,e2⟩ := startM S ha ha h.first h.first true
  change a 2=g (a 2) at e2
  have hr := h.lo
  have go (i : ℕ) (hi : 1 ≤ i) (hu : i<r) :
      a ↑i=g (a ↑i) ∧ a (↑i+1)=g (a (↑i+1)) := by
    induction i, hi using Nat.le_induction with
    | base => exact ⟨e1,e2⟩
    | succ i hi ih =>
      obtain ⟨e,f⟩ := ih (by omega)
      rw [Nat.cast_succ]
      exact ⟨f,line S ha (ha.map g) _ e f (h.inside i hi hu) (match_map S g _).symm⟩
  have e := (go (r-1) (by omega) (by omega)).2
  rw [← Nat.cast_succ,show (r-1).succ=r by omega] at e
  exact ⟨g,e0.symm,e.symm,en.symm⟩

theorem full (ha : Good G a) (h : Gap M a r) :
    ∃ g : G ≃g G, Hub G a (g ∘ a) r := by
  obtain ⟨g,g0,gr,gl⟩ := fix S ha h
  obtain ⟨j,jr,j0,jh⟩ := fix S (ha.atIndex ↑r).flip (mirror S h)
  simp only [flip,atIndex,neg_zero,zero_add,neg_add_cancel] at jr j0 jh
  rw [show -(19:Fin 20)+(↑r:Fin 20)=↑r+1 by
    rw [show -(19:Fin 20)=1 by decide,add_comm]] at jh
  by_cases ht : g (a (↑r+1))=a (↑r+1)
  · by_cases hu : j (a 19)=a 19
    · refine ⟨j.trans g,ha,ha.map _,?_,?_,?_,?_⟩
      · change a 0=g (j (a 0)); rw [j0,g0]
      · change a ↑r=g (j (a ↑r)); rw [jr,gr]
      · change a 19≠g (j (a 19));rw [hu];exact gl.symm
      · change a (↑r+1)≠g (j (a (↑r+1)))
        exact fun e => jh (g.injective (e.symm.trans ht.symm))
    exact ⟨j,ha,ha.map j,j0.symm,jr.symm,Ne.symm hu,jh.symm⟩
  exact ⟨g,ha,ha.map g,g0.symm,gr.symm,gl.symm,Ne.symm ht⟩

lemma noFour (h : Hub G a b 4) : False := by
  rcases h.ga.hover h.gb S.hg S.h32 h.h0
    (h.common S.hg (by decide) 1 (by decide))
    (h.common S.hg (by decide) 2 (by decide))
    (h.common S.hg (by decide) 3 (by decide)) h.he with e|e
  · exact h.after e
  exact h.before e

theorem noTwo (ha : Good G a) (h : Gap M a 4) : False := by
  obtain ⟨_,hub⟩ := full S ha h
  exact noFour S hub

end Twenty.Ports.Run
end

section
/-!
# The only possible runs are one, three and four

An overlap of part of a run along a nonmatching path rules out runs longer than
four unless a whole face avoids the matching. A four-edge overlap
starting on a matching edge excludes coexistence of three and four.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b : Ring V} {r : ℕ}

lemma rotMark (M : V → V) (a : Ring V) (m i : Fin 20) :
    Mark M (atIndex a m) i ↔ Mark M a (i+m) := by
  simp only [Mark,atIndex,add_right_comm i 1 m]

def Free (M : V → V) (a : Ring V) (r : ℕ) :=
  ∀ j : ℕ, j<r → ¬Mark M a ↑j

def Hits (G : SimpleGraph V) (M : V → V) :=
  ∀ a : Ring V, Good G a → ∃ i, Mark M a i

def Has (G : SimpleGraph V) (M : V → V) (r : ℕ) :=
  ∃ a : Ring V, Good G a ∧ Gap M a r

variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M)
include S

lemma along (ha : Good G a) (hb : Good G b)
    (fa : Free M a r) (fb : Free M b r) (hr : 0<r) :
    ∃ g : G ≃g G, ∀ j : ℕ, j ≤ r → a ↑j=g (b ↑j) := by
  obtain ⟨g,h0,h1⟩ := S.nt _ _ _ _ (hb.step 0) (fb 0 hr) (ha.step 0) (fa 0 hr)
  refine ⟨g,?_⟩
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => exact h0.symm
    | 1 => exact h1.symm
    | k+2 =>
      have zn := ih k (by omega) (by omega)
      have e := ih (k+1) (by omega) (by omega)
      have ne : ¬ Mark M (g ∘ b) (↑(k+1:ℕ)) :=
        (match_map S g _).not.mpr (fb _ (by omega))
      rw [Nat.cast_succ] at e ne
      rw [Nat.cast_succ,Nat.cast_succ]
      refine line S ha (hb.map g) _ zn e (fa _ (by omega)) ?_
      apply iff_of_false _ ne
      simpa only [Nat.cast_succ] using fa (k+1) (by omega)

theorem partialHub (ha : Good G a) (hb : Good G b)
    (fa : Free M a r) (fb : Free M b r) (hr : 0<r)
    (l : ¬Mark M a 19) (l' : Mark M b 19)
    (y : Mark M a ↑r) (y' : ¬Mark M b ↑r) :
    ∃ g : G ≃g G, Hub G a (g ∘ b) r := by
  obtain ⟨g,he⟩ := along S ha hb fa fb hr
  refine ⟨g,ha,hb.map g,he 0 (by omega),he r le_rfl,?_,?_⟩
  · intro e
    have x : a 0=g (b 0) := he 0 (by omega)
    apply l
    change a 0=M (a 19)
    rw [e,x]
    exact ((match_map S g 19).mpr l')
  · intro e
    apply y'
    apply (match_map S g _).mp
    exact e.symm.trans (y.trans (congrArg M (he r le_rfl)))

theorem noFive (H : Hits G M) (ha : Good G a) (f : Free M a 5) : False := by
  obtain ⟨i,hi⟩ := H a ha
  have p : ∃ j : ℕ, Mark M a ↑j := ⟨i.val,by simpa using hi⟩
  classical
  let m := Nat.find p
  have hm : Mark M a ↑m := Nat.find_spec p
  have low : 5 ≤ m := by by_contra! h; exact f m h hm
  let b := flip (atIndex a ↑m)
  have hb := (ha.atIndex ↑m).flip
  have pre : Mark M b 19 := by
    unfold b
    rw [turnMark S,show (↑m:Fin 20)-19-1=↑m by
      rw [sub_sub,show (19:Fin 20)+1=0 by decide,sub_zero]]
    exact hm
  have fr : Free M b 5 := by
    intro j hj
    unfold b
    rw [turnMark S,sub_sub,← Nat.cast_succ]
    have e : (↑m:Fin 20)-↑j.succ = ↑(m-j.succ:ℕ) := by
      symm
      apply eq_sub_iff_add_eq.mpr
      rw [← Nat.cast_add,Nat.sub_add_cancel (by omega : j.succ ≤ m)]
    rw [e]
    exact Nat.find_min p (by change m-j.succ < m;omega)
  let c := flip (atIndex b 4)
  have fc : Free M c 4 := by
    intro j hj
    unfold c
    rw [turnMark S]
    interval_cases j
    · exact fr 3 (by decide)
    · exact fr 2 (by decide)
    · exact fr 1 (by decide)
    · exact fr 0 (by decide)
  have cl : ¬ Mark M c 19 := by unfold c; rw [turnMark S]; exact fr 4 (by decide)
  have cr : Mark M c ↑(4:ℕ) := by unfold c; rw [turnMark S]; exact pre
  obtain ⟨g,h⟩ := partialHub S (hb.atIndex 4).flip hb fc (fun i h => fr i (by omega))
    (by decide) cl pre cr (fr 4 (by decide))
  exact noFour S h

theorem separate (h : Has G M 5) (h' : Has G M 6) : False := by
  obtain ⟨a,ha,f⟩ := h
  obtain ⟨b,hb,q⟩ := h'
  obtain ⟨g,h0,h1,hl,h2⟩ := startM S ha hb f.first q.first true
  change a 2=g (b 2) at h2
  have h3 := line S ha (hb.map g) 1 h1 h2 (f.inside 1 (by decide) (by decide))
    (iff_of_false (f.inside 2 (by decide) (by decide))
      ((match_map S g _).not.mpr (q.inside 2 (by decide) (by decide))))
  have h4 := line S ha (hb.map g) 2 h2 h3 (f.inside 2 (by decide) (by decide))
    (iff_of_false (f.inside 3 (by decide) (by decide))
      ((match_map S g _).not.mpr (q.inside 3 (by decide) (by decide))))
  apply noFour S (a:=a) (b:=g ∘ b)
  refine ⟨ha,hb.map g,h0,h4,hl,?_⟩
  intro e
  apply q.inside 4 (by decide) (by decide)
  exact (match_map S g _).mp (e.symm.trans (f.last.trans (congrArg M h4)))

theorem possibilities (H : Hits G M) (ha : Good G a) (h : Mark M a 0) :
    Gap M a 3 ∨ Gap M a 5 ∨ Gap M a 6 := by
  have h1 : ¬ Mark M a 1 := next_not S ha h
  by_cases h2 : Mark M a 2
  · left
    refine ⟨by decide,h,?_,h2⟩
    intro i hi hi'; have : i ≤ 1 := by omega
    interval_cases i; exact h1
  right
  have h3 : ¬ Mark M a 3 := by
    intro h3
    apply noTwo S ha
    refine ⟨by decide,h,?_,h3⟩
    intro i hi hi'; have : i ≤ 2 := by omega
    interval_cases i
    · exact h1
    · exact h2
  by_cases h4 : Mark M a 4
  · left
    refine ⟨by decide,h,?_,h4⟩
    intro i hi hi'; have : i ≤ 3 := by omega
    interval_cases i
    · exact h1
    · exact h2
    · exact h3
  right
  have h5 : Mark M a 5 := by
    by_contra hn
    apply noFive S H (ha.atIndex 1)
    intro i hi
    rw [rotMark]
    interval_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact hn
  refine ⟨by decide,h,?_,h5⟩
  intro i hi hi'; have : i ≤ 4 := by omega
  interval_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end Twenty.Ports.Run
end

section
/-!
# Separation of the private portions of two faces

Two 20-cycles coinciding exactly along r edges leave two arcs of length
20 minus r. Any connection between their private portions which avoids
the common interval must have length at least r. Use whichever endpoint
of the interval gives the shorter route back.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {r n : ℕ}
variable {x y u v z w : V}

lemma forkBound (hg : Girth G) {l m : ℕ} (P : Span G x u v z l)
    (Q : Span G x y w z m) (hne : u≠y) : 20 ≤ l+m := by
  obtain ⟨hl,p,hp,h0,h1,_,he⟩ := P
  obtain ⟨hm,q,hq,g0,g1,_,ge⟩ := Q
  by_contra! h
  exact Path.fork hg hp hq (h0.trans g0.symm) (by rw [h1,g1];exact hne) hl hm h (he.trans ge.symm)

lemma distBack (a : Ring V) (i : Fin 20) (hi : 0 < i.val) (ha : Good G a) :
    Span G (a 0) (a 19) (flip a (0+↑(20-i.val:ℕ)-1)) (a i) (20-i.val) := by
  have h := ha.flip.span 0 (show 0<20-i.val by omega)
  have eq : flip a (0+↑(20-i.val : ℕ))=a i := by
    unfold flip
    rw [zero_add]
    apply congrArg a
    exact (by decide : ∀ i : Fin 20, -(↑(20-i.val : ℕ) : Fin 20)=i) i
  rw [eq] at h
  exact h

lemma distFwd (a : Ring V) (i : Fin 20) (hi : r < i.val) (ha : Good G a) :
    Span G (a ↑r) (a (↑r+1)) (a (i-1)) (a i) (i.val-r) := by
  have h := ha.span (↑r) (show 0 < i.val-r by omega)
  rw [← Nat.cast_add,Nat.add_sub_of_le hi.le,Fin.cast_val_eq_self] at h
  exact h

lemma parts (hg : Girth G) (h : Hub G a b r) {i j : Fin 20}
    (hi : r < i.val) (hj : r < j.val) (hn : n<r) (p : Span G (a i) u v (b j) n)
    (hnm : u ∉ Set.range a) : False := by
  have A := distFwd a i hi h.ga
  have B := distFwd b j hj h.gb
  rw [← h.he] at B
  have lb := forkBound hg (A.append p (fun e => hnm ⟨_,e⟩)) B h.after
  have C := distBack a i (by omega) h.ga
  have D := distBack b j (by omega) h.gb
  rw [← h.h0] at D
  have ub := forkBound hg (C.append p (fun e => hnm ⟨_,e⟩)) D h.before
  omega

theorem bridge (hg : Girth G) (h : Hub G a b r) (hr : 5≤r) (hr' : r≤6)
    (hc : Good G c) (sep : ∀ k : Fin 20, k.val≤r → a k ∉ Set.range c)
    (start stop : ℕ) (_hs : stop<20) (hlo : start ≤ stop) (hlen : stop ≤ start+4)
    (ha : c ↑start ∈ Set.range a) (hb : c ↑stop ∈ Set.range b) : False := by
  have cut (k : Fin 20) (e : a k ∈ Set.range c) : r<k.val :=
    lt_of_not_ge (fun hk => sep k hk e)
  obtain ⟨j,ej⟩ := hb
  have hj : r < j.val := by
    by_contra! hj
    have q := h.common hg (by omega) j.val hj
    rw [Fin.cast_val_eq_self] at q
    exact sep j hj ⟨_,(q.trans ej).symm⟩
  induction hlo using Nat.decreasingInduction with
  | self =>
    obtain ⟨i,ei⟩ := ha
    exact (cut i ⟨_,ei.symm⟩).not_ge (h.only hg (by omega) (by omega) (ei.trans ej.symm))
  | of_succ k hk ih =>
    by_cases z : c ↑(k+1:ℕ) ∈ Set.range a
    · exact ih (by omega) z
    obtain ⟨i,ei⟩ := ha
    have P := hc.span ↑k (show 0 < stop-k by omega)
    have e : (↑k : Fin 20)+↑(stop-k:ℕ)=↑stop := by
      rw [← Nat.cast_add,Nat.add_sub_of_le hk.le]
    rw [e,← ei,← ej] at P
    rw [Nat.cast_succ] at z
    exact parts hg h (cut i ⟨_,ei.symm⟩) hj (by omega) P z

end Twenty.Ports.Run
end

section
/-!
# Three shortest paths to the same antipode

A matching edge at the common start lies on exactly one arm. The other
two arms start with runs of nonmatching edges. Their individual lengths
and their sum would all be allowed run lengths. A sum at most four then
forces a run of length two or the coexistence of lengths three and four.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {p q r : ℕ → V}

private def stitch (p q : ℕ → V) : Ring V := fun i =>
  if i.val ≤ 10 then p i.val else q (20-i.val)

private lemma paired (hg : Girth G) (hp : Path G p 10) (hq : Path G q 10)
    (s : p 0 = q 0) (e : p 10 = q 10) (d : p 1 ≠ q 1) :
    Good G (stitch p q) := by
  have hp' : Path G p 9 := ⟨fun i h => hp.step i (by omega),fun i h => hp.nb i (by omega)⟩
  have hq' : Path G q 9 := ⟨fun i h => hq.step i (by omega),fun i h => hq.nb i (by omega)⟩
  have step : ∀ i, G.Adj (stitch p q i) (stitch p q (i+1)) := by
    intro i
    fin_cases i
    · exact hp.step 0 (by decide)
    · exact hp.step 1 (by decide)
    · exact hp.step 2 (by decide)
    · exact hp.step 3 (by decide)
    · exact hp.step 4 (by decide)
    · exact hp.step 5 (by decide)
    · exact hp.step 6 (by decide)
    · exact hp.step 7 (by decide)
    · exact hp.step 8 (by decide)
    · exact hp.step 9 (by decide)
    · exact show G.Adj (p 10) (q 9) by rw [e];exact (hq.step 9 (by decide)).symm
    · exact (hq.step 8 (by decide)).symm
    · exact (hq.step 7 (by decide)).symm
    · exact (hq.step 6 (by decide)).symm
    · exact (hq.step 5 (by decide)).symm
    · exact (hq.step 4 (by decide)).symm
    · exact (hq.step 3 (by decide)).symm
    · exact (hq.step 2 (by decide)).symm
    · exact (hq.step 1 (by decide)).symm
    · exact show G.Adj (q 1) (p 0) by rw [s];exact (hq.step 0 (by decide)).symm
  have nb : ∀ i, stitch p q i ≠ stitch p q (i+2) := by
    intro i
    fin_cases i
    · exact hp.nb 0 (by decide)
    · exact hp.nb 1 (by decide)
    · exact hp.nb 2 (by decide)
    · exact hp.nb 3 (by decide)
    · exact hp.nb 4 (by decide)
    · exact hp.nb 5 (by decide)
    · exact hp.nb 6 (by decide)
    · exact hp.nb 7 (by decide)
    · exact hp.nb 8 (by decide)
    · exact hp'.fork hg hq' s d (by decide) (by decide) (by decide)
    · exact show p 10 ≠ q 8 by rw [e];exact (hq.nb 8 (by decide)).symm
    · exact (hq.nb 7 (by decide)).symm
    · exact (hq.nb 6 (by decide)).symm
    · exact (hq.nb 5 (by decide)).symm
    · exact (hq.nb 4 (by decide)).symm
    · exact (hq.nb 3 (by decide)).symm
    · exact (hq.nb 2 (by decide)).symm
    · exact (hq.nb 1 (by decide)).symm
    · exact show q 2 ≠ p 0 by rw [s];exact (hq.nb 0 (by decide)).symm
    · exact d.symm
  exact ⟨shortRing hg _ step nb (fun i j _ => .inl (j-i).isLt),step⟩

variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M) (H : Hits G M)
include S H

private lemma short_arm (hp : Path G p 10) (hq : Path G q 10) (hr : Path G r 10)
    (s1 : p 0=q 0) (s2 : p 0=r 0) (e1 : p 10=q 10) (e2 : p 10=r 10)
    (d1 : p 1 ≠ q 1) (_d2 : p 1 ≠ r 1) (d3 : q 1 ≠ r 1)
    (m : p 1=M (p 0)) (mr : r 2=M (r 1)) : False := by
  let a := atIndex (stitch q p) 19
  let b := atIndex (stitch q r) 18
  have aok : Good G a := (paired S.hg hq hp s1.symm e1.symm d1.symm).atIndex 19
  have bok : Good G b := (paired S.hg hq hr (s1.symm.trans s2) (e1.symm.trans e2) d3).atIndex 18
  have ma : Mark M a 0 := S.flip_match (show p 1=M (q 0) by rwa [← s1])
  have mb : Mark M b 0 := S.flip_match mr
  have n : ¬Mark M a 3 := by
    rcases possibilities S H aok ma with z|z|z
    · exact next_not S aok (i:=2) z.last
    · exact z.inside 3 (by decide) (by decide)
    exact z.inside 3 (by decide) (by decide)
  rcases possibilities S H bok mb with z|z|z
  · exact next_not S aok ma z.last
  · exact n z.last
  have ga : Gap M a 5 := by
    refine ⟨by decide,ma,?_,z.last⟩
    intro i lo hi
    have : i ≤ 3 := by omega
    interval_cases i
    · exact z.inside 2 (by decide) (by decide)
    · exact z.inside 3 (by decide) (by decide)
    · exact z.inside 4 (by decide) (by decide)
  exact separate S ⟨a,aok,ga⟩ ⟨b,bok,z⟩

private lemma marked_arm (hp : Path G p 10) (hq : Path G q 10) (hr : Path G r 10)
    (s1 : p 0=q 0) (s2 : p 0=r 0) (e1 : p 10=q 10) (e2 : p 10=r 10)
    (d1 : p 1 ≠ q 1) (d2 : p 1 ≠ r 1) (d3 : q 1 ≠ r 1)
    (m : p 1=M (p 0)) : False := by
  by_cases mr : r 2=M (r 1)
  · exact short_arm S H hp hq hr s1 s2 e1 e2 d1 d2 d3 m mr
  by_cases mq : q 2=M (q 1)
  · exact short_arm S H hp hr hq s2 s1 e2 e1 d2 d1 d3.symm m mq
  have aok := (paired S.hg hq hp s1.symm e1.symm d1.symm).atIndex 19
  have ma : Mark M (atIndex (stitch q p) 19) 0 :=
    S.flip_match (show p 1=M (q 0) by rwa [← s1])
  have n : q 3 ≠ M (q 2) := by
    rcases possibilities S H aok ma with z|z|z
    · exact (mq z.last).elim
    · exact z.inside 3 (by decide) (by decide)
    exact z.inside 3 (by decide) (by decide)
  have bok := (paired S.hg hq hr (s1.symm.trans s2) (e1.symm.trans e2) d3).atIndex 18
  apply noFive S H bok
  intro i hi
  interval_cases i
  · exact S.flip_non mr
  · exact S.flip_non (show r 1 ≠ M (q 0) by rw [← s1,← m];exact d2.symm)
  · exact next_not S aok ma
  · exact mq
  · exact n

theorem noTheta (hp : Path G p 10) (hq : Path G q 10) (hr : Path G r 10)
    (s1 : p 0=q 0) (s2 : p 0=r 0) (e1 : p 10=q 10) (e2 : p 10=r 10)
    (d1 : p 1 ≠ q 1) (d2 : p 1 ≠ r 1) (d3 : q 1 ≠ r 1) : False := by
  have q1 : G.Adj (p 0) (q 1) := s1.symm ▸ hq.step 0 (by decide)
  have r1 : G.Adj (p 0) (r 1) := s2.symm ▸ hr.step 0 (by decide)
  rcases three S.hd (hp.step 0 (by decide)) q1 r1 (S.ma _) d1 d2 d3 with h|h|h
  · exact marked_arm S H hp hq hr s1 s2 e1 e2 d1 d2 d3 h.symm
  · exact marked_arm S H hq hp hr s1.symm (s1.symm.trans s2) e1.symm (e1.symm.trans e2)
      d1.symm d3 d2 (h.symm.trans (congrArg M s1))
  exact marked_arm S H hr hp hq s2.symm (s2.symm.trans s1) e2.symm (e2.symm.trans e1)
    d2.symm d3.symm d1 (h.symm.trans (congrArg M s2))

end Twenty.Ports.Run
end

section
/-!
# A choice of two detours

A path of at most three edges joins an attachment point on two
alternative faces to the origin of a third face. A contact on the
third face must lie in its five central positions. If both alternatives
touched, these positions would give a forbidden short connection.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c : Ring V} {r n : ℕ}
variable {x y u v : V}

def Near (G : SimpleGraph V) (a c : Ring V) :=
  ∃ (u v : V) (d : ℕ), d ≤ 3 ∧ Span G (a 0) u v (c 0) d ∧
    u≠a 1 ∧ u≠a 19 ∧ v≠c 1 ∧ v≠c 19

lemma reverse (P : Span G x u v y n) : Span G y v u x n := by
  obtain ⟨hn,p,hp,h0,h1,he,hy⟩ := P
  refine ⟨hn,fun i => p (n-i),⟨?_,?_⟩,?_,he,?_,?_⟩
  · intro i hi
    rw [show n-i=n-(i+1)+1 by omega]
    exact (hp.step _ (by omega)).symm
  · intro i hi
    rw [show n-i=n-(i+2)+2 by omega]
    exact (hp.nb _ (by omega)).symm
  · simpa using hy
  · dsimp only; rwa [show n-(n-1)=1 by omega]
  · dsimp only; rwa [Nat.sub_self]

lemma Near.symm (h : Near G a c) : Near G c a := by
  obtain ⟨_,_,_,d,P,hu,hv,hx,hy⟩ := h
  exact ⟨_,_,_,d,reverse P,hx,hy,hu,hv⟩

lemma zeroArc (ga : Good G a) (j : Fin 20) :
    ∃ q : Ring V, Good G q ∧ q 0=a 0 ∧
      (q 1=a 1 ∨ q 1=a 19) ∧ ∃ k : ℕ, k ≤ 10 ∧ q ↑k=a j := by
  by_cases h : j.val ≤ 10
  · exact ⟨_,ga,rfl,Or.inl rfl,j.val,h,by simp⟩
  · exact ⟨_,ga.flip,rfl,Or.inr rfl,(-j).val,
      (by decide : ∀ j : Fin 20, ¬ j.val≤10 → (-j).val≤10) j h, by simp [flip]⟩

variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M) (H : Hits G M)
include S H

lemma exterior (ga : Good G a) (P : Span G (a 0) u v x n)
    (d : n ≤ 10) (h1 : u≠a 1) (h9 : u≠a 19) : x ∉ Set.range a := by
  rintro ⟨j,rfl⟩
  obtain ⟨q,gq,s,t,k,l,e⟩ := zeroArc ga j
  obtain ⟨hn,p,hp,h0,hp1,he,hy⟩ := P
  have nn : p 1≠q 1 := by rw [hp1];rcases t with h|h <;> rw [h] <;> assumption
  have hh : 20 ≤ n+k := by
    by_contra! sm
    by_cases z : k=0
    · rw [z,Nat.cast_zero,s] at e
      exact hp.ne S.hg hn (by omega) (h0.trans (e.trans hy.symm))
    exact Path.fork S.hg hp (gq.path k) (h0.trans s.symm) nn hn (by omega) sm (hy.trans e.symm)
  have hh' : j=10 := by
    by_contra nj
    obtain ⟨q,gq,eq,hq,k,hk,eq'⟩ :
        ∃ q, Good G q ∧ q 0=a 0 ∧ (q 1=a 1 ∨ q 1=a 19) ∧
        ∃ k : ℕ, k<10 ∧ q ↑k=a j := by
      by_cases h : j.val < 10
      · exact ⟨a,ga,rfl,Or.inl rfl,j.val,h,by simp⟩
      · exact ⟨_,ga.flip,rfl,Or.inr rfl,(-j).val,
          (by decide : ∀ j : Fin 20, ¬ j.val<10 → j≠10 → (-j).val<10) j h nj,by simp [flip]⟩
    have ne : p 1≠q 1 := by rw [hp1];rcases hq with h|h <;> rw [h] <;> assumption
    by_cases z : k=0
    · rw [z,Nat.cast_zero,eq] at eq'
      exact hp.ne S.hg hn (by omega) (h0.trans (eq'.trans hy.symm))
    exact Path.fork S.hg hp (gq.path k) (h0.trans eq.symm) ne hn (by omega) (by omega) (hy.trans eq'.symm)
  subst j
  have N : n=10 := by omega
  subst n
  exact noTheta S H hp (ga.path 10) (ga.flip.path 10) h0 h0 hy hy
    (hp1 ▸ h1) (hp1 ▸ h9) (ga.inj.ne (by decide : (1:Fin 20)≠19))

lemma leftBand (ga : Good G a) (gc : Good G c) (N : Near G a c)
    {j : Fin 20} (hj : j.val ≤ 7) : c j ∉ Set.range a := by
  obtain ⟨u,v,d,hd,P,h1,h9,g1,_⟩ := N
  by_cases z : j=0
  · rw [z];exact exterior S H ga P (by omega) h1 h9
  have Q := gc.span 0 (show 0 < j.val by omega)
  rw [zero_add,Fin.cast_val_eq_self,zero_add] at Q
  exact exterior S H ga (P.append Q g1) (by omega) h1 h9

lemma band (ga : Good G a) (gc : Good G c) (N : Near G a c)
    (j : Fin 20) (e : c j ∈ Set.range a) : 8 ≤ j.val ∧ j.val ≤ 12 := by
  have lo : 8 ≤ j.val := by by_contra! h;exact leftBand S H ga gc N (by omega) e
  refine ⟨lo,?_⟩
  by_contra! h
  have N' : Near G a (flip c) := by
    obtain ⟨u,v,d,hd,P,h1,h9,g1,g9⟩ := N
    exact ⟨_,_,_,hd,P,h1,h9,g9,g1⟩
  apply leftBand S H ga gc.flip N' (j := -j)
    ((by decide : ∀ j : Fin 20, 12 < j.val → (-j).val≤7) j h)
  simpa [flip] using e

lemma avoid (h : Hub G a b r) (hr : 5≤r) (hr' : r≤6) (gc : Good G c)
    {i : Fin 20} (hi : i.val≤r)
    (N : Near G (atIndex a i) c) (N' : Near G (atIndex b i) c) :
    Disjoint (Set.range a) (Set.range c) ∨ Disjoint (Set.range b) (Set.range c) := by
  have sep (k : Fin 20) (hk : k.val≤r) : a k ∉ Set.range c := by
    intro he
    have J := (band S H gc (h.ga.atIndex i) N.symm (k-i) (by simpa [atIndex] using he)).1
    have K := (band S H gc (h.ga.atIndex i) N.symm (k-i) (by simpa [atIndex] using he)).2
    exact (by decide : ∀ i k : Fin 20, i.val≤6 → k.val≤6 →
      8≤(k-i).val → (k-i).val≤12 → False) i k (by omega) (by omega) J K
  by_contra! trouble
  obtain ⟨x,hx,j,rfl⟩ := Set.not_disjoint_iff.mp trouble.1
  obtain ⟨y,hy,k,rfl⟩ := Set.not_disjoint_iff.mp trouble.2
  have L := band S H (h.ga.atIndex i) gc N j (by rw [Any.rot_range];exact hx)
  have R := band S H (h.gb.atIndex i) gc N' k (by rw [Any.rot_range];exact hy)
  rcases le_total j.val k.val with hj|hk
  · exact bridge S.hg h hr hr' gc sep j.val k.val (by omega) hj (by omega)
      (by simpa using hx) (by simpa using hy)
  · have sep' (p : Fin 20) (hp : p.val≤r) : b p ∉ Set.range c := by
      have eq := h.common S.hg (by omega) p.val hp
      rw [Fin.cast_val_eq_self] at eq
      rw [← eq];exact sep p hp
    exact bridge S.hg h.symm hr hr' gc sep' k.val j.val (by omega) hk (by omega)
      (by simpa using hy) (by simpa using hx)

end Twenty.Ports.Run
end

section
/-!
# Distinct faces linked by a private edge are disjoint

Take a first contact off the antipode on one face, and orient each
face towards the contact along a shorter arc. Girth forces the two
arcs to have lengths nine and ten. The latter arc, its complement,
and the former arc preceded by the linking edge form a forbidden theta.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b : Ring V}

private lemma orient (ha : Good G a) (i : Fin 20) :
    ∃ c : Ring V, Good G c ∧ c 0=a 0 ∧
      (c 1=a 1 ∧ c 19=a 19 ∨ c 1=a 19 ∧ c 19=a 1) ∧
      ∃ n : ℕ, n ≤ 10 ∧ (i ≠ 10 → n < 10) ∧ c ↑n=a i := by
  by_cases h : i.val ≤ 10
  · exact ⟨_,ha,rfl,Or.inl ⟨rfl,rfl⟩,i.val,h,by omega,by simp⟩
  · refine ⟨_,ha.flip,rfl,Or.inr ⟨rfl,rfl⟩,(-i).val,?_,?_,by simp [flip]⟩
    · exact (by decide : ∀ i : Fin 20, ¬ i.val ≤ 10 → (-i).val ≤ 10) i h
    · exact (by decide : ∀ i : Fin 20, ¬ i.val ≤ 10 → i≠10 → (-i).val < 10) i h


variable [Fintype V] [DecidableRel G.Adj] (S : Setting G M) (H : Hits G M)
include S H

private lemma missShort (ha : Good G a) {q : ℕ → V} {n : ℕ}
    (hq : Path G q n) (h0 : q 0=a 0) (h1 : q 1≠a 1) (h19 : q 1≠a 19)
    (hn : 1 ≤ n) (hn' : n ≤ 10) (i : Fin 20) : a i ≠ q n := by
  obtain ⟨c,hc,hc0,ht,m,hm,_,e⟩ := orient ha i
  rw [← e]
  have s := hc0.trans h0.symm
  have d : c 1 ≠ q 1 := by
    rcases ht with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> exact Ne.symm (by assumption)
  by_cases z : m=0
  · rw [z,Nat.cast_zero,s]
    exact hq.ne S.hg hn (by omega)
  by_cases short : m+n<20
  · exact Path.fork S.hg (hc.path m) hq (by simpa using s)
      (by simpa using d) (by omega) hn short
  obtain rfl : m=10 := by omega
  obtain rfl : n=10 := by omega
  have d' : c 19 ≠ q 1 := by
    rcases ht with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> exact Ne.symm (by assumption)
  intro f
  exact noTheta S H (hc.path 10) (hc.flip.path 10) hq rfl s rfl f
    (hc.inj.ne (by decide)) d d'

private lemma nearEnd (ha : Good G a) (hb : Good G b)
    (link : G.Adj (a 0) (b 0))
    (a1 : b 0≠a 1) (a19 : b 0≠a 19) (b1 : a 0≠b 1) (b19 : a 0≠b 19)
    (i j : Fin 20) (hj : j≠10) : a i ≠ b j := by
  obtain ⟨c,hc,c0,ht,m,_,hs,e⟩ := orient hb j
  have sm := hs hj
  let q : ℕ → V := fun n => match n with
    | 0 => a 0
    | n+1 => c ↑n
  have path : Path G q (m+1) := by
    constructor
    · intro n hn
      cases n with
      | zero =>
        change G.Adj (a 0) (c 0)
        rwa [c0]
      | succ k => exact (hc.path m).step k (by omega)
    · intro n hn
      cases n with
      | zero =>
        change a 0 ≠ c 1
        rcases ht with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> assumption
      | succ k => exact (hc.path m).nb k (by omega)
  rw [← e]
  exact missShort S H ha path rfl ((show q 1=b 0 from c0).symm ▸ a1)
    ((show q 1=b 0 from c0).symm ▸ a19) (by omega) (by omega) i

theorem remote (ha : Good G a) (hb : Good G b) (link : G.Adj (a 0) (b 0))
    (a1 : b 0≠a 1) (a19 : b 0≠a 19) (b1 : a 0≠b 1) (b19 : a 0≠b 19) :
    Disjoint (Set.range a) (Set.range b) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,e⟩
  have T := nearEnd S H ha hb link a1 a19 b1 b19
  by_cases q : j≠10
  · exact T i j q e.symm
  by_cases r : i≠10
  · exact nearEnd S H hb ha link.symm b1 b19 a1 a19 j i r e
  push Not at q r
  subst i
  subst j
  have b9 : G.Adj (a 10) (b 9) := e ▸ (hb.step 9).symm
  have b11 : G.Adj (a 10) (b 11) := e ▸ hb.step 10
  have a9 : G.Adj (a 10) (a 9) := (ha.step 9).symm
  have a11 : G.Adj (a 10) (a 11) := ha.step 10
  rcases three S.hd a9 a11 b9 b11 (ha.inj.ne (by decide)) (T 9 9 (by decide))
      (T 11 9 (by decide)) with h|h|h
  · exact T 9 11 (by decide) h.symm
  · exact T 11 11 (by decide) h.symm
  · exact hb.inj.ne (by decide : (11:Fin 20) ≠ 9) h

end Twenty.Ports.Run
end

section
/-!
# A two-edge gap on one side of the four-face perimeter

Shifting the starting point back one step reduces the second arm to
the one-edge construction. The extra step is disjoint from its tail.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty
open Any
variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V} {x y z : ℕ}

def wing2 (c : Ring V) : Ring V := flip (atIndex c 18)
lemma Good.wing2 (h : Good G a) : Good G (Twenty.wing2 a) := (h.atIndex 18).flip
lemma wing2_eq (a : Ring V) (i : Fin 20) : wing2 a i = a (18-i) := by
  simp [wing2,atIndex,flip,sub_eq_neg_add]

lemma arm2 (hg : Girth G) (gb : Good G b) (h : Hub G (wing2 b) a y)
    (hx : 0<x) (hx' : x ≤ 8) (hy : 0<y) (hy' : y ≤ 9) :
    ∃ P : Route G, P.n=40-x-2*y ∧ P.v 0=b 0 ∧ P.last=b ↑x ∧ ¬P.sees P.last ∧
      ∀ t, P.sees t → (t=b 0 ∨ ∃ i : Fin 20, x < i.val ∧ b i=t) ∨ t ∈ Set.range a := by
  have e : wing (atIndex b 19) = wing2 b := by
    funext i
    simp only [wing,wing2,flip,atIndex,add_assoc]
    rfl
  obtain ⟨Q,hQ,hQ0,hQe,hQ',q⟩ := arm hg (gb.atIndex 19) (e.symm ▸ h)
    (show 0<x+1 by omega) (by omega) hy hy'
  have start : Q.v 0=b 19 := hQ0
  have dest : Q.last=b ↑x := by
    rw [hQe,atIndex,Nat.cast_succ,add_assoc]
    exact congrArg b (by change (x:Fin 20)+0=↑x;rw [add_zero])
  have side (v : V) (hv : Q.sees v) :
      (∃ i : Fin 20, x < i.val ∧ b i=v) ∨ v ∈ Set.range a := by
    rcases q v hv with (f|⟨j,hj,f⟩)|f
    · exact .inl ⟨19,by change x<19;omega,f.symm⟩
    · exact .inl ⟨j+19,by rw [Fin.val_add];change x<(j.val+19)%20;omega,f⟩
    exact .inr f
  have no : ¬ Q.sees (b 0) := by
    intro seen
    rcases side _ seen with ⟨i,hi,eq⟩|⟨j,eq⟩
    · have := gb.inj eq
      omega
    · have l := h.only hg hy hy' (show wing2 b 18=a j from eq.symm)
      change 18 ≤ y at l
      omega
  let U : Route G := {
    n := 1
    v := fun i => if i=0 then b 0 else b 19
    pos := le_rfl
    step := by
      intro i hi
      rw [show i=0 by omega]
      exact (gb.step 19).symm
    inj := by intro i j hi hj _;omega
  }
  have us (v : V) (hv : U.sees v) : v=b 0 := by
    obtain ⟨i,hi,rfl⟩ := hv
    change i<1 at hi
    rw [show i=0 by omega]
    rfl
  obtain ⟨P,hP,hP0,_,hPe,p⟩ := two_routes U Q (show U.last=Q.v 0 from start.symm)
    (by intro v hv;rw [us v hv];exact no)
  have endP := hPe.trans dest
  refine ⟨P,by rw [hP];change 1+Q.n=40-x-2*y;omega,hP0,endP,?_,?_⟩
  · intro hv
    rcases (p _).mp hv with u|u
    · have eq := gb.inj (endP.symm.trans (us _ u))
      have iv := congrArg Fin.val eq
      rw [Fin.val_natCast,Fin.val_zero] at iv
      omega
    · exact hQ' (hPe ▸ u)
  · intro v hv
    rcases (p _).mp hv with u|u
    · exact .inl (.inl (us _ u))
    rcases side _ u with w|w
    · exact .inl (.inr w)
    exact .inr w

theorem chain64two (hg : Girth G) (mid : Hub G b c x)
    (left : Hub G (wing b) a y) (right : Hub G (wing2 c) d z)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (sum : x+y+z=8)
    (ac : Disjoint (Set.range a) (Set.range c))
    (bd : Disjoint (Set.range b) (Set.range d))
    (ad : Disjoint (Set.range a) (Set.range d)) : cycleGraph 64 ⊑ G := by
  obtain ⟨P,hP,hP0,hPe,hP',p⟩ := arm hg mid.ga left hx (by omega) hy (by omega)
  obtain ⟨Q,hQ,hQ0,hQe,hQ',q⟩ := arm2 hg mid.gb right hx (by omega) hz (by omega)
  rw [show 64=P.n+Q.n by omega]
  apply P.parallel Q (hP0.trans (mid.h0.trans hQ0.symm))
    (hPe.trans (mid.he.trans hQe.symm)) hP' hQ' _ (by omega)
  intro v hv hv'
  rw [hP0]
  rcases p v hv with (u|⟨i,hi,ei⟩)|u
  · exact u
  · rcases q v hv' with (f|⟨j,_,ej⟩)|w
    · exact f.trans mid.h0.symm
    · exact (hi.not_ge (mid.only hg hx (by omega) (ei.trans ej.symm))).elim
    · exact (Set.disjoint_left.mp bd ⟨i,ei⟩ w).elim
  · rcases q v hv' with (f|⟨j,_,ej⟩)|w
    · exact f.trans mid.h0.symm
    · exact (Set.disjoint_left.mp ac u ⟨j,ej⟩).elim
    · exact (Set.disjoint_left.mp ad u w).elim

end Twenty
end

section
/-!
# Two choices at a partially shared nonmatching arc

Use the remaining freedom on both ends of the whole nonmatching run.
The two alternatives agree on that run and on its bounding matching
edges. The separation lemma ensures that one misses a nearby face.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b c d : Ring V} {r x y z : ℕ}

def Choice (G : SimpleGraph V) (t : Ring V) (n : ℕ) :=
  ∃ (a b : Ring V) (i : Fin 20) (r : ℕ), Hub G a b r ∧ 5≤r ∧ r≤6 ∧ i.val≤r ∧
    Hub G t (atIndex a i) n ∧ Hub G t (atIndex b i) n

variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M) (H : Hits G M)
include S H

theorem choose (P : Choice G b y) (gc : Good G c)
    (near : ∀ a, Hub G b a y → Near G a c) :
    ∃ a, Hub G b a y ∧ Disjoint (Set.range a) (Set.range c) := by
  obtain ⟨a,a',i,r,h,hr,hr',hi,l,l'⟩ := P
  rcases avoid S H h hr hr' gc hi (near _ l) (near _ l') with h|h
  · exact ⟨_,l,by rw [Any.rot_range];exact h⟩
  · exact ⟨_,l',by rw [Any.rot_range];exact h⟩

theorem opposite (mid : Hub G b c x) (l : Hub G (wing b) a y)
    (hx : 0<x) (hx' : x ≤ 9) (hy : 0<y) (hy' : y ≤ 9) :
    Disjoint (Set.range a) (Set.range c) := by
  obtain ⟨ha,ha1,ha19⟩ := l.external S.hg hy hy'
  have e : G.Adj (a 0) (c 0) := by rw [ha,← mid.h0];exact mid.ga.step 19
  have e1 : b 1=c 1 := mid.common S.hg hx' 1 hx
  apply remote S H l.gb mid.gb e
  · rw [← mid.h0];exact ha1
  · rw [← mid.h0];exact ha19
  · rw [ha,← e1];exact mid.ga.inj.ne (by decide)
  · rw [ha];exact mid.before

theorem narrow (mid : Hub G b c x) (ll : Choice G (wing b) y)
    (rr : Hub G (wing c) d z) (hx : 0<x) (hy : 0<y) (hz : 0<z) (sum : x+y+z=8) :
    cycleGraph 64 ⊑ G := by
  obtain ⟨hd,hd1,hd19⟩ := rr.external S.hg hz (by omega)
  have near (a) (l : Hub G (wing b) a y) : Near G a d := by
    obtain ⟨ha,ha1,ha19⟩ := l.external S.hg hy (by omega)
    have e : G.Adj (a 0) (b 0) := by rw [ha];exact mid.ga.step 19
    have f : G.Adj (b 0) (d 0) := by rw [mid.h0,hd];exact (mid.gb.step 19).symm
    have hn : a 0≠d 0 := by rw [ha,hd];exact mid.before
    exact ⟨_,_,_,by decide,(Span.one e).append (Span.one f) hn,
      ha1,ha19,by rw [mid.h0];exact hd1,by rw [mid.h0];exact hd19⟩
  obtain ⟨a,l,ad⟩ := choose S H ll rr.gb near
  exact chain64 S.hg mid l rr hx hy hz sum
    (opposite S H mid l hx (by omega) hy (by omega))
    (opposite S H mid.symm rr hx (by omega) hz (by omega)).symm ad

theorem wide (mid : Hub G b c x) (ll : Choice G (wing b) y)
    (rr : Choice G (wing2 c) z) (hx : 0<x) (hy : 0<y) (hz : 0<z) (sum : x+y+z=8) :
    cycleGraph 64 ⊑ G := by
  have cross (d) (q : Hub G (wing2 c) d z) :
      Span G (d 0) (c 19) (c 19) (b 0) 2 ∧ c 19≠d 1 ∧ c 19≠d 19 := by
    have hd : c 18=d 0 := q.h0
    have h1 : c 17=d 1 := q.common S.hg (by omega) 1 hz
    have p := (Span.one (mid.gb.step 18)).append (Span.one (mid.gb.step 19))
      (mid.gb.inj.ne (by decide))
    change Span G (c 18) (c 19) (c 19) (c 0) 2 at p
    rw [hd,← mid.h0] at p
    exact ⟨p,h1 ▸ mid.gb.inj.ne (by decide : (19:Fin 20)≠17),q.before⟩
  have close (d) (q : Hub G (wing2 c) d z) : Near G d b := by
    obtain ⟨p,h1,h9⟩ := cross d q
    have e : b 1=c 1 := mid.common S.hg (by omega) 1 hx
    exact ⟨_,_,2,by decide,p,h1,h9,by rw [e];exact mid.gb.inj.ne (by decide),mid.before.symm⟩
  obtain ⟨d,q,db⟩ := choose S H rr mid.ga close
  obtain ⟨p,h1,h9⟩ := cross d q
  have near (a) (l : Hub G (wing b) a y) : Near G a d := by
    obtain ⟨ha,ha1,ha19⟩ := l.external S.hg hy (by omega)
    have e : G.Adj (a 0) (b 0) := by rw [ha];exact mid.ga.step 19
    have hn : a 0≠c 19 := by rw [ha];exact mid.before
    exact ⟨_,_,3,by decide,(Span.one e).append (reverse p) hn,ha1,ha19,h1,h9⟩
  obtain ⟨a,l,ad⟩ := choose S H ll q.gb near
  exact chain64two S.hg mid l q hx hy hz sum
    (opposite S H mid l hx (by omega) hy (by omega)) db.symm ad

omit H in
theorem chooseFrom {i : Fin 20} (h : Hub G b (atIndex a i) y) (g : Gap M a r)
    (hr : 5≤r) (hr' : r≤6) (lo : 1 ≤ i.val) (hi : i.val+y<r) :
    Choice G b y := by
  have ga : Good G a := by
    have q := h.gb.atIndex (-i)
    rwa [show atIndex (atIndex a i) (-i)=a by funext j; simp [atIndex]] at q
  obtain ⟨f,p⟩ := full S ga g
  have E (k : Fin 20) (hk : k.val≤r) : a k=(f ∘ a) k := by
    simpa using p.common S.hg (by omega) k.val hk
  have pos : (19+i).val≤r := by
    have := (by decide : ∀ i : Fin 20, 1 ≤ i.val → (19+i).val=i.val-1) i lo
    omega
  have bound (t : ℕ) (ht : t+i.val≤r) : ((↑t:Fin 20)+i).val≤r := by
    rw [Fin.val_add, Fin.val_natCast,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨a,_,i,r,p,hr,hr',by omega,h,h.ga,p.gb.atIndex i,?_,?_,?_,?_⟩
  · exact h.h0.trans (E _ (by simp;omega))
  · exact h.he.trans (E _ (bound _ (by omega)))
  · exact fun e => h.before (e.trans (E _ pos).symm)
  · have eq : ((↑y:Fin 20)+1+i).val ≤ r := by
      rw [← Nat.cast_succ];exact bound _ (by omega)
    exact fun e => h.after (e.trans (E _ eq).symm)

end Twenty.Ports.Run
end

section
/-!
# Offsetting two nonmatching runs to make a choice of exits
-/
open SimpleGraph Function
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a b : Ring V} {r n : ℕ}
variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M)
include S

lemma gapMap (g : G ≃g G) (h : Gap M a r) : Gap M (g ∘ a) r :=
  ⟨h.lo,(match_map S g _).mpr h.first,
    fun i hi hi' => (match_map S g _).not.mpr (h.inside i hi hi'),
    (match_map S g _).mpr h.last⟩

theorem offset (ga : Good G a) (gb : Good G b) (n0 : 0<n)
    (fa : Free M a n) (fb : Free M b n)
    (left : ¬ (Mark M a 19 ↔ Mark M b 19))
    (right : ¬ (Mark M a ↑n ↔ Mark M b ↑n)) :
    ∃ g : G ≃g G, Hub G a (g ∘ b) n := by
  obtain ⟨g,eq⟩ := along S ga gb fa fb n0
  have e0 : a 0=g (b 0) := eq 0 (by omega)
  refine ⟨g,ga,gb.map g,e0,eq n le_rfl,?_,?_⟩
  · intro e
    apply left
    rw [← match_map S g (a:=b) 19]
    change (a 0=M (a 19)) ↔ (g (b 0)=M ((g ∘ b) 19))
    rw [e0,e]
  · intro e
    apply right
    rw [← match_map S g (a:=b) (↑n)]
    unfold Mark
    rw [e]
    exact by simp only [comp_apply,eq n le_rfl]

lemma offChoice (ga : Good G a) (gb : Good G b) (g : Gap M b r)
    (hr : 5≤r) (hr' : r≤6) (hn : 0<n) (fa : Free M a n)
    (i : ℕ) (hi : 1 ≤ i) (hi' : i+n < r)
    (left : ¬ (Mark M a 19 ↔ Mark M b (↑(i-1:ℕ))))
    (right : ¬ (Mark M a ↑n ↔ Mark M b (↑(i+n:ℕ)))) :
    Choice G a n := by
  have fb : Free M (atIndex b ↑i) n := by
    intro j hj
    rw [rotMark,← Nat.cast_add]
    exact g.inside _ (by omega) (by omega)
  have l : ¬ (Mark M a 19 ↔ Mark M (atIndex b ↑i) 19) := by
    have e : (19:Fin 20)+ ↑i = ↑(i-1:ℕ) := by
      rw [show i=(i-1)+1 by omega,Nat.cast_add,Nat.cast_one]
      rw [Nat.add_sub_cancel,show (19:Fin 20)= -1 by decide]
      abel
    rw [rotMark,e];exact left
  have rr : ¬ (Mark M a ↑n ↔ Mark M (atIndex b ↑i) ↑n) := by
    rw [rotMark,add_comm,← Nat.cast_add];exact right
  obtain ⟨f,hub⟩ := offset S ga (gb.atIndex _) hn fa fb l rr
  have v : (↑i:Fin 20).val=i := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  exact chooseFrom S (a:=f ∘ b) (i:=↑i) hub (gapMap S f g) hr hr' (by omega) (by omega)

theorem prefixChoice (h : Has G M r) (hr : 5≤r) (hr' : r≤6)
    (ga : Good G a) (hn : 0<n) (hn' : n+2 < r)
    (fa : Free M a n) (l : Mark M a 19) (q : ¬Mark M a ↑n) :
    Choice G a n := by
  obtain ⟨b,gb,g⟩ := h
  apply offChoice S ga gb g hr hr' hn fa (r-1-n) (by omega) (by omega)
  · exact fun e => g.inside _ (by omega) (by omega) (e.mp l)
  · intro e
    apply q
    apply e.mpr
    rw [Nat.sub_add_cancel (by omega : n≤r-1)]
    have eq : ((↑(r-1:ℕ)):Fin 20) = ↑r-1 := by
      apply eq_sub_iff_add_eq.mpr
      rw [← Nat.cast_succ,show (r-1).succ=r by omega]
    rw [eq]
    exact g.last

theorem suffixChoice (h : Has G M r) (hr : 5≤r) (hr' : r≤6)
    (ga : Good G a) (hn : 0<n) (hn' : n+2 < r)
    (fa : Free M a n) (l : ¬ Mark M a 19) (q : Mark M a ↑n) :
    Choice G a n := by
  obtain ⟨b,gb,g⟩ := h
  apply offChoice S ga gb g hr hr' hn fa 1 le_rfl (by omega)
  · exact fun e => l (e.mpr g.first)
  · exact fun e => g.inside _ (by omega) (by omega) (e.mp q)

end Twenty.Ports.Run
end

section
/-!
# Four local patterns for the independent action

Read M for a matching edge and N for another edge. The selected four
cycles have three common intervals with total length eight. The two
outside cycles use the choice-of-detours lemma whenever needed.
-/
open SimpleGraph
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a : Ring V}
variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M) (H : Hits G M)
include S H

/-- MNNNMNM. Overlap lengths 1, 2 and 5. -/
theorem threeOne (ga : Good G a)
    (m0 : Mark M a 0)
    (m1 : ¬ Mark M a 1)
    (m2 : ¬ Mark M a 2)
    (m3 : ¬ Mark M a 3)
    (m4 : Mark M a 4)
    (_m5 : ¬ Mark M a 5)
    (m6 : Mark M a 6)
    : cycleGraph 64 ⊑ G := by
  have hg : Has G M 5 := by
    refine ⟨a,ga,by decide,m0,?_,m4⟩
    intro i hi hj
    have : i ≤ 3 := by omega
    interval_cases i
    · exact m1
    · exact m2
    · exact m3
  let b := atIndex a 4
  have gb : Good G b := ga.atIndex _
  let c := atIndex a 6
  have gc : Good G c := ga.atIndex _
  obtain ⟨g,mid⟩ := edge S gb gc m4 m6
  have left : Choice G (wing b) 2 := by
    apply suffixChoice S hg (by decide) (by decide) mid.ga.wing (by decide) (by decide)
    · intro i hi
      interval_cases i
      · exact ((turnMark S b 19 0).not.mpr m2)
      · exact ((turnMark S b 19 1).not.mpr m1)
    · exact ((turnMark S b 19 19).not.mpr m3)
    · exact ((turnMark S b 19 2).mpr m0)
  have right : Gap M (wing (g ∘ c)) 5 := by
    refine ⟨by decide,((turnMark S (g ∘ c) 19 0).mpr ((match_map S g (a:=c) 18).mpr m4)),?_,((turnMark S (g ∘ c) 19 4).mpr ((match_map S g (a:=c) 14).mpr m0))⟩
    intro i hi hj
    have : i ≤ 3 := by omega
    interval_cases i
    · exact ((turnMark S (g ∘ c) 19 1).not.mpr ((match_map S g (a:=c) 17).not.mpr m3))
    · exact ((turnMark S (g ∘ c) 19 2).not.mpr ((match_map S g (a:=c) 16).not.mpr m2))
    · exact ((turnMark S (g ∘ c) 19 3).not.mpr ((match_map S g (a:=c) 15).not.mpr m1))
  obtain ⟨_,rightHub⟩ := full S mid.gb.wing right
  exact narrow S H mid left rightHub (by decide) (by decide) (by decide) (by decide)

/-- MNNNMNNNM. Overlap lengths 2, 1 and 5. -/
theorem threeThree (ga : Good G a)
    (m0 : Mark M a 0)
    (m1 : ¬ Mark M a 1)
    (m2 : ¬ Mark M a 2)
    (m3 : ¬ Mark M a 3)
    (m4 : Mark M a 4)
    (m5 : ¬ Mark M a 5)
    (m6 : ¬ Mark M a 6)
    (m7 : ¬ Mark M a 7)
    (m8 : Mark M a 8)
    : cycleGraph 64 ⊑ G := by
  have hg : Has G M 5 := by
    refine ⟨a,ga,by decide,m0,?_,m4⟩
    intro i hi hj
    have : i ≤ 3 := by omega
    interval_cases i
    · exact m1
    · exact m2
    · exact m3
  let b := atIndex a 5
  have gb : Good G b := ga.atIndex _
  let c := atIndex a 6
  have gc : Good G c := ga.atIndex _
  have fb : Free M b 2 := by
    intro i hi
    interval_cases i
    · exact m5
    · exact m6
  have fc : Free M c 2 := by
    intro i hi
    interval_cases i
    · exact m6
    · exact m7
  obtain ⟨g,mid⟩ := offset S gb gc (by decide) fb fc
    (fun e => m5 (e.mp m4)) (fun e => m7 (e.mpr m8))
  have left : Choice G (wing b) 1 := by
    apply prefixChoice S hg (by decide) (by decide) mid.ga.wing (by decide) (by decide)
    · intro i hi
      interval_cases i
      · exact ((turnMark S b 19 0).not.mpr m3)
    · exact ((turnMark S b 19 19).mpr m4)
    · exact ((turnMark S b 19 1).not.mpr m2)
  have right : Gap M (wing (g ∘ c)) 5 := by
    refine ⟨by decide,((turnMark S (g ∘ c) 19 0).mpr ((match_map S g (a:=c) 18).mpr m4)),?_,((turnMark S (g ∘ c) 19 4).mpr ((match_map S g (a:=c) 14).mpr m0))⟩
    intro i hi hj
    have : i ≤ 3 := by omega
    interval_cases i
    · exact ((turnMark S (g ∘ c) 19 1).not.mpr ((match_map S g (a:=c) 17).not.mpr m3))
    · exact ((turnMark S (g ∘ c) 19 2).not.mpr ((match_map S g (a:=c) 16).not.mpr m2))
    · exact ((turnMark S (g ∘ c) 19 3).not.mpr ((match_map S g (a:=c) 15).not.mpr m1))
  obtain ⟨_,rightHub⟩ := full S mid.gb.wing right
  exact narrow S H mid left rightHub (by decide) (by decide) (by decide) (by decide)

/-- MNNNNMNMNM. Overlap lengths 2, 3 and 3. -/
theorem fourOneOne (ga : Good G a)
    (m0 : Mark M a 0)
    (m1 : ¬ Mark M a 1)
    (m2 : ¬ Mark M a 2)
    (m3 : ¬ Mark M a 3)
    (m4 : ¬ Mark M a 4)
    (m5 : Mark M a 5)
    (_m6 : ¬ Mark M a 6)
    (m7 : Mark M a 7)
    (m8 : ¬ Mark M a 8)
    (m9 : Mark M a 9)
    : cycleGraph 64 ⊑ G := by
  have hg : Has G M 6 := by
    refine ⟨a,ga,by decide,m0,?_,m5⟩
    intro i hi hj
    have : i ≤ 4 := by omega
    interval_cases i
    · exact m1
    · exact m2
    · exact m3
    · exact m4
  let b := atIndex a 5
  have gb : Good G b := ga.atIndex _
  let c := flip (atIndex a 6)
  have gc : Good G c := (ga.atIndex 6).flip
  obtain ⟨g,mid⟩ := first S gb gc m5 ((turnMark S a 6 0).mpr m5) m7 ((turnMark S a 6 2).not.mpr m3)
  have left : Choice G (wing b) 3 := by
    apply suffixChoice S hg (by decide) (by decide) mid.ga.wing (by decide) (by decide)
    · intro i hi
      interval_cases i
      · exact ((turnMark S b 19 0).not.mpr m3)
      · exact ((turnMark S b 19 1).not.mpr m2)
      · exact ((turnMark S b 19 2).not.mpr m1)
    · exact ((turnMark S b 19 19).not.mpr m4)
    · exact ((turnMark S b 19 3).mpr m0)
  have right : Gap M (wing (g ∘ c)) 3 := by
    refine ⟨by decide,((turnMark S (g ∘ c) 19 0).mpr ((match_map S g (a:=c) 18).mpr ((turnMark S a 6 18).mpr m7))),?_,((turnMark S (g ∘ c) 19 2).mpr ((match_map S g (a:=c) 16).mpr ((turnMark S a 6 16).mpr m9)))⟩
    intro i hi hj
    have : i ≤ 1 := by omega
    interval_cases i
    · exact ((turnMark S (g ∘ c) 19 1).not.mpr ((match_map S g (a:=c) 17).not.mpr ((turnMark S a 6 17).not.mpr m8)))
  obtain ⟨_,rightHub⟩ := full S mid.gb.wing right
  exact narrow S H mid left rightHub (by decide) (by decide) (by decide) (by decide)

/-- MNNNNMNNNNM. Overlap lengths 3, 2 and 3. -/
theorem fourFour (ga : Good G a)
    (m0 : Mark M a 0)
    (m1 : ¬ Mark M a 1)
    (m2 : ¬ Mark M a 2)
    (m3 : ¬ Mark M a 3)
    (m4 : ¬ Mark M a 4)
    (m5 : Mark M a 5)
    (m6 : ¬ Mark M a 6)
    (m7 : ¬ Mark M a 7)
    (m8 : ¬ Mark M a 8)
    (m9 : ¬ Mark M a 9)
    (m10 : Mark M a 10)
    : cycleGraph 64 ⊑ G := by
  have hg : Has G M 6 := by
    refine ⟨a,ga,by decide,m0,?_,m5⟩
    intro i hi hj
    have : i ≤ 4 := by omega
    interval_cases i
    · exact m1
    · exact m2
    · exact m3
    · exact m4
  let b := atIndex a 6
  have gb : Good G b := ga.atIndex _
  let c := atIndex a 7
  have gc : Good G c := ga.atIndex _
  have fb : Free M b 3 := by
    intro i hi
    interval_cases i
    · exact m6
    · exact m7
    · exact m8
  have fc : Free M c 3 := by
    intro i hi
    interval_cases i
    · exact m7
    · exact m8
    · exact m9
  obtain ⟨g,mid⟩ := offset S gb gc (by decide) fb fc
    (fun e => m6 (e.mp m5)) (fun e => m9 (e.mpr m10))
  have left : Choice G (wing b) 2 := by
    apply prefixChoice S hg (by decide) (by decide) mid.ga.wing (by decide) (by decide)
    · intro i hi
      interval_cases i
      · exact ((turnMark S b 19 0).not.mpr m4)
      · exact ((turnMark S b 19 1).not.mpr m3)
    · exact ((turnMark S b 19 19).mpr m5)
    · exact ((turnMark S b 19 2).not.mpr m2)
  have right : Choice G (wing2 (g ∘ c)) 3 := by
    apply prefixChoice S hg (by decide) (by decide) mid.gb.wing2 (by decide) (by decide)
    · intro i hi
      interval_cases i
      · exact ((turnMark S (g ∘ c) 18 0).not.mpr ((match_map S g (a:=c) 17).not.mpr m4))
      · exact ((turnMark S (g ∘ c) 18 1).not.mpr ((match_map S g (a:=c) 16).not.mpr m3))
      · exact ((turnMark S (g ∘ c) 18 2).not.mpr ((match_map S g (a:=c) 15).not.mpr m2))
    · exact ((turnMark S (g ∘ c) 18 19).mpr ((match_map S g (a:=c) 18).mpr m5))
    · exact ((turnMark S (g ∘ c) 18 3).not.mpr ((match_map S g (a:=c) 14).not.mpr m1))
  exact wide S H mid left right (by decide) (by decide) (by decide) (by decide)

end Twenty.Ports.Run
end

section
/-!
# Nonalternating cycles in the independent action force a 64-cycle

Starting with a three-edge run, the next run has one or three edges.
Both patterns give 64. A four-edge run must be followed by a single
nonmatching edge and then a new four-edge run. Repeating this advance
by seven three times shifts the first matching edge by one, impossible.
-/
open SimpleGraph
open Fin.NatCast
namespace Twenty.Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable {a : Ring V}
variable [Fintype V] [DecidableRel G.Adj]
variable (S : Setting G M) (H : Hits G M)
include S H

theorem threeRun (h : Has G M 5) : cycleGraph 64 ⊑ G := by
  obtain ⟨a,ga,p⟩ := h
  have m0 := p.first
  have m1 := p.inside 1 (by decide) (by decide)
  have m2 := p.inside 2 (by decide) (by decide)
  have m3 := p.inside 3 (by decide) (by decide)
  have m4 := p.last
  rcases possibilities S H (ga.atIndex 4) m4 with q|q|q
  · exact threeOne S H ga m0 m1 m2 m3 m4 (q.inside 1 (by decide) (by decide)) q.last
  · exact threeThree S H ga m0 m1 m2 m3 m4 (q.inside 1 (by decide) (by decide))
      (q.inside 2 (by decide) (by decide)) (q.inside 3 (by decide) (by decide)) q.last
  · exact (separate S ⟨_,ga,p⟩ ⟨_,ga.atIndex _,q⟩).elim

theorem repeatSeven (no : ¬cycleGraph 64 ⊑ G) (ga : Good G a) (p : Gap M a 6) :
    Gap M (atIndex a 7) 6 := by
  have m0 := p.first
  have m1 := p.inside 1 (by decide) (by decide)
  have m2 := p.inside 2 (by decide) (by decide)
  have m3 := p.inside 3 (by decide) (by decide)
  have m4 := p.inside 4 (by decide) (by decide)
  have m5 := p.last
  rcases possibilities S H (ga.atIndex 5) m5 with q|q|q
  · rcases possibilities S H (ga.atIndex 7) q.last with t|t|t
    · exact (no (fourOneOne S H ga m0 m1 m2 m3 m4 m5
        (q.inside 1 (by decide) (by decide)) q.last (t.inside 1 (by decide) (by decide)) t.last)).elim
    · exact (no (threeRun S H ⟨_,ga.atIndex 7,t⟩)).elim
    · exact t
  · exact (no (threeRun S H ⟨_,ga.atIndex 5,q⟩)).elim
  · exact (no (fourFour S H ga m0 m1 m2 m3 m4 m5
      (q.inside 1 (by decide) (by decide)) (q.inside 2 (by decide) (by decide))
      (q.inside 3 (by decide) (by decide)) (q.inside 4 (by decide) (by decide)) q.last)).elim

theorem fourRun (h : Has G M 6) : cycleGraph 64 ⊑ G := by
  obtain ⟨a,ga,p⟩ := h
  by_contra no
  have q := repeatSeven S H no ga p
  have t := repeatSeven S H no (ga.atIndex 7) q
  have u := repeatSeven S H no ((ga.atIndex 7).atIndex 7) t
  exact next_not S ga p.first u.first

theorem alternating (no : ¬cycleGraph 64 ⊑ G) (a : Ring V) (ga : Good G a) (i : Fin 20) :
    a (i+1)=M (a i) ↔ a (i+2) ≠ M (a (i+1)) := by
  have shift (j : Fin 20) (h : Mark M a j) : Mark M a (j+1+1) := by
    have m : Mark M (atIndex a j) 0 := (rotMark M a j 0).mpr (by simpa)
    rcases possibilities S H (ga.atIndex j) m with p|p|p
    · have q := (rotMark M a j _).mp p.last
      rwa [show j+1+1 = (↑(3:ℕ):Fin 20)-1+j by
        rw [show (↑(3:ℕ):Fin 20)-1=1+1 by decide];abel]
    · exact (no (threeRun S H ⟨_,ga.atIndex _,p⟩)).elim
    · exact (no (fourRun S H ⟨_,ga.atIndex _,p⟩)).elim
  obtain ⟨j,hj⟩ := H a ga
  have go (n : ℕ) : Mark M a (j+↑n) ∨ Mark M a (j+↑n+1) := by
    induction n with
    | zero => exact Or.inl (by simpa using hj)
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      rcases ih with h|h
      · exact Or.inr (shift _ h)
      · exact Or.inl h
  have t : Mark M a i ∨ Mark M a (i+1) := by simpa using go (i-j).val
  rw [show i+2=i+1+1 by rw [show (2:Fin 20)=1+1 by decide,add_assoc]]
  exact ⟨next_not S ga,fun h => t.resolve_right h⟩

end Twenty.Ports.Run
end

open SimpleGraph
namespace Twenty

theorem independent_hits {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {M : V → V} (S : Ports.Action G M) (I : Ports.Independent G M)
    (h : Ports.Run.Hits G M) (h23 : ¬cycleGraph 23 ⊑ G) (h27 : ¬cycleGraph 27 ⊑ G)
    (C : (cycleGraph 20).Copy G) :
    cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G ∨ cycleGraph 128 ⊑ G := by
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact Or.inl h32
  by_cases h64 : cycleGraph 64 ⊑ G
  · exact Or.inr (.inl h64)
  have alt : Twin.Alternates G M := Ports.Run.alternating ⟨S,I,h32⟩ h h64
  exact Twin.independent_alternating S I alt ⟨h23,h27⟩ (goodCopy C)

end Twenty
#print axioms Twenty.independent_hits
