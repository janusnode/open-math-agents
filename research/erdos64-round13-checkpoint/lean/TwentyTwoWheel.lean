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
# A partition into shortest 22-cycles

This is the length-22 fragment of the janusnode partition argument.
Only the chart with transition period four and successive distances
1, 1, 2 and 3 is needed here. The underlying path construction credits
the earlier 14-cycle work below.
-/


/- Periodic turns in even polygons. All certificates for bounded chains
are evaluated by the kernel. The bit at j records the existence of a
route with j vertices in the polygons after the first polygon. -/
namespace Wheel22

structure Chart (h : ℕ) where
  p : ℕ
  step : ℕ → ℕ
  bonus : ℕ → ℕ
  cut : ℕ
  start : ℕ
  width : ℕ
  back : ℕ → ℕ
  ok : ℕ → ℕ → Bool

variable {h : ℕ}

def dist (h d : ℕ) := min d (2*h-d)

namespace Chart
variable (c : Chart h)

def prev (i : ℕ) := (i+c.p-1)%c.p

def base (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => base (c.prev i) n + (c.step i+1)

def bits (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let b := bits (c.prev i) n
    (b <<< (c.step i+1)) ||| (b <<< (2*h+1-c.step i))

def closed (i n d : ℕ) :=
  let b := c.bits i n
  (b <<< (d+1)) ||| (if d=0 then 0 else b <<< (2*h+1-d))

def win (i n d : ℕ) : Bool :=
  let b := c.closed i n d
  b.testBit 16 || b.testBit 32 || b.testBit 64 || b.testBit 128 || b.testBit 256 ||
    b.testBit 512 || b.testBit 1024

structure Valid : Prop where
  girth : 5 ≤ h
  period : 0 < c.p
  angle : ∀ i : Fin c.p, 0 < c.step i ∧ 3*c.step i ≤ 2*h
  slack : ∀ i : Fin c.p, 3*c.step i + 1 + c.bonus i ≤ 2*h + c.bonus (c.prev i)
  size : ∀ i : Fin c.p, c.start+h+1+c.bonus i ≤ 2*c.width
  entry : 4 ≤ c.start
  room : h ≤ c.width
  span : ∀ i : Fin c.p, c.start % 2 = c.base i c.cut % 2 ∧
    ∀ j : Fin (c.width+1), (c.bits i c.cut).testBit (c.start+2*j.val)
  early : ∀ i : Fin c.p, ∀ n : Fin c.cut, 0 < n.val → ∀ d : Fin (h+1),
    2*h ≤ c.base i n + (d.val+1) → (c.base i n + (d.val+1))%2 = 0 →
    c.win i n d ∨ (n.val = c.back i ∧ c.ok i d)
  fork : ∀ i : Fin c.p, ∀ a : Fin (2*h), c.ok i (dist h a) →
    ∀ b : Fin (2*h), c.ok i (dist h b) →
    dist h (2*c.step i) + dist h ((a.val+2*h-b.val)%(2*h)) + 2 < 2*h

lemma previous (v : c.Valid) (m : ℕ) :
    c.prev ((m+1)%c.p) = m%c.p := by
  have pp := v.period
  unfold prev
  rw [Nat.add_sub_assoc (by omega),Nat.mod_add_mod,
    Nat.add_assoc m 1 (c.p-1),show 1+(c.p-1)=c.p by omega,Nat.add_mod_right]

lemma zero_bit {j : ℕ} (b : (1:ℕ).testBit j) : j = 0 := by
  by_contra ne
  have hi := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ j by omega)
  rw [Nat.testBit_eq_false_of_lt (by omega : 1 < 2^j)] at b
  contradiction

lemma low (v : c.Valid) {i : ℕ} (hi : i < c.p) (n : ℕ) :
    (c.bits i n).testBit (c.base i n) ∧ n*2 ≤ c.base i n := by
  induction n generalizing i with
  | zero => exact ⟨by rw [bits,base]; decide,by simp [base]⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (Nat.mod_lt (i+c.p-1) v.period)
    have ht : 0 < c.step i := (v.angle ⟨i,hi⟩).1
    change (c.bits (c.prev i) n).testBit (c.base (c.prev i) n) = true at a
    change n*2 ≤ c.base (c.prev i) n at b
    rw [base,bits]
    refine ⟨?_,by omega⟩
    rw [Nat.testBit_or,Bool.or_eq_true]
    left
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel]
    exact ⟨by omega,a⟩

lemma interval (v : c.Valid) {i n : ℕ} (hi : i < c.p) (big : c.cut ≤ n) :
    ∃ a b : ℕ, 4 ≤ a ∧ a%2 = c.base i n%2 ∧ a+h+1+c.bonus i ≤ 2*b ∧ h ≤ b ∧
      ∀ j ≤ b, (c.bits i n).testBit (a+2*j) := by
  induction n, big using Nat.le_induction generalizing i with
  | base =>
    obtain ⟨par,all⟩ := v.span ⟨i,hi⟩
    exact ⟨_,_,v.entry,par,v.size ⟨i,hi⟩,v.room,fun j hj => all ⟨j,by omega⟩⟩
  | succ n _ ih =>
    obtain ⟨a,b,amin,par,room,wide,all⟩ := ih (i:=c.prev i) (Nat.mod_lt _ v.period)
    have ang : 3*c.step i ≤ 2*h := (v.angle ⟨i,hi⟩).2
    have slack : 3*c.step i + 1 + c.bonus i ≤ 2*h + c.bonus (c.prev i) := v.slack ⟨i,hi⟩
    refine ⟨a+(c.step i+1),b+(h-c.step i),by omega,?_,by omega,by omega,?_⟩
    · rw [base]; omega
    intro j hj
    rw [bits,Nat.testBit_or,Bool.or_eq_true]
    by_cases left : j ≤ b
    · left
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        show a+(c.step i+1)+2*j-(c.step i+1)=a+2*j by omega]
      exact ⟨by omega,all j left⟩
    right
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      show a+(c.step i+1)+2*j-(2*h+1-c.step i)=a+2*(j-(h-c.step i)) by omega]
    exact ⟨by omega,all _ (by omega)⟩

lemma win_pow {i n d : ℕ} (w : c.win i n d) :
    ∃ e : ℕ, 2 ≤ e ∧ (c.closed i n d).testBit (2^e) := by
  simp only [win,Bool.or_eq_true] at w
  rcases w with ((((((z|z)|z)|z)|z)|z)|z)
  · exact ⟨4,by decide,z⟩
  · exact ⟨5,by decide,z⟩
  · exact ⟨6,by decide,z⟩
  · exact ⟨7,by decide,z⟩
  · exact ⟨8,by decide,z⟩
  · exact ⟨9,by decide,z⟩
  · exact ⟨10,by decide,z⟩

lemma choose (v : c.Valid) {i n d : ℕ} (hi : i < c.p) (hn : 0 < n) (hd : d ≤ h)
    (lo : 2*h ≤ c.base i n + (d+1)) (par : (c.base i n + (d+1))%2=0) :
    (∃ e : ℕ, 2 ≤ e ∧ (c.closed i n d).testBit (2^e)) ∨ (n=c.back i ∧ c.ok i d) := by
  by_cases small : n < c.cut
  · exact (v.early ⟨i,hi⟩ ⟨n,small⟩ hn ⟨d,by omega⟩ lo par).imp_left (c.win_pow)
  left
  obtain ⟨a,b,amin,eq,room,_,all⟩ := c.interval v hi (le_of_not_gt small)
  let u := a+(d+1)
  have ueven : u%2=0 := by unfold u; omega
  have ularge : 4 ≤ u := by unfold u; omega
  obtain ⟨e,pe,qe⟩ := exists_nat_pow_near (by omega : 1 ≤ u) (by decide : 1 < (2:ℕ))
  rw [pow_succ] at qe
  have el : 1 ≤ e := by
    by_contra! hh
    rw [show e=0 by omega,pow_zero] at qe
    omega
  let j := 2^e-u/2
  have hj : j ≤ b := by unfold j u at *; omega
  refine ⟨e+1,by omega,?_⟩
  rw [closed,Nat.testBit_or,Bool.or_eq_true]
  left
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,pow_succ,
    show 2^e*2-(d+1)=a+2*j by unfold j u at *; omega]
  exact ⟨by unfold u at *; omega,all j hj⟩

end Chart
end Wheel22

/- Vertex-counted paths on a chain of disjoint even polygons. The segment
operations build on the 14-cycle chain proof by @qtyan0721, PR 260883
at cdbb89c1fa87dd9cd1783c502385d53302fe5869 (Apache 2.0). -/
namespace Wheel22
open SimpleGraph Function Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {h : ℕ} [NeZero (2*h)]

abbrev Tile (G : SimpleGraph V) (h : ℕ) := (cycleGraph (2*h)).Copy G

def Near (i j : Fin (2*h)) (d : ℕ) : Prop := i + (d : Fin (2*h)) = j ∨ i - (d : Fin (2*h)) = j

lemma reflect (d : ℕ) (le : d ≤ 2*h) :
    ((2*h-d : ℕ) : Fin (2*h)) = -(d : Fin (2*h)) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_add,Nat.sub_add_cancel le,Fin.natCast_self]

lemma steer (i j : Fin (2*h)) (d : ℕ) (small : d ≤ 2*h) (hd : i + (d : Fin (2*h)) = j) :
    Near i j (dist h d) := by
  unfold dist
  rcases le_total d (2*h-d) with le|le
  · rw [min_eq_left le]
    exact Or.inl hd
  rw [min_eq_right le]
  exact Or.inr (by rw [reflect d small,sub_neg_eq_add,hd])

lemma approach (i j : Fin (2*h)) :
    Near i j (dist h (j-i).val) :=
  steer i j _ (j-i).isLt.le (by simp)

omit [NeZero (2*h)] in
lemma half (d : ℕ) : dist h d ≤ h := by unfold dist; omega

lemma adj {n : ℕ} [NeZero n] (large : 2 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ i-j=1 ∨ j-i=1 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le large
  rw [add_comm] at hk
  subst n
  exact cycleGraph_adj

section Segments

/- A segment is counted by vertices. The ambient set is just an upper bound on
its support, so it can be enlarged without changing the endpoints. -/
variable {Segment : Set V → V → V → ℕ → Prop}
  (spec : ∀ (S : Set V) (x y : V) (n : ℕ), Segment S x y n ↔
    0 < n ∧ ∃ f : ℕ → V, f 0 = x ∧ f (n-1) = y ∧
      (∀ i, i < n → f i ∈ S) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j) ∧
      ∀ i, i+1 < n → G.Adj (f i) (f (i+1)))

include spec

variable {S T : Set V} {x y z w : V} {m n : ℕ}

lemma joinSegments (p : Segment S x y m) (q : Segment T z w n)
    (hd : Disjoint S T) (e : G.Adj y z) :
    Segment (S ∪ T) x w (m+n) := by
  obtain ⟨hm, f, hx, hy, hf, fi, fa⟩ := (spec _ _ _ _).mp p
  obtain ⟨hn, g, hz, hw, hg, gi, ga⟩ := (spec _ _ _ _).mp q
  apply (spec _ _ _ _).mpr
  refine ⟨by omega, fun i => if i < m then f i else g (i-m), ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hm] using hx
  · simpa [show ¬ m+n-1 < m by omega, show m+n-1-m = n-1 by omega] using hw
  · intro i hi
    dsimp only
    split
    · exact Or.inl (hf _ ‹_›)
    · exact Or.inr (hg _ (by omega))
  · intro i j hi hj he
    have sep := Set.disjoint_left.mp hd
    dsimp only at he
    split at he <;> split at he
    · exact fi _ _ (by omega) (by omega) he
    · exact (sep (hf i (by omega)) (he.symm ▸ hg (j-m) (by omega))).elim
    · exact (sep (hf j (by omega)) (he ▸ hg (i-m) (by omega))).elim
    · have := gi _ _ (by omega) (by omega) he
      omega
  · intro i hi
    dsimp only
    split <;> split
    · exact fa _ (by omega)
    · rw [show i=m-1 by omega, show m-1+1-m=0 by omega, hy, hz]
      exact e
    · omega
    · rw [show i+1-m=i-m+1 by omega]
      exact ga _ (by omega)

lemma finishSegment (p : Segment S x y n) (hn : 3 ≤ n) (e : G.Adj y x) :
    ∃ c : (cycleGraph n).Copy G, x ∈ Set.range c ∧ y ∈ Set.range c := by
  obtain ⟨_, f, hx, hy, _, fi, fa⟩ := (spec _ _ _ _).mp p
  have : NeZero n := ⟨by omega⟩
  have step (a b : Fin n) (h : (b-a).val = 1) : G.Adj (f a.val) (f b.val) := by
    have he : b = a + (⟨1, by omega⟩ : Fin n) := eq_add_of_sub_eq' (show b-a = (⟨1, by omega⟩ : Fin n) from Fin.ext h)
    rw [he, Fin.val_add]
    change G.Adj _ (f ((a.val + 1) % n))
    by_cases lt : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt lt]
      exact fa _ lt
    · rw [show a.val + 1 = n by omega, Nat.mod_self, show a.val = n-1 by omega, hy, hx]
      exact e
  refine ⟨⟨⟨fun i => f i.val, ?_⟩, ?_⟩, ⟨⟨0, by omega⟩, hx⟩, ⟨⟨n-1, by omega⟩, hy⟩⟩
  · intro a b hab
    exact (cycleGraph_adj'.mp hab).elim (fun h => (step b a h).symm) (step a b)
  · exact fun a b h => Fin.ext (fi _ _ a.isLt b.isLt h)

/-- The two routes through a polygon between prescribed ports. -/
lemma forward (hh : 5 ≤ h) (c : (cycleGraph (2*h)).Copy G) (i : Fin (2*h)) (d : ℕ) (hd : d < 2*h) :
    Segment (Set.range c) (c i) (c (i+(d : Fin (2*h)))) (d+1) := by
  apply (spec _ _ _ _).mpr
  refine ⟨by omega, fun j => c (i+(j : Fin (2*h))), by simp, by simp, fun j _ => ⟨_, rfl⟩, ?_, ?_⟩
  · intro j k hj hk e
    have eq := congrArg Fin.val (add_left_cancel (c.injective e))
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : j < 2*h),
      Nat.mod_eq_of_lt (by omega : k < 2*h)] using eq
  · intro j hj
    apply c.toHom.map_adj
    rw [adj (by omega)]
    right
    push_cast
    rw [← add_assoc, add_sub_cancel_left]

lemma backward (hh : 5 ≤ h) (c : (cycleGraph (2*h)).Copy G) (i : Fin (2*h)) (d : ℕ) (hd : d < 2*h) :
    Segment (Set.range c) (c i) (c (i-(d : Fin (2*h)))) (d+1) := by
  apply (spec _ _ _ _).mpr
  refine ⟨by omega, fun j => c (i-(j : Fin (2*h))), by simp, by simp, fun j _ => ⟨_, rfl⟩, ?_, ?_⟩
  · intro j k hj hk e
    have eq := congrArg Fin.val (sub_right_inj.mp (c.injective e))
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : j < 2*h),
      Nat.mod_eq_of_lt (by omega : k < 2*h)] using eq
  · intro j hj
    apply c.toHom.map_adj
    rw [adj (by omega)]
    left
    push_cast
    rw [← sub_sub, sub_sub_cancel]


lemma segments (hh : 5 ≤ h) (c : Tile G h) {i j : Fin (2*h)} {d : ℕ}
    (hd : d ≤ h) (a : Near i j d) :
    Segment (Set.range c) (c i) (c j) (d+1) ∧
    (0 < d → Segment (Set.range c) (c i) (c j) (2*h+1-d)) := by
  rcases a with rfl|rfl
  · refine ⟨forward spec hh c i d (by omega),fun pos => ?_⟩
    rw [show 2*h+1-d = 2*h-d+1 by omega]
    simpa only [reflect (h:=h) d (by omega),sub_neg_eq_add] using backward spec hh c i (2*h-d) (by omega)
  · refine ⟨backward spec hh c i d (by omega),fun pos => ?_⟩
    rw [show 2*h+1-d = 2*h-d+1 by omega]
    simpa only [reflect (h:=h) d (by omega),← sub_eq_add_neg] using forward spec hh c i (2*h-d) (by omega)

lemma leave [Fintype V] [DecidableRel G.Adj] (hh : 5 ≤ h) (c : Tile G h)
    (deg : ∀ x, 3 ≤ G.degree x)
    (g : ∀ j, 3 ≤ j → j < 2*h → ¬ cycleGraph j ⊑ G)
    (i : Fin (2*h)) : ∃ y, G.Adj (c i) y ∧ y ∉ Set.range c := by
  classical
  have lt : ({c (i-1), c (i+1)} : Finset V).card < (G.neighborFinset (c i)).card := by
    rw [card_neighborFinset_eq_degree]
    exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp; exact deg _)
  obtain ⟨y,hy,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have a := (G.mem_neighborFinset _ _).mp hy
  refine ⟨y, a, ?_⟩
  rintro ⟨j,rfl⟩
  have hd := half (h:=h) (j-i).val
  have e := approach i j
  have lo : 2 ≤ dist h (j-i).val := by
    generalize dist h (j-i).val = d at *
    by_contra! small
    apply hout
    rw [Finset.mem_insert,Finset.mem_singleton]
    rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
    · have he : i=j := by simpa [Near] using e
      exact (a.ne (congrArg c he)).elim
    · rcases e with e|e
      · exact Or.inr (congrArg c (by simpa using e.symm))
      · exact Or.inl (congrArg c (by simpa using e.symm))
  have p := (segments spec hh c hd e).1
  exact g _ (by omega) (by omega) ⟨(finishSegment spec p (by omega) a.symm).choose⟩

end Segments
end Wheel22

open SimpleGraph Function Fin.NatCast
namespace Wheel22
variable {V : Type} {G : SimpleGraph V} {h : ℕ} [NeZero (2*h)]
variable (W : Chart h)
def sign (i : Fin (2*h)) (r : ℕ) : Prop := i = (r : Fin (2*h)) ∨ i = -(r : Fin (2*h))

/-- A chain of m edges connecting m+1 disjoint chosen polygons.
The sign of the final turn is still free. -/
structure Prefix (C : ℕ → Tile G h) (I : ℕ → Fin (2*h)) (m : ℕ) : Prop where
  dir : ∀ n, sign (I n) (W.step (n%W.p))
  adj : ∀ n, n < m → G.Adj (C n (I n)) (C (n+1) 0)
  sep : ∀ i j, i < j → j ≤ m → Disjoint (Set.range (C i)) (Set.range (C j))

variable {W} in
lemma Prefix.size [Fintype V] {C : ℕ → Tile G h} {I : ℕ → Fin (2*h)} {m : ℕ}
    (T : Prefix W C I m) : m < Fintype.card V := by
  let f : Fin (m+1) → V := fun i => C i 0
  have hi : Injective f := by
    intro i j h
    rcases lt_trichotomy i.val j.val with a|a|a
    · exact (Set.disjoint_left.mp (T.sep _ _ a (by omega)) ⟨0,rfl⟩ ⟨0,h.symm⟩).elim
    · exact Fin.ext a
    · exact (Set.disjoint_left.mp (T.sep _ _ a (by omega)) ⟨0,rfl⟩ ⟨0,h⟩).elim
  have := Fintype.card_le_of_injective f hi
  simpa using this

lemma maximal [Fintype V] (F : Set (Tile G h)) (C₀ : Tile G h) (hc : C₀ ∈ F) :
    ∃ (m : ℕ) (C : ℕ → Tile G h) (I : ℕ → Fin (2*h)), Prefix W C I m ∧ (∀ j, C j ∈ F) ∧
      ∀ (D : ℕ → Tile G h) (J : ℕ → Fin (2*h)), Prefix W D J (m+1) → (∀ j, D j ∈ F) → False := by
  classical
  let A (m : ℕ) := ∃ (C : ℕ → Tile G h) (I : ℕ → Fin (2*h)), Prefix W C I m ∧ ∀ j, C j ∈ F
  have init : A 0 := by
    refine ⟨fun _ => C₀,fun n => ((W.step (n%W.p) : ℕ) : Fin (2*h)),⟨fun _ => Or.inl rfl,?_,?_⟩,fun _ => hc⟩
    · intro n h; omega
    · intro i j h l; omega
  let m := Nat.findGreatest A (Fintype.card V)
  have best : A m := Nat.findGreatest_spec (Nat.zero_le _) init
  obtain ⟨C,I,T,h⟩ := best
  refine ⟨m,C,I,T,h,?_⟩
  intro D J U v
  have le : m+1 ≤ m := Nat.le_findGreatest U.size.le (show A (m+1) from ⟨D,J,U,v⟩)
  omega

variable {W} in
lemma return_to {F : Set (Tile G h)} (cover : ∀ y, ∃ D ∈ F, D 0 = y)
    (apart : ∀ A ∈ F, ∀ B ∈ F, ∀ y, y ∈ Set.range A → y ∈ Set.range B →
      Set.range A = Set.range B)
    {m : ℕ} {C : ℕ → Tile G h} {I : ℕ → Fin (2*h)} (T : Prefix W C I m) (tiles : ∀ i, C i ∈ F)
    (last : ∀ (D : ℕ → Tile G h) (J : ℕ → Fin (2*h)), Prefix W D J (m+1) → (∀ j, D j ∈ F) → False)
    {i : Fin (2*h)} (dir : sign i (W.step (m%W.p))) {y : V} (edge : G.Adj (C m i) y)
    (ext : y ∉ Set.range (C m)) :
    ∃ s, s < m ∧ y ∈ Set.range (C s) := by
  classical
  by_contra! missed
  obtain ⟨D,hD,rfl⟩ := cover y
  let C' (n : ℕ) := if n ≤ m then C n else D
  let I' (n : ℕ) := if n = m then i else I n
  refine last C' I' ⟨?_,?_,?_⟩ ?_
  · intro n
    unfold I'
    split
    · subst n; exact dir
    · exact T.dir _
  · intro n lt
    by_cases e : n=m
    · subst n; simpa [C',I'] using edge
    · simpa [C',I',show n ≤ m by omega,show n+1 ≤ m by omega,e] using T.adj n (by omega)
  · intro a b l h
    by_cases e : b ≤ m
    · simpa [C',show a ≤ m by omega,e] using T.sep a b l e
    simp only [C', if_pos (show a ≤ m by omega),if_neg e]
    apply Set.disjoint_left.mpr
    intro z h₁ h₂
    have hz : D 0 ∈ Set.range (C a) := by rw [apart _ (tiles a) _ hD z h₁ h₂]; exact ⟨0,rfl⟩
    by_cases am : a=m
    · subst a; exact ext hz
    exact missed a (by omega) hz
  · intro n; unfold C'; split
    · exact tiles _
    · exact hD

end Wheel22

open SimpleGraph Function Fin.NatCast
namespace Wheel22
variable {V : Type} {G : SimpleGraph V} {h : ℕ} [NeZero (2*h)] {W : Chart h}

section Segments

/- A segment is counted by vertices. The ambient set is just an upper bound on
its support, so it can be enlarged without changing the endpoints. -/
variable {Segment : Set V → V → V → ℕ → Prop}
  (spec : ∀ (S : Set V) (x y : V) (n : ℕ), Segment S x y n ↔
    0 < n ∧ ∃ f : ℕ → V, f 0 = x ∧ f (n-1) = y ∧
      (∀ i, i < n → f i ∈ S) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j) ∧
      ∀ i, i+1 < n → G.Adj (f i) (f (i+1)))

include spec

lemma chain (v : W.Valid) (C : ℕ → Tile G h) (I : ℕ → Fin (2*h))
    (dir : ∀ n, sign (I n) (W.step (n%W.p)))
    (s n l : ℕ) (link : ∀ i, i < s+n → G.Adj (C i (I i)) (C (i+1) 0))
    {x : V} (start : Segment (Set.range (C s)) x (C s (I s)) l)
    (sep : ∀ i j, s ≤ i → i < j → j ≤ s+n → Disjoint (Set.range (C i)) (Set.range (C j)))
    {k : ℕ} (bit : (W.bits ((s+n)%W.p) n).testBit k) :
    ∃ S : Set V, (∀ y ∈ S, ∃ m, s ≤ m ∧ m ≤ s+n ∧ y ∈ Set.range (C m)) ∧
      Segment S x (C (s+n) (I (s+n))) (k+l) := by
  induction n generalizing k with
  | zero =>
    rw [Chart.bits] at bit
    rw [Chart.zero_bit bit,zero_add,add_zero]
    exact ⟨_,fun y hy => ⟨s,le_rfl,le_rfl,hy⟩,start⟩
  | succ n ih =>
    let r := W.step ((s+n+1)%W.p)
    have hr : 0 < r ∧ 3*r ≤ 2*h := v.angle ⟨_,Nat.mod_lt _ v.period⟩
    have near : Near 0 (I (s+n+1)) r := by
      simpa only [Near,zero_add,zero_sub,eq_comm,sign] using dir (s+n+1)
    obtain ⟨a,b⟩ := segments spec v.girth (C (s+n+1)) (by omega : r ≤ h) near
    rw [Nat.add_succ,Chart.bits,W.previous v,Nat.testBit_or,Bool.or_eq_true] at bit
    have add (d : ℕ) (q : Segment (Set.range (C (s+n+1))) (C (s+n+1) 0)
        (C (s+n+1) (I (s+n+1))) d) (hd : ((W.bits ((s+n)%W.p) n) <<< d).testBit k) :
        ∃ S : Set V, (∀ y ∈ S, ∃ m, s ≤ m ∧ m ≤ s+n.succ ∧ y ∈ Set.range (C m)) ∧
          Segment S x (C (s+n.succ) (I (s+n.succ))) (k+l) := by
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hd
      obtain ⟨S,hs,p⟩ := ih (fun i hi => link i (by omega))
         (fun u y hu hy e => sep u y hu hy (by omega)) hd.2
      have ds : Disjoint S (Set.range (C (s+n+1))) := by
        apply Set.disjoint_left.mpr
        intro y hy
        obtain ⟨m,hm,hm',e⟩ := hs y hy
        exact Set.disjoint_left.mp (sep m _ hm (by omega) (by omega)) e
      rw [show k+l=k-d+l+d by omega]
      refine ⟨_,?_,joinSegments spec p q ds (link (s+n) (by omega))⟩
      rintro y (e|e)
      · obtain ⟨m,hm,hm',hy⟩ := hs y e
        exact ⟨m,hm,by omega,hy⟩
      · exact ⟨s+n+1,by omega,le_rfl,e⟩
    exact bit.elim (add _ a) (add _ (b hr.1))

end Segments
end Wheel22

open SimpleGraph Function Fin.NatCast
namespace Wheel22
variable {V : Type} {G : SimpleGraph V} {h : ℕ} [NeZero (2*h)] {W : Chart h}

def Hit (W : Chart h) (C : ℕ → Tile G h) (I : ℕ → Fin (2*h)) (m : ℕ) (y : V) : Prop :=
  ∃ s j, s < m ∧ m=s+W.back (m%W.p) ∧ y=C s j ∧ W.ok (m%W.p) (dist h (j-I s).val)
section Segments

/- A segment is counted by vertices. The ambient set is just an upper bound on
its support, so it can be enlarged without changing the endpoints. -/
variable {Segment : Set V → V → V → ℕ → Prop}
  (spec : ∀ (S : Set V) (x y : V) (n : ℕ), Segment S x y n ↔
    0 < n ∧ ∃ f : ℕ → V, f 0 = x ∧ f (n-1) = y ∧
      (∀ i, i < n → f i ∈ S) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j) ∧
      ∀ i, i+1 < n → G.Adj (f i) (f (i+1)))

include spec

lemma back (v : W.Valid) {C : ℕ → Tile G h} {I : ℕ → Fin (2*h)} {s n : ℕ}
    (T : Prefix W C I (s+n)) {y : V} (mem : y ∈ Set.range (C s))
    (e : G.Adj (C (s+n) (I (s+n))) y)
    (g : ∀ t, 3 ≤ t → t < 2*h → ¬ cycleGraph t ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G)
    (no : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (hn : 1 ≤ n) : Hit W C I (s+n) y := by
  obtain ⟨z,rfl⟩ := mem
  let d := dist h (z-I s).val
  have hd : d ≤ h := half _
  have a : Near z (I s) d := by
    rcases approach (I s) z with le|le
    · exact Or.inr (sub_eq_of_eq_add le.symm)
    · exact Or.inl (eq_sub_iff_add_eq.mp le.symm)
  obtain ⟨p,q⟩ := segments spec v.girth (C s) hd a
  let i := (s+n)%W.p
  have hi : i < W.p := Nat.mod_lt _ v.period
  have run (l : ℕ) (u : Segment (Set.range (C s)) (C s z) (C s (I s)) l)
      (b : ℕ) (bit : ((W.bits i n) <<< l).testBit b) (three : 3 ≤ b) :
      cycleGraph b ⊑ G := by
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at bit
    obtain ⟨_,_,route⟩ := chain spec v C I T.dir s n l T.adj u
      (fun x y _ lx ly => T.sep x y lx ly) bit.2
    rw [Nat.sub_add_cancel bit.1] at route
    exact ⟨(finishSegment spec route three e).choose⟩
  obtain ⟨bit,low⟩ := W.low v hi n
  have three : 3 ≤ W.base i n + (d+1) := by omega
  have copy := run _ p _ (by
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel]
    exact ⟨by omega,bit⟩) three
  have lo : 2*h ≤ W.base i n + (d+1) := le_of_not_gt (fun t => g _ three t copy)
  have par : (W.base i n + (d+1))%2=0 := by
    by_contra bad
    exact odd ((W.base i n + (d+1))/2) (by omega)
      ((show W.base i n + (d+1) = 2*((W.base i n + (d+1))/2)+1 by omega) ▸ copy)
  rcases W.choose v hi hn hd lo par with ⟨k,hk,t⟩|⟨eq,loss⟩
  · exfalso
    apply no
    refine ⟨k,hk,?_⟩
    have big : 3 ≤ 2^k := (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) hk)
    rw [Chart.closed,Nat.testBit_or,Bool.or_eq_true] at t
    rcases t with t|t
    · exact run _ p _ t big
    · split at t
      · simp at t
      · exact run _ (q (Nat.pos_of_ne_zero ‹_›)) _ t big
  exact ⟨s,z,by omega,congrArg (s+·) eq,rfl,loss⟩

lemma hit_of_return (v : W.Valid) {C : ℕ → Tile G h} {I : ℕ → Fin (2*h)} {s m : ℕ}
    (T : Prefix W C I m) (sm : s < m) {u : V} (mem : u ∈ Set.range (C s))
    {i : Fin (2*h)} (dir : sign i (W.step (m%W.p))) (e : G.Adj (C m i) u)
    (g : ∀ t, 3 ≤ t → t < 2*h → ¬ cycleGraph t ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G)
    (no : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) :
    Hit W C I m u := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le sm.le
  let J (t : ℕ) := if t=s+n then i else I t
  have T' : Prefix W C J (s+n) := by
    refine ⟨?_,?_,T.sep⟩
    · intro t; unfold J; split
      · subst t; exact dir
      · exact T.dir _
    · intro t lt; simpa [J,lt.ne] using T.adj t lt
  obtain ⟨a,j,lt,eq,hu,hj⟩ := back spec v T' mem
    (show G.Adj (C (s+n) (J (s+n))) u by simpa [J] using e) g odd no (by omega)
  exact ⟨a,j,lt,eq,hu,by simpa [J,lt.ne] using hj⟩
end Segments
end Wheel22

open SimpleGraph Function Fin.NatCast
namespace Wheel22
variable {V : Type} {G : SimpleGraph V} {h : ℕ} [NeZero (2*h)] {W : Chart h}
section Segments

/- A segment is counted by vertices. The ambient set is just an upper bound on
its support, so it can be enlarged without changing the endpoints. -/
variable {Segment : Set V → V → V → ℕ → Prop}
  (spec : ∀ (S : Set V) (x y : V) (n : ℕ), Segment S x y n ↔
    0 < n ∧ ∃ f : ℕ → V, f 0 = x ∧ f (n-1) = y ∧
      (∀ i, i < n → f i ∈ S) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j) ∧
      ∀ i, i+1 < n → G.Adj (f i) (f (i+1)))

include spec

lemma obstruct (v : W.Valid) {C : ℕ → Tile G h} {I : ℕ → Fin (2*h)} {m : ℕ}
    (T : Prefix W C I m) {x y : V}
    (e : G.Adj (C m (W.step (m%W.p) : Fin (2*h))) x)
    (f : G.Adj (C m (-(W.step (m%W.p) : Fin (2*h)))) y)
    (g : ∀ t, 3 ≤ t → t < 2*h → ¬ cycleGraph t ⊑ G)
    (u : Hit W C I m x) (w : Hit W C I m y) : False := by
  obtain ⟨s,i,hs,eq,rfl,hi⟩ := u
  obtain ⟨t,j,_,eq',rfl,hj⟩ := w
  have same : t=s := by omega
  subst t
  let a := j - I s
  let b := i - I s
  let r := W.step (m%W.p)
  have hr : 0 < r ∧ 3*r ≤ 2*h := v.angle ⟨_,Nat.mod_lt m v.period⟩
  have first : Near (-(r:Fin (2*h))) (r:Fin (2*h)) (dist h (2*r)) :=
    steer _ _ _ (by omega) (by rw [two_mul r,Nat.cast_add,← add_assoc,neg_add_cancel,zero_add])
  have u := (segments spec v.girth (C m) (half _) first).1
  have w := (segments spec v.girth (C s) (half _) (approach i j)).1
  have p := joinSegments spec u w (T.sep s m hs le_rfl).symm e
  have gap : (j-i).val = (a.val+2*h-b.val)%(2*h) := by
    have diff : j-i = a-b := by unfold a b; abel
    rw [diff,Fin.val_sub,show 2*h-b.val+a.val = a.val+2*h-b.val by omega]
  have small : dist h (2*r) + dist h (j-i).val + 2 < 2*h := by
    rw [gap]
    exact v.fork ⟨_,Nat.mod_lt m v.period⟩ a hj b hi
  have pos : 0 < dist h (2*r) := by unfold dist; omega
  exact g _ (by omega) (by omega) ⟨(finishSegment spec p (by omega) f.symm).choose⟩

lemma solve [Fintype V] [DecidableRel G.Adj] (v : W.Valid) (x : V)
    (deg : ∀ x, 3 ≤ G.degree x)
    {F : Set (Tile G h)} (cover : ∀ y, ∃ D ∈ F, D 0 = y)
    (apart : ∀ A ∈ F, ∀ B ∈ F, ∀ y, y ∈ Set.range A → y ∈ Set.range B →
      Set.range A = Set.range B)
    (g : ∀ t, 3 ≤ t → t < 2*h → ¬ cycleGraph t ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_contra no
  obtain ⟨D,hD,_⟩ := cover x
  obtain ⟨m,C,I,T,tiles,last⟩ := maximal W F D hD
  have exit (i : Fin (2*h)) (dir : sign i (W.step (m%W.p))) :
      ∃ z, G.Adj (C m i) z ∧ Hit W C I m z := by
    obtain ⟨z,e,out⟩ := leave spec v.girth (C m) deg g i
    obtain ⟨s,lt,b⟩ := return_to cover apart T tiles last dir e out
    exact ⟨z,e,hit_of_return spec v T lt b dir e g odd no⟩
  obtain ⟨u,e,a⟩ := exit _ (Or.inl rfl)
  obtain ⟨w,f,b⟩ := exit _ (Or.inr rfl)
  exact obstruct spec v T e f g a b
end Segments

theorem tiled [Fintype V] [DecidableRel G.Adj] (v : W.Valid) (x : V)
    (deg : ∀ x, 3 ≤ G.degree x)
    (cover : ∃ F : Set ((cycleGraph (2*h)).Copy G), (∀ y, ∃ D ∈ F, D 0 = y) ∧
      ∀ A ∈ F, ∀ B ∈ F, ∀ y, y ∈ Set.range A → y ∈ Set.range B →
        Set.range A = Set.range B)
    (g : ∀ t, 3 ≤ t → t < 2*h → ¬ cycleGraph t ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨F,c,p⟩ := cover
  apply solve (Segment := fun S x y n =>
    0 < n ∧ ∃ f : ℕ → V, f 0 = x ∧ f (n-1) = y ∧
      (∀ i, i < n → f i ∈ S) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j) ∧
      ∀ i, i+1 < n → G.Adj (f i) (f (i+1))) _ v x deg c p g odd
  exact fun _ _ _ _ => Iff.rfl


end Wheel22

namespace Wheel22
def c22 : Chart 11 :=
  ⟨4, (fun i => if i=2 then 2 else if i=3 then 3 else 1), (fun _ => 0), 16, 108, 61,
    (fun i => if i=0 then 7 else if i=1 then 7 else if i=2 then 7 else if i=3 then 7 else 0),
    (fun i => if i=0 then (fun j => j == 1) else if i=1 then (fun j => j == 2) else if i=2 then (fun j => j == 3) else if i=3 then (fun j => j == 1) else (fun _ => false))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked22 : c22.Valid := by
  constructor <;> decide +kernel

end Wheel22


namespace Wheel22
open SimpleGraph
open scoped Classical
variable {V I : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem partition22 (x : V) (deg : ∀ x, 3 ≤ G.degree x)
    (f : I → (cycleGraph 22).Copy G) (part : ∀ x, ∃! i, x ∈ Set.range (f i))
    (g : ∀ t, 3 ≤ t → t < 22 → ¬ cycleGraph t ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  let rot (i : I) (a : Fin (22)) : (cycleGraph (22)).Copy G :=
    ⟨⟨fun j => f i (j+a), by
      intro j k e
      apply (f i).toHom.map_rel
      rw [adj (by decide)] at e ⊢
      simpa only [add_sub_add_right_eq_sub] using e⟩,
      fun _ _ eq => add_right_cancel ((f i).injective eq)⟩
  have rr (i : I) (a : Fin (22)) : Set.range (rot i a) = Set.range (f i) := by
    ext y
    exact ⟨fun ⟨j,e⟩ => ⟨j+a,e⟩, fun ⟨j,e⟩ => ⟨j-a,by change f i (j-a+a) = y; simpa using e⟩⟩
  have cover : ∃ F : Set ((cycleGraph (22)).Copy G), (∀ y, ∃ D ∈ F, D 0 = y) ∧
      ∀ A ∈ F, ∀ B ∈ F, ∀ y, y ∈ Set.range A → y ∈ Set.range B →
        Set.range A = Set.range B := by
    refine ⟨{A | ∃ i a, rot i a = A},?_,?_⟩
    · intro y
      obtain ⟨i,⟨a,rfl⟩,_⟩ := part y
      exact ⟨rot i a,⟨i,a,rfl⟩,by change f i (0+a) = _; simp⟩
    · rintro _ ⟨i,a,rfl⟩ _ ⟨j,b,rfl⟩ y hi hj
      rw [rr] at hi hj
      rw [rr,rr,(part y).unique hi hj]
  exact tiled checked22 x deg cover g odd

end Wheel22
#print axioms Wheel22.partition22
