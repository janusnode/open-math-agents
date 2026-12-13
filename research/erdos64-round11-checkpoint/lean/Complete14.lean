import Mathlib

/- Combined independent version of the two girth-fourteen cases. -/
section
/- # A spanning factor of tetradecagons suffices for Erdős 64

By @janusnode. The mixed-turn selection, vertex-counted segment
calculus and cyclic chain arithmetic are adapted from @qtyan0721
in lefttosolve2/open-math-agents PR 260883 at
cdbb89c1fa87dd9cd1783c502385d53302fe5869 (Apache 2.0).

Only a chosen partition into 14-cycles is required. Additional
14-cycles may intersect these polygons arbitrarily. A longest
disjoint chain of polygons connected using turns 1, 2, 3 forces
both exits of its last polygon to lead back into the chain.
There are two kinds of failed returns. Two of the same kind
contradict girth. Two different failures combine into a 32-cycle. -/

namespace PolygonFactor
open SimpleGraph Function Fin.NatCast
variable {V : Type} {G : SimpleGraph V}

/-- Each complete triple of turns permits gains of 12, 10 and 8 edges.
In units of two edges the attainable gains contain an interval with fixed end loss. -/
lemma fill {t z : ℕ} (ht : 2 ≤ t) (lo : 8 ≤ z) (hi : z + 8 ≤ 15*t) :
    ∃ i j k : ℕ, i ≤ t ∧ j ≤ t ∧ k ≤ t ∧ z = 6*i + 5*j + 4*k := by
  induction t, ht using Nat.le_induction generalizing z with
  | base =>
    have check : ∀ a : Fin 23, 8 ≤ a.val → ∃ i j k : Fin 3,
        a.val = 6*i.val + 5*j.val + 4*k.val := by decide
    obtain ⟨i,j,k,h⟩ := check ⟨z,by omega⟩ lo
    exact ⟨i.val,j.val,k.val,by omega,by omega,by omega,h⟩
  | succ t h ih =>
    by_cases fit : z+8 ≤ 15*t
    · obtain ⟨i,j,k,a,b,c,e⟩ := ih lo fit
      exact ⟨i,j,k,by omega,by omega,by omega,e⟩
    · obtain ⟨i,j,k,a,b,c,e⟩ := ih (z := z-15) (by omega) (by omega)
      exact ⟨i+1,j+1,k+1,by omega,by omega,by omega,by omega⟩

/- The closing polygon has cyclic separation d, possibly zero. The internal
turn counts differ by at most one. Four exceptional profiles are recorded explicitly. -/
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
lemma select_length (a b c d : ℕ) (hd : d ≤ 7)
    (h1 : a ≤ b+1) (h2 : a ≤ c+1) (h3 : b ≤ a+1) (h4 : b ≤ c+1)
    (h5 : c ≤ a+1) (h6 : c ≤ b+1) (ok : ¬ ((a=1 ∧ b=0 ∧ c=1 ∧ d=7) ∨ (a=1 ∧ b=2 ∧ c=2 ∧ d=1) ∨
      (a=2 ∧ b=1 ∧ c=2 ∧ d=2) ∨ (a=2 ∧ b=2 ∧ c=1 ∧ d=3)))
    (ne16 : 2*a+3*b+4*c+(d+1) ≠ 16) (lo : 14 ≤ 2*a+3*b+4*c+(d+1)) (ev : (2*a+3*b+4*c+(d+1)) % 2 = 0) :
    ∃ i j k l e : ℕ, i ≤ a ∧ j ≤ b ∧ k ≤ c ∧
     (l = d+1 ∨ (0 < d ∧ l = 15-d)) ∧ 2 ≤ e ∧
      2*a+3*b+4*c+12*i+10*j+8*k+l = 2^e := by
  let t := min a (min b c)
  by_cases ht : 3 ≤ t
  · let u := 2*a+3*b+4*c+(d+1)
    have ub : u ≤ 9*t+15 := by unfold u t; omega
    obtain ⟨e,pe,qe⟩ := exists_nat_pow_near (by omega : 1 ≤ u+16) (by decide : 1 < (2:ℕ))
    rw [pow_succ] at qe
    have ep : 1 ≤ e := by
      by_contra! h
      rw [show e = 0 by omega, pow_zero] at qe
      omega
    have evu : u%2=0 := ev
    let z := 2^e-u/2
    obtain ⟨i,j,k,hi,hj,hk,hz⟩ := fill (t := t) (z := z) (by omega)
        (by unfold z; omega) (by unfold z; omega)
    refine ⟨i,j,k,d+1,e+1,by unfold t at hi; omega,by unfold t at hj; omega,
      by unfold t at hk; omega,Or.inl rfl,by omega,?_⟩
    rw [pow_succ]
    unfold z u at *
    omega
  · have finite_check : ∀ a b c : Fin 4, ∀ d : Fin 8,
        a.val ≤ b.val+1 → a.val ≤ c.val+1 → b.val ≤ a.val+1 → b.val ≤ c.val+1 →
        c.val ≤ a.val+1 → c.val ≤ b.val+1 → (¬ ((a.val=1 ∧ b.val=0 ∧ c.val=1 ∧ d.val=7) ∨ (a.val=1 ∧ b.val=2 ∧ c.val=2 ∧ d.val=1) ∨
          (a.val=2 ∧ b.val=1 ∧ c.val=2 ∧ d.val=2) ∨ (a.val=2 ∧ b.val=2 ∧ c.val=1 ∧ d.val=3))) →
        2*a.val+3*b.val+4*c.val+(d.val+1) ≠ 16 →
        14 ≤ 2*a.val+3*b.val+4*c.val+(d.val+1) →
        (2*a.val+3*b.val+4*c.val+(d.val+1)) % 2 = 0 →
        ∃ i j k : Fin 4, i.val ≤ a.val ∧ j.val ≤ b.val ∧ k.val ≤ c.val ∧
          (let u := 2*a.val+3*b.val+4*c.val+12*i.val+10*j.val+8*k.val
           u+(d.val+1) = 32 ∨ u+(d.val+1) = 64 ∨
           (0 < d.val ∧ (u+(15-d.val) = 32 ∨ u+(15-d.val) = 64))) := by decide +kernel
    unfold t at ht
    obtain ⟨i,j,k,hi,hj,hk,h⟩ := finite_check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
      ⟨d,by omega⟩ h1 h2 h3 h4 h5 h6 ok ne16 lo ev
    rcases h with h|h|⟨pos,h|h⟩
    · exact ⟨_,_,_,_,5,hi,hj,hk,Or.inl rfl,by decide,h⟩
    · exact ⟨_,_,_,_,6,hi,hj,hk,Or.inl rfl,by decide,h⟩
    · exact ⟨_,_,_,_,5,hi,hj,hk,Or.inr ⟨pos,rfl⟩,by decide,h⟩
    · exact ⟨_,_,_,_,6,hi,hj,hk,Or.inr ⟨pos,rfl⟩,by decide,h⟩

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
lemma forward (c : (cycleGraph 14).Copy G) (i : Fin 14) (d : ℕ) (hd : d < 14) :
    Segment (Set.range c) (c i) (c (i+(d : Fin 14))) (d+1) := by
  apply (spec _ _ _ _).mpr
  refine ⟨by omega, fun j => c (i+(j : Fin 14)), by simp, by simp, fun j _ => ⟨_, rfl⟩, ?_, ?_⟩
  · intro j k hj hk e
    have eq := congrArg Fin.val (add_left_cancel (c.injective e))
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : j < 14),
      Nat.mod_eq_of_lt (by omega : k < 14)] using eq
  · intro j hj
    apply c.toHom.map_adj
    rw [cycleGraph_adj]
    right
    push_cast
    rw [← add_assoc, add_sub_cancel_left]

lemma backward (c : (cycleGraph 14).Copy G) (i : Fin 14) (d : ℕ) (hd : d < 14) :
    Segment (Set.range c) (c i) (c (i-(d : Fin 14))) (d+1) := by
  apply (spec _ _ _ _).mpr
  refine ⟨by omega, fun j => c (i-(j : Fin 14)), by simp, by simp, fun j _ => ⟨_, rfl⟩, ?_, ?_⟩
  · intro j k hj hk e
    have eq := congrArg Fin.val (sub_right_inj.mp (c.injective e))
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : j < 14),
      Nat.mod_eq_of_lt (by omega : k < 14)] using eq
  · intro j hj
    apply c.toHom.map_adj
    rw [cycleGraph_adj]
    left
    push_cast
    rw [← sub_sub, sub_sub_cancel]

lemma leave [Fintype V] [DecidableRel G.Adj] (c : (cycleGraph 14).Copy G)
    (deg : ∀ x, 3 ≤ G.degree x)
    (short : ∀ j, 3 ≤ j → j ≤ 16 → j ≠ 14 → ¬ cycleGraph j ⊑ G)
    (i : Fin 14) : ∃ y, G.Adj (c i) y ∧ y ∉ Set.range c := by
  classical
  have lt : ({c (i-1), c (i+1)} : Finset V).card < (G.neighborFinset (c i)).card := by
    rw [card_neighborFinset_eq_degree]
    exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp; exact deg _)
  obtain ⟨y,hy,h⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have a := (G.mem_neighborFinset _ _).mp hy
  refine ⟨y, a, ?_⟩
  rintro ⟨j,rfl⟩
  have hn : ¬ (cycleGraph 14).Adj i j := by
    intro adj
    apply h
    have hij : j ∈ (cycleGraph 14).neighborSet i := adj
    rw [cycleGraph_neighborSet] at hij
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact (show j = i-1 ∨ j = i+1 from hij).imp (congrArg c) (congrArg c)
  have far : ∀ i j : Fin 14, i ≠ j → ¬ (cycleGraph 14).Adj i j →
      ∃ r : Fin 8, 2 ≤ r.val ∧ (i + (r.val : Fin 14) = j ∨ i - (r.val : Fin 14) = j) := by decide
  obtain ⟨r,hr,hh⟩ := far i j (fun e => a.ne (congrArg c e)) hn
  have pp : Segment (Set.range c) (c i) (c j) (r.val+1) := by
    rcases hh with e|e
    · rw [← e]
      exact forward spec c i _ (by omega)
    · rw [← e]
      exact backward spec c i _ (by omega)
  exact short _ (by omega) (by omega) (by omega) ⟨(finishSegment spec pp (by omega) a.symm).choose⟩

lemma turn (c : (cycleGraph 14).Copy G) (i : Fin 14) (r : ℕ) (hr : 1 ≤ r) (h : r ≤ 3)
    (hi : i = (r : Fin 14) ∨ i = -(r : Fin 14)) (l : ℕ) (hl : l = r+1 ∨ l = 15-r) :
    Segment (Set.range c) (c 0) (c i) l := by
  have f := forward spec c 0 r (by omega)
  have b := backward spec c 0 r (by omega)
  have f' := forward spec c 0 (14-r) (by omega)
  have b' := backward spec c 0 (14-r) (by omega)
  have eq : ((14-r : ℕ) : Fin 14) = -(r : Fin 14) := by
    rcases (show r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl|rfl|rfl <;> decide
  rw [eq, zero_add] at f'
  rw [eq, zero_sub, neg_neg] at b'
  rw [zero_add] at f
  rw [zero_sub] at b
  rcases hi with rfl|rfl <;> rcases hl with rfl|rfl
  · exact f
  · rw [show 15-r = 14-r+1 by omega]
    exact b'
  · exact b
  · rw [show 15-r = 14-r+1 by omega]
    exact f'

/- Extend the initial arc through n complete turns, prescribing how many turns
of each residue use the longer arc. Vertex counts add across the joining edges. -/
set_option maxHeartbeats 3000000 in
lemma chain (C : ℕ → (cycleGraph 14).Copy G) (I : ℕ → Fin 14)
    (dir : ∀ n : ℕ, I n = ((n%3+1 : ℕ) : Fin 14) ∨ I n = -((n%3+1 : ℕ) : Fin 14))
    (s n l : ℕ) (adj : ∀ i, i < s+n → G.Adj (C i (I i)) (C (i+1) 0)) (start : Segment (Set.range (C s)) x (C s (I s)) l)
    (sep : ∀ i j, s ≤ i → i < j → j ≤ s+n → Disjoint (Set.range (C i)) (Set.range (C j)))
    (a b c : ℕ) (ha : a + (s+3)/3 = (s+n+3)/3) (hb : b + (s+2)/3 = (s+n+2)/3)
    (hc : c + (s+1)/3 = (s+n+1)/3)
    (i j k : ℕ) (hi : i ≤ a) (hj : j ≤ b) (hk : k ≤ c) :
    ∃ S : Set V, (∀ v ∈ S, ∃ m, s ≤ m ∧ m ≤ s+n ∧ v ∈ Set.range (C m)) ∧
      Segment S x (C (s+n) (I (s+n))) (2*a+3*b+4*c+12*i+10*j+8*k+l) := by
  induction n generalizing a b c i j k with
  | zero =>
    have he : 2*a+3*b+4*c+12*i+10*j+8*k+l = l := by omega
    rw [he, add_zero]
    exact ⟨_,fun v hv => ⟨s,le_rfl,le_rfl,hv⟩,start⟩
  | succ n ih =>
    have add (a' b' c' i' j' k' d : ℕ)
        (ha' : a' + (s+3)/3 = (s+n+3)/3) (hb' : b' + (s+2)/3 = (s+n+2)/3)
        (hc' : c' + (s+1)/3 = (s+n+1)/3)
        (hi' : i' ≤ a') (hj' : j' ≤ b') (hk' : k' ≤ c')
        (hd : d = (s+n+1)%3+1+1 ∨ d = 15-((s+n+1)%3+1))
        (hlen : 2*a+3*b+4*c+12*i+10*j+8*k+l = 2*a'+3*b'+4*c'+12*i'+10*j'+8*k'+l+d) :
        ∃ S : Set V, (∀ v ∈ S, ∃ m, s ≤ m ∧ m ≤ s+n.succ ∧ v ∈ Set.range (C m)) ∧
          Segment S x (C (s+n.succ) (I (s+n.succ))) (2*a+3*b+4*c+12*i+10*j+8*k+l) := by
      obtain ⟨S,hs,p⟩ := ih (fun i hi => adj i (by omega)) (fun u v hu hv h => sep u v hu hv (by omega)) a' b' c'
        ha' hb' hc' i' j' k' hi' hj' hk'
      have ds : Disjoint S (Set.range (C (s+n+1))) := by
        apply Set.disjoint_left.mpr
        intro v hv
        obtain ⟨m,hm,hm',h⟩ := hs v hv
        exact Set.disjoint_left.mp (sep m _ hm (by omega) (by omega)) h
      have q := turn spec (C (s+n+1)) _ _ (by omega) (by omega) (dir (s+n+1)) d hd
      rw [hlen]
      refine ⟨_,?_,joinSegments spec p q ds (adj (s+n) (by omega))⟩
      rintro v (h|h)
      · obtain ⟨m,hm,hm',hv⟩ := hs v h
        exact ⟨m,hm,by omega,hv⟩
      · exact ⟨s+n+1,by omega,le_rfl,h⟩
    have cases3 : (s+n+1)%3 = 0 ∨ (s+n+1)%3 = 1 ∨ (s+n+1)%3 = 2 := by omega
    rcases cases3 with h|h|h
    · by_cases z : i = 0
      · apply add (a-1) b c i j k 2 <;> omega
      · apply add (a-1) b c (i-1) j k 14 <;> omega
    · by_cases z : j = 0
      · apply add a (b-1) c i j k 3 <;> omega
      · apply add a (b-1) c i (j-1) k 13 <;> omega
    · by_cases z : k = 0
      · apply add a b (c-1) i j k 4 <;> omega
      · apply add a b (c-1) i j (k-1) 12 <;> omega


end Segments
end PolygonFactor

open SimpleGraph Function Fin.NatCast
namespace PolygonFactor
variable {V : Type} {G : SimpleGraph V}

abbrev Tile (G : SimpleGraph V) := (cycleGraph 14).Copy G
abbrev Port := Fin 14

def Near (i j : Port) (d : ℕ) : Prop :=
  i + (d : Fin 14) = j ∨ i - (d : Fin 14) = j

lemma near (i j : Port) : ∃ d : ℕ, d ≤ 7 ∧ Near i j d := by
  obtain ⟨d,h⟩ := (show ∀ i j : Fin 14, ∃ d : Fin 8,
    i + (d.val : Fin 14) = j ∨ i - (d.val : Fin 14) = j by decide) i j
  exact ⟨d.val,by omega,h⟩

def sign (i : Port) (r : ℕ) : Prop := i = (r : Fin 14) ∨ i = -(r : Fin 14)

def hit (C : ℕ → Tile G) (I : ℕ → Port) (m : ℕ) (u : V) : Prop :=
  (∃ s j, m=s+2 ∧ m%3=0 ∧ u = C s j ∧ Near j (I s) 7) ∨
  (∃ s j, m=s+5 ∧ u = C s j ∧ Near j (I s) ((m+1)%3+1))

/-- A chain of m edges connecting m+1 disjoint chosen polygons.
The sign of the final turn is still free. -/
structure Prefix (C : ℕ → Tile G) (I : ℕ → Port) (m : ℕ) : Prop where
  dir : ∀ n, sign (I n) (n%3+1)
  adj : ∀ n, n < m → G.Adj (C n (I n)) (C (n+1) 0)
  sep : ∀ i j, i < j → j ≤ m → Disjoint (Set.range (C i)) (Set.range (C j))

lemma Prefix.size [Fintype V] {C : ℕ → Tile G} {I : ℕ → Port} {m : ℕ}
    (T : Prefix C I m) : m < Fintype.card V := by
  let f : Fin (m+1) → V := fun i => C i 0
  have hi : Injective f := by
    intro i j h
    rcases lt_trichotomy i.val j.val with a|a|a
    · exact (Set.disjoint_left.mp (T.sep _ _ a (by omega)) ⟨0,rfl⟩ ⟨0,h.symm⟩).elim
    · exact Fin.ext a
    · exact (Set.disjoint_left.mp (T.sep _ _ a (by omega)) ⟨0,rfl⟩ ⟨0,h⟩).elim
  have := Fintype.card_le_of_injective f hi
  simpa using this

lemma maximal [Fintype V] (F : Set (Tile G)) (C₀ : Tile G) (hc : C₀ ∈ F) :
    ∃ (m : ℕ) (C : ℕ → Tile G) (I : ℕ → Port), Prefix C I m ∧ (∀ j, C j ∈ F) ∧
      ∀ (D : ℕ → Tile G) (J : ℕ → Port), Prefix D J (m+1) → (∀ j, D j ∈ F) → False := by
  classical
  let A (m : ℕ) := ∃ (C : ℕ → Tile G) (I : ℕ → Port), Prefix C I m ∧ ∀ j, C j ∈ F
  have init : A 0 := by
    refine ⟨fun _ => C₀,fun n => ((n%3+1 : ℕ) : Fin 14),⟨fun _ => Or.inl rfl,?_,?_⟩,fun _ => hc⟩
    · intro n h; omega
    · intro i j h l; omega
  let m := Nat.findGreatest A (Fintype.card V)
  have best : A m := Nat.findGreatest_spec (Nat.zero_le _) init
  obtain ⟨C,I,T,h⟩ := best
  refine ⟨m,C,I,T,h,?_⟩
  intro D J U v
  have le : m+1 ≤ m := Nat.le_findGreatest U.size.le (show A (m+1) from ⟨D,J,U,v⟩)
  omega

lemma return_to {F : Set (Tile G)} (cover : ∀ y, ∃ D ∈ F, D 0 = y)
    (apart : ∀ A ∈ F, ∀ B ∈ F, ∀ y, y ∈ Set.range A → y ∈ Set.range B →
      Set.range A = Set.range B)
    {m : ℕ} {C : ℕ → Tile G} {I : ℕ → Port} (T : Prefix C I m) (tiles : ∀ i, C i ∈ F)
    (last : ∀ (D : ℕ → Tile G) (J : ℕ → Port), Prefix D J (m+1) → (∀ j, D j ∈ F) → False)
    {i : Port} (dir : sign i (m%3+1)) {y : V} (edge : G.Adj (C m i) y)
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

end PolygonFactor

open SimpleGraph Function Fin.NatCast
namespace PolygonFactor
variable {V : Type} {G : SimpleGraph V}
lemma exc (a b c d s n : ℕ)
      (ha : a + (s+3)/3 = (s+n+3)/3) (hb : b + (s+2)/3 = (s+n+2)/3)
      (hc : c + (s+1)/3 = (s+n+1)/3) (total : a+b+c=n)
      (hx : (a=1 ∧ b=0 ∧ c=1 ∧ d=7) ∨ (a=1 ∧ b=2 ∧ c=2 ∧ d=1) ∨
       (a=2 ∧ b=1 ∧ c=2 ∧ d=2) ∨ (a=2 ∧ b=2 ∧ c=1 ∧ d=3)) :
      (n=2 ∧ (s+n)%3=0 ∧ d=7) ∨ (n=5 ∧ d=(s+n+1)%3+1) := by
    rcases hx with h|h|h|h
    · left; omega
    · right; omega
    · right; omega
    · right; omega

lemma enough (a b c d : ℕ) (h : 1 ≤ a+b+c) : 3 ≤ 2*a+3*b+4*c+(d+1) := by omega
lemma ample (a b c i j k l : ℕ) (h : 1 ≤ a+b+c) (hl : 0 < l) :
    3 ≤ 2*a+3*b+4*c+12*i+10*j+8*k+l := by omega

lemma is_even (L : ℕ) (copy : cycleGraph L ⊑ G) (lo : 14 ≤ L)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G) : L%2=0 := by
  by_contra bad
  apply odd (L/2) (by omega)
  rwa [show 2*(L/2)+1=L by omega]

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

lemma near_segments (c : Tile G) {i j : Port} {d : ℕ} (hd : d ≤ 7) (h : Near i j d) :
    Segment (Set.range c) (c i) (c j) (d+1) ∧
      (0 < d → Segment (Set.range c) (c i) (c j) (15-d)) := by
  have h' : ((14-d : ℕ) : Fin 14) = -(d : Fin 14) := by
    exact (by decide : ∀ t : Fin 8, ((14-t.val : ℕ) : Fin 14) = -(t.val : Fin 14)) ⟨d,by omega⟩
  rcases h with rfl|rfl
  · refine ⟨forward spec c i d (by omega),fun pos => ?_⟩
    rw [show 15-d = 14-d+1 by omega]
    simpa only [h',sub_neg_eq_add] using backward spec c i (14-d) (by omega)
  · refine ⟨backward spec c i d (by omega),fun pos => ?_⟩
    rw [show 15-d = 14-d+1 by omega]
    simpa only [h',sub_eq_add_neg] using forward spec c i (14-d) (by omega)

set_option maxHeartbeats 1000000 in
lemma profile {C : ℕ → Tile G} {I : ℕ → Port} {s n : ℕ}
    (T : Prefix C I (s+n)) {u : V} (back : u ∈ Set.range (C s))
    (e : G.Adj (C (s+n) (I (s+n))) u)
    (g : ∀ t, 3 ≤ t → t < 14 → ¬ cycleGraph t ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G)
    (no : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (hn : 1 ≤ n) : hit C I (s+n) u := by
  obtain ⟨z,rfl⟩ := back
  obtain ⟨d,hd,dz⟩ := near z (I s)
  obtain ⟨p,q⟩ := near_segments spec (C s) hd dz
  suffices ∀ a b c : ℕ, a+(s+3)/3=(s+n+3)/3 → b+(s+2)/3=(s+n+2)/3 → c+(s+1)/3=(s+n+1)/3 → hit C I (s+n) (C s z) by
    let a := (s+n+3)/3 - (s+3)/3
    let b := (s+n+2)/3 - (s+2)/3
    let c := (s+n+1)/3 - (s+1)/3
    have ha : a + (s+3)/3 = (s+n+3)/3 := by unfold a; omega
    have hb : b + (s+2)/3 = (s+n+2)/3 := by unfold b; omega
    have hc : c + (s+1)/3 = (s+n+1)/3 := by unfold c; omega
    exact this a b c ha hb hc
  intro a b c ha hb hc
  have total : a+b+c=n := by omega
  have bal : a ≤ b+1 ∧ a ≤ c+1 ∧ b ≤ a+1 ∧ b ≤ c+1 ∧ c ≤ a+1 ∧ c ≤ b+1 := by
    constructor
    · omega
    constructor
    · omega
    constructor
    · omega
    constructor
    · omega
    constructor <;> omega
  have run (l : ℕ) (h : Segment (Set.range (C s)) (C s z) (C s (I s)) l) :=
    chain spec C I T.dir s n l T.adj h (fun i j _ h₁ h₂ => T.sep i j h₁ h₂) a b c ha hb hc
  obtain ⟨S,_,path⟩ := run _ p 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  simp only [mul_zero,add_zero] at path
  let L := 2*a+3*b+4*c+(d+1)
  have size := enough a b c d (total.symm ▸ hn)
  have copy : cycleGraph L ⊑ G := ⟨(finishSegment spec path size e).choose⟩
  have lo : 14 ≤ L := le_of_not_gt fun h => g L size h copy
  have ev := is_even L copy lo odd
  have ne : L ≠ 16 := fun h => no ⟨4,by decide,show cycleGraph 16 ⊑ G from h ▸ copy⟩
  by_cases bad : ((a=1 ∧ b=0 ∧ c=1 ∧ d=7) ∨ (a=1 ∧ b=2 ∧ c=2 ∧ d=1) ∨
      (a=2 ∧ b=1 ∧ c=2 ∧ d=2) ∨ (a=2 ∧ b=2 ∧ c=1 ∧ d=3))
  · clear ev ne lo
    rcases exc a b c d s n ha hb hc total bad with ⟨rfl,rem,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨s,z,rfl,rem,rfl,dz⟩
    · exact Or.inr ⟨s,z,rfl,rfl,dz⟩
  obtain ⟨i,j,k,l,E,hi,hj,hk,hl,he,len⟩ := select_length a b c d hd bal.1 bal.2.1 bal.2.2.1
    bal.2.2.2.1 bal.2.2.2.2.1 bal.2.2.2.2.2 bad ne lo ev
  clear bad
  have ini : Segment (Set.range (C s)) (C s z) (C s (I s)) l := by
    rcases hl with rfl|⟨pos,rfl⟩
    · exact p
    · exact q pos
  obtain ⟨_,_,long⟩ := run l ini i j k hi hj hk
  apply False.elim
  apply no
  refine ⟨E,he,?_⟩
  rw [← len]
  have ll : 0 < l := ((spec _ _ _ _).mp ini).1
  have long3 := ample a b c i j k l (total.symm ▸ hn) ll
  exact ⟨(finishSegment spec long long3 e).choose⟩

lemma hit_of_return {C : ℕ → Tile G} {I : ℕ → Port} {s m : ℕ}
    (T : Prefix C I m) (sm : s < m) {u : V} (back : u ∈ Set.range (C s))
    {i : Port} (dir : sign i (m%3+1)) (e : G.Adj (C m i) u)
    (g : ∀ t, 3 ≤ t → t < 14 → ¬ cycleGraph t ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G)
    (no : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) :
    hit C I m u := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le sm.le
  let J (t : ℕ) := if t=s+n then i else I t
  have T' : Prefix C J (s+n) := by
    refine ⟨?_,?_,T.sep⟩
    · intro t; unfold J; split
      · subst t; exact dir
      · exact T.dir _
    · intro t lt; simpa [J,lt.ne] using T.adj t lt
  have h := profile spec T' back (show G.Adj (C (s+n) (J (s+n))) u by simpa [J] using e)
    g odd no (by omega)
  rcases h with ⟨a,j,eq,rem,hu,hj⟩|⟨a,j,eq,hu,hj⟩
  · exact Or.inl ⟨a,j,eq,rem,hu,by simpa [J,show a≠s+n by omega] using hj⟩
  · exact Or.inr ⟨a,j,eq,hu,by simpa [J,show a≠s+n by omega] using hj⟩

end Segments
end PolygonFactor

open SimpleGraph Function Fin.NatCast
namespace PolygonFactor
variable {V : Type} {G : SimpleGraph V}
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

/-- Two exits on the same polygon with close return points would
form a cycle too short for the girth. -/
lemma one_target {B C : Tile G} (sep : Disjoint (Set.range C) (Set.range B))
    {r : ℕ} (hr : r ≤ 3) {a b : Port}
    (e : G.Adj (C (r : Fin 14)) (B a)) (f : G.Adj (C (-(r : Fin 14))) (B b))
    {d : ℕ} (hd : d ≤ 7) (h : Near a b d) (lo : 0 < r)
    (len : 2*r+d ≤ 11) (g : ∀ t, 3 ≤ t → t < 14 → ¬ cycleGraph t ⊑ G) : False := by
  have u := forward spec C (-(r : Fin 14)) (2*r) (by omega)
  rw [two_mul, Nat.cast_add, ← add_assoc, neg_add_cancel, zero_add] at u
  have v := (near_segments spec B hd h).1
  have p := joinSegments spec u v sep e
  exact g _ (by omega) (by omega) ⟨(finishSegment spec p (by omega) f.symm).choose⟩

lemma same_side {B C : Tile G} (sep : Disjoint (Set.range C) (Set.range B))
    {r : ℕ} (hr : r ≤ 3) {a b i : Port}
    (e : G.Adj (C (r : Fin 14)) (B a)) (f : G.Adj (C (-(r : Fin 14))) (B b))
    {d : ℕ} (hd : d ≤ 3) (h : Near a i d) (k : Near b i d) (lo : 0 < r)
    (len : r+d ≤ 5) (g : ∀ t, 3 ≤ t → t < 14 → ¬ cycleGraph t ⊑ G) : False := by
  by_cases ab : a=b
  · exact one_target spec sep hr e f (d := 0) (by decide)
      (Or.inl (by simp [ab])) lo (by omega) g
  have close : Near a b (2*d) := by
    unfold Near at *
    rw [two_mul,Nat.cast_add]
    rcases h with h|h <;> rcases k with k|k
    · exact (ab (add_right_cancel (h.trans k.symm))).elim
    · left; rw [← add_assoc,h,← k,sub_add_cancel]
    · right; rw [← sub_sub,h,← k,add_sub_cancel_right]
    · exact (ab (sub_left_inj.mp (h.trans k.symm))).elim
  exact one_target spec sep hr e f (by omega) close lo (by omega) g

/-- The two distinct defective return periods combine to give a C32.
Read the first three faces along the old chain, cut across the earlier
return by the long arc and join the two exits along the final polygon. -/
lemma mixed {C : ℕ → Tile G} {I : ℕ → Port} {s : ℕ}
    (T : Prefix C I (s+5)) (rem : (s+5)%3=0)
    {a b i j : Port} (e : G.Adj (C (s+5) a) (C (s+3) i)) (f : G.Adj (C (s+5) b) (C s j))
    (h : Near i (I (s+3)) 7) (k : Near j (I s) 2) (turns : Near a b 2) :
    cycleGraph 32 ⊑ G := by
  have h₂ : sign (I (s+3)) 2 := by rw [← show (s+3)%3+1=2 by omega]; exact T.dir _
  have h₅ : Near 0 i 5 := by
    have step : ∀ x y : Fin 14, (x=2 ∨ x= -2) → (y+7=x ∨ y-7=x) →
        (0+5=y ∨ 0-5=y) := by decide
    exact step (I (s+3)) i h₂ h
  have p₀ := (near_segments spec (C s) (by decide : 2 ≤ 7) k).2 (by decide)
  have p₁ := turn spec (C (s+1)) _ 3 (by decide) le_rfl
    (by rw [← show (s+1)%3+1=3 by omega]; exact T.dir _) 4 (Or.inl rfl)
  have p₂ := turn spec (C (s+2)) _ 1 le_rfl (by decide)
    (by rw [← show (s+2)%3+1=1 by omega]; exact T.dir _) 2 (Or.inl rfl)
  have p₃ := (near_segments spec (C (s+3)) (by decide : 5 ≤ 7) h₅).2 (by decide)
  have p₅ := (near_segments spec (C (s+5)) (by decide : 2 ≤ 7) turns).1
  have u := joinSegments spec p₀ p₁ (T.sep _ _ (by omega) (by omega)) (T.adj s (by omega))
  have v := joinSegments spec u p₂ (Set.disjoint_union_left.mpr
    ⟨T.sep _ _ (by omega) (by omega),T.sep _ _ (by omega) (by omega)⟩) (T.adj (s+1) (by omega))
  have w := joinSegments spec v p₃ (Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_left.mpr ⟨T.sep _ _ (by omega) (by omega),T.sep _ _ (by omega) (by omega)⟩,
      T.sep _ _ (by omega) (by omega)⟩) (T.adj (s+2) (by omega))
  have z := joinSegments spec w p₅ (Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨T.sep _ _ (by omega) le_rfl,T.sep _ _ (by omega) le_rfl⟩,T.sep _ _ (by omega) le_rfl⟩,
     T.sep _ _ (by omega) le_rfl⟩) e.symm
  exact ⟨(finishSegment spec z (by decide) f).choose⟩

end Segments
end PolygonFactor

open SimpleGraph Function Fin.NatCast
namespace PolygonFactor
variable {V : Type} {G : SimpleGraph V}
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


lemma obstruction {C : ℕ → Tile G} {I : ℕ → Port}
    (T : Prefix C I m) {u v : V}
    (e : G.Adj (C m ((m%3+1 : ℕ) : Fin 14)) u)
    (f : G.Adj (C m (-((m%3+1 : ℕ) : Fin 14))) v)
    (g : ∀ t, 3 ≤ t → t < 14 → ¬ cycleGraph t ⊑ G)
    (h : hit C I m u) (k : hit C I m v) :
    cycleGraph 32 ⊑ G := by
  have sym : Near (-1) 1 2 := Or.inl (by decide)
  have sym' : Near 1 (-1) 2 := Or.inr (by decide)
  rcases h with ⟨s,i,hs,rem,rfl,hi⟩|⟨s,i,hs,rfl,hi⟩ <;>
    rcases k with ⟨t,j,ht,rem',rfl,hj⟩|⟨t,j,ht,rfl,hj⟩
  · have eq : s=t := by omega
    subst t
    have ij : i=j := by
      have a : ∀ x y z : Fin 14, (x+7=z ∨ x-7=z) → (y+7=z ∨ y-7=z) → x=y := by decide
      exact a i j (I s) hi hj
    exact (one_target spec (T.sep s m (by omega) le_rfl).symm (by omega) e f
      (d:=0) (by decide) (Or.inl (by simp [ij])) (by omega) (by omega) g).elim
  · have eq : s=t+3 := by omega
    subst s; subst m
    rw [rem] at e f
    rw [show (t+5+1)%3+1=2 by omega] at hj
    exact mixed spec T rem e f hi hj sym'
  · have eq : t=s+3 := by omega
    subst t; subst m
    rw [rem'] at e f
    rw [show (s+5+1)%3+1=2 by omega] at hi
    exact mixed spec T rem' f e hj hi sym
  · have eq : t=s := by omega
    subst t
    exact (same_side spec (T.sep s m (by omega) le_rfl).symm (by omega) e f (by omega)
      hi hj (by omega) (by omega) g).elim

lemma solve [Fintype V] [DecidableRel G.Adj] (x : V)
    (deg : ∀ x, 3 ≤ G.degree x)
    {F : Set (Tile G)} (cover : ∀ y, ∃ D ∈ F, D 0 = y)
    (apart : ∀ A ∈ F, ∀ B ∈ F, ∀ y, y ∈ Set.range A → y ∈ Set.range B →
      Set.range A = Set.range B)
    (g : ∀ t, 3 ≤ t → t < 14 → ¬ cycleGraph t ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_contra no
  obtain ⟨D,hD,_⟩ := cover x
  obtain ⟨m,C,I,T,tiles,last⟩ := maximal F D hD
  have short (j : ℕ) (hj : 3 ≤ j) (hu : j ≤ 16) (ne : j ≠ 14) : ¬ cycleGraph j ⊑ G := by
    rcases (show j < 14 ∨ j = 15 ∨ j = 16 by omega) with h|rfl|rfl
    · exact g j hj h
    · exact odd 7 (by decide)
    · exact fun h => no ⟨4,by decide,h⟩
  have exit (i : Port) (dir : sign i (m%3+1)) :
      ∃ z, G.Adj (C m i) z ∧ hit C I m z := by
    obtain ⟨z,e,out⟩ := leave spec (C m) deg short i
    obtain ⟨s,lt,h⟩ := return_to cover apart T tiles last dir e out
    exact ⟨z,e,hit_of_return spec T lt h dir e g odd no⟩
  obtain ⟨u,e,h⟩ := exit _ (Or.inl rfl)
  obtain ⟨v,f,k⟩ := exit _ (Or.inr rfl)
  exact no ⟨5,by decide,obstruction spec T e f g h k⟩
end Segments

/-- It is enough to choose a disjoint spanning family. Other 14-cycles are unrestricted.
The graph need not be vertex-transitive or cubic. -/
theorem tiled [Fintype V] [DecidableRel G.Adj] (x : V)
    (deg : ∀ x, 3 ≤ G.degree x)
    (cover : ∃ F : Set ((cycleGraph 14).Copy G), (∀ y, ∃ D ∈ F, D 0 = y) ∧
      ∀ A ∈ F, ∀ B ∈ F, ∀ y, y ∈ Set.range A → y ∈ Set.range B →
        Set.range A = Set.range B)
    (g : ∀ t, 3 ≤ t → t < 14 → ¬ cycleGraph t ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨F,c,h⟩ := cover
  apply solve (Segment := fun S x y n =>
    0 < n ∧ ∃ f : ℕ → V, f 0 = x ∧ f (n-1) = y ∧
      (∀ i, i < n → f i ∈ S) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j) ∧
      ∀ i, i+1 < n → G.Adj (f i) (f (i+1))) _ x deg c h g odd
  exact fun _ _ _ _ => Iff.rfl

end PolygonFactor

end

/-
# Erdős 64 for cubic graphs of girth fourteen with a unique face at every turn

By @janusnode. The basic geometry uses @longvvy's dodecagon proof
under Apache 2.0, credited below. Here a face is a simple 14-cycle.
Assuming no odd cycles, every two-edge path lying on exactly one face
forces a cycle of length 16, 32 or 128. No transitivity is needed.

* Different faces that meet share exactly one edge. A 20-cycle with
  three consecutive edges of one face extends to a 32-cycle by using
  the other face through the middle edge.
* In a closed ring of three or four faces, choose either arc between
  the two shared edges on each face. A kernel calculation on lengths
  shows that a triangle of pairwise touching faces has a common vertex.
  It also bounds the positions of contacts in a ring of four faces.
* Around a central face, take the fourteen neighboring faces and two
  more faces just outside them. The bounds leave room for a selection
  of eleven faces whose boundary gives an explicit 128-cycle.

The exported theorem is Fourteen.dyadic.
-/

section
/-
# Fourteen geometry, incidence and transport

Adapted for tetradecagons by @janusnode from the dodecagon code by @longvvy.
Source: https://github.com/lefttosolve2/open-math-agents/pull/272625
Original head 0895210aa5ccb06d2943a73f623c0ea1ba27fa75. Apache 2.0.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Fourteen
variable {V : Type} {G : SimpleGraph V}

abbrev Ring (V : Type) := Fin 14 → V

structure Good (G : SimpleGraph V) (c : Ring V) : Prop where
  inj : Injective c
  step : ∀ i, G.Adj (c i) (c (i+1))

def Girth (G : SimpleGraph V) := ∀ n : ℕ, 3 ≤ n → n < 14 → ¬cycleGraph n ⊑ G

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
    (hn : 0 < n) (h : n < 14) : p 0 ≠ p n := by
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
    (hd : p 1 ≠ q 1) (hm : 0 < m) (hn : 0 < n) (hl : m+n < 14) : p m ≠ q n := by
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
  simpa [Fourteen.flip, neg_add, add_comm, add_left_comm, add_assoc] using (h.step (-(i+1))).symm
lemma Good.shift {c : Ring V} (h : Good G c) : Good G (shift c) :=
  ⟨h.inj.comp (add_left_injective 1), fun i => h.step (i+1)⟩
lemma Good.rev {c : Ring V} (h : Good G c) : Good G (rev c) := by
  unfold Fourteen.rev
  simp_rw [sub_eq_neg_add]
  exact h.shift.flip
lemma Good.path {c : Ring V} (h : Good G c) (n : ℕ) :
    Path G (fun i => c (i : Fin 14)) n := by
  constructor
  · intro i _
    simpa using h.step (i : Fin 14)
  · intro i _ he
    have := h.inj he
    simp at this

variable {a b c : Ring V}

lemma Good.apart (ha : Good G a) (hb : Good G b) (hg : Girth G)
    (h0 : a 0 = b 0) (h1 : a 1 ≠ b 1) (i j : Fin 14)
    (hi : i ≠ 0) (hj : j ≠ 0) (hl : i.val+j.val < 14) : a i ≠ b j := by
  have h := Path.fork hg (ha.path i.val) (hb.path j.val) (by simpa) (by simpa)
    (by omega) (by omega) hl
  simpa using h

lemma Good.separate (ha : Good G a) (hb : Good G b) (hg : Girth G)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 ≠ b 2) (h9 : a 13 ≠ b 13)
    (i j : Fin 14) (he : a i = b j) : i = 0 ∨ i = 1 := by
  by_contra! hi
  have hj : j ≠ 0 ∧ j ≠ 1 := by
    constructor
    · rintro rfl
      exact hi.1 (ha.inj (he.trans h0.symm))
    · rintro rfl
      exact hi.2 (ha.inj (he.trans h1.symm))
  by_cases h : i.val + j.val < 16
  · have hh : ∀ i j : Fin 14, i ≠ 0 → i ≠ 1 → j ≠ 0 → j ≠ 1 → i.val+j.val < 16 →
        i-1 ≠ 0 ∧ j-1 ≠ 0 ∧ (i-1).val+(j-1).val < 14 := by decide
    obtain ⟨h3,h4,h5⟩ := hh i j hi.1 hi.2 hj.1 hj.2 h
    exact ha.shift.apart hb.shift hg h1 h2 (i-1) (j-1) h3 h4 h5 (by simpa [Fourteen.shift] using he)
  · have hh : ∀ i j : Fin 14, i ≠ 0 → j ≠ 0 → 16 ≤ i.val+j.val →
        -i ≠ 0 ∧ -j ≠ 0 ∧ (-i).val+(-j).val < 14 := by decide
    obtain ⟨h3,h4,h5⟩ := hh i j hi.1 hj.1 (by omega)
    exact ha.flip.apart hb.flip hg h0 h9 (-i) (-j) h3 h4 h5 (by simpa [Fourteen.flip] using he)

lemma shortRing {n : ℕ} [NeZero n] (hg : Girth G) (f : Fin n → V)
    (hs : ∀ i, G.Adj (f i) (f (i+1))) (ht : ∀ i, f i ≠ f (i+2))
    (hl : ∀ i j : Fin n, i ≠ j → (j-i).val < 14 ∨ (i-j).val < 14) : Injective f := by
  have aux (i j : Fin n) (hne : i ≠ j) (h : (j-i).val < 14) : f i ≠ f j := by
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

variable [Fintype V]

-- Oriented tetradecagons based at x, with successively one and two ports fixed.
variable (G) in
noncomputable def base (x : V) : Finset (Ring V) :=
  univ.filter fun c => Good G c ∧ c 0 = x
variable (G) in
noncomputable def side (x u : V) := (base G x).filter fun c => c 1 = u
variable (G) in
noncomputable def turn (x u v : V) := (side G x u).filter fun c => c 13 = v

variable {x y u v w : V}
lemma mb : c ∈ base G x ↔ Good G c ∧ c 0 = x := by simp [base]
lemma ms : c ∈ side G x u ↔ Good G c ∧ c 0 = x ∧ c 1 = u := by
  simp [side,mb,and_assoc]
lemma mt : c ∈ turn G x u v ↔ Good G c ∧ c 0 = x ∧ c 1 = u ∧ c 13 = v := by
  simp [turn,ms,and_assoc]


structure Setup (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop where
  hd : ∀ x, G.degree x = 3
  hg : Girth G
  odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G
  full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty
  uniq : ∀ x u v, (turn G x u v).card ≤ 1
  h16 : ¬cycleGraph 16 ⊑ G
  h32 : ¬cycleGraph 32 ⊑ G

end Fourteen
end

section
/- Choosing the complementary arc changes the chosen endpoints at
both joints of a face. A seam is crossed exactly when the endpoints
differ after accounting for the orientation of the shared edge. -/
namespace Fourteen

def cost (s x y : Bool) : ℕ := if (s ^^ x ^^ y) then 1 else 0

def part (d : ℕ) (z : Bool) : ℕ := if z then 12-d else d

def valid (n : ℕ) := 18 ≤ n ∧ n%2=0 ∧ n ≠ 20 ∧ n ≠ 32

instance (n : ℕ) : Decidable (valid n) := by unfold valid; infer_instance

end Fourteen
end

section
/-
# Arithmetic for triangular and quadrangular rings of faces

Normalize each arc to its shorter choice. This toggles the orientation
bits of both seams incident to a reversed face. It suffices to check
lengths one through six, retaining all orientation bits.
-/
namespace Fourteen

private def bit (a : ℕ) := decide (6<a)
private def cut (a : ℕ) := if 6<a then 12-a else a

private lemma cut_bound {a : ℕ} (h : 1 ≤ a ∧ a ≤ 11) :
    1 ≤ cut a ∧ cut a ≤ 6 := by
  unfold cut
  split <;> omega

private lemma reversed {a : ℕ} (h : 1 ≤ a ∧ a ≤ 11) (i : Bool) :
    part (cut a) i = part a (bit a ^^ i) := by
  by_cases ha : 6<a
  · cases i <;> simp [cut,bit,ha,part]
    omega
  · cases i <;> simp [cut,bit,ha,part]

private lemma crossing : ∀ u a b i j : Bool,
    cost (u ^^ a ^^ b) i j = cost u (a ^^ i) (b ^^ j) := by decide

private def len3 (a b c : ℕ) (u v w i j k : Bool) :=
  part a i + cost u i j + (part b j + cost v j k) + (part c k + cost w k i)

private def len4 (a b c d : ℕ) (u v w z i j k l : Bool) :=
  part a i + cost u i j + (part b j + cost v j k) + (part c k + cost w k l) +
    (part d l + cost z l i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tri : ∀ a b c : Fin 6, ∀ u v w : Bool,
    (∀ i j k : Bool, valid (len3 (a.val+1) (b.val+1) (c.val+1) u v w i j k)) →
    False := by decide +kernel

theorem bad3 (a b c : ℕ) (u v w : Bool)
    (ha : 1 ≤ a ∧ a ≤ 11) (hb : 1 ≤ b ∧ b ≤ 11) (hc : 1 ≤ c ∧ c ≤ 11)
    (h : ∀ i j k : Bool, valid (part a i + cost u i j + (part b j + cost v j k) +
      (part c k + cost w k i))) : False := by
  have ha' := cut_bound ha
  have hb' := cut_bound hb
  have hc' := cut_bound hc
  apply tri ⟨cut a-1,by omega⟩ ⟨cut b-1,by omega⟩ ⟨cut c-1,by omega⟩
    (u ^^ bit a ^^ bit b) (v ^^ bit b ^^ bit c) (w ^^ bit c ^^ bit a)
  intro i j k
  simp only [len3,Nat.sub_add_cancel ha'.1,Nat.sub_add_cancel hb'.1,Nat.sub_add_cancel hc'.1,
    reversed ha,reversed hb,reversed hc,crossing]
  exact h _ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem square : ∀ b c d : Fin 6, ∀ u v w z : Bool,
    (∀ i j k l : Bool, valid (len4 1 (b.val+1) (c.val+1) (d.val+1) u v w z i j k l)) →
    5 ≤ b.val+1 ∧ c.val+1=3 ∧ 5 ≤ d.val+1 := by decide +kernel

theorem bad4 (a b c d : ℕ) (u v w z : Bool)
    (ha : 1 ≤ a ∧ a ≤ 11) (hb : 1 ≤ b ∧ b ≤ 11)
    (hc : 1 ≤ c ∧ c ≤ 11) (hd : 1 ≤ d ∧ d ≤ 11) (h1 : a=1 ∨ a=11)
    (h : ∀ i j k l : Bool, valid (part a i + cost u i j + (part b j + cost v j k) +
      (part c k + cost w k l) + (part d l + cost z l i))) :
    (5 ≤ b ∧ b ≤ 7) ∧ (c=3 ∨ c=9) ∧ 5 ≤ d ∧ d ≤ 7 := by
  have ht : cut a = 1 := by rcases h1 with rfl|rfl <;> rfl
  have hb' := cut_bound hb
  have hc' := cut_bound hc
  have hd' := cut_bound hd
  have hh : ∀ i j k l, valid (len4 1 (cut b) (cut c) (cut d)
      (u ^^ bit a ^^ bit b) (v ^^ bit b ^^ bit c) (w ^^ bit c ^^ bit d)
      (z ^^ bit d ^^ bit a) i j k l) := by
    intro i j k l
    rw [← ht]
    simp only [len4,reversed ha,reversed hb,reversed hc,reversed hd,crossing]
    exact h _ _ _ _
  have sq := square ⟨cut b-1,by omega⟩ ⟨cut c-1,by omega⟩ ⟨cut d-1,by omega⟩
  simp only [Nat.sub_add_cancel hb'.1,Nat.sub_add_cancel hc'.1,Nat.sub_add_cancel hd'.1] at sq
  have hs := sq _ _ _ _ hh
  unfold cut at hs
  split_ifs at hs <;> omega

end Fourteen
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen
variable {V : Type} {G : SimpleGraph V} {x y z : V} {m n : ℕ} {U W : Set V}

structure Trail (G : SimpleGraph V) (x y : V) (m : ℕ) (U : Set V) where
  f : ℕ → V
  src : f 0 = x
  dst : f m = y
  step : ∀ i, i < m → G.Adj (f i) (f (i+1))
  inj : ∀ i j, 0 < i → i < j → j ≤ m → f i ≠ f j
  mem : ∀ i, 0 < i → i ≤ m → f i ∈ U

def Trail.join (a : Trail G x y m U) (b : Trail G y z n W) (h : Disjoint U W) :
    Trail G x z (m+n) (U ∪ W) where
  f i := if i ≤ m then a.f i else b.f (i-m)
  src := by simp [a.src]
  dst := by
    by_cases hn : n=0
    · subst n
      simp [a.dst, ← b.dst, b.src]
    simp [hn,b.dst]
  step i hi := by
    by_cases h' : i < m
    · simp only [if_pos h'.le, if_pos (show i+1 ≤ m from h')]
      exact a.step _ h'
    by_cases e : i=m
    · subst i
      simpa [a.dst,b.src] using b.step 0 (by omega)
    simp only [if_neg (show ¬i ≤ m by omega),if_neg (show ¬i+1 ≤ m by omega)]
    rw [show i+1-m=i-m+1 by omega]
    exact b.step _ (by omega)
  inj i j hi hij hj := by
    split_ifs with h₁ h₂
    · exact a.inj _ _ hi hij h₂
    · exact fun e => Set.disjoint_left.mp h (a.mem _ hi h₁)
        (e.symm ▸ b.mem (j-m) (by omega) (by omega) : a.f i ∈ W)
    · omega
    · exact b.inj _ _ (by omega) (by omega) (by omega)
  mem i hi hi' := by
    split
    · exact Or.inl (a.mem _ hi ‹_›)
    · exact Or.inr (b.mem _ (by omega) (by omega))

lemma Trail.cycle [NeZero m] (a : Trail G x x m U) (hm : 1 < m) :
    ∃ q : Fin m → V, Injective q ∧ (∀ i, G.Adj (q i) (q (i+1))) ∧
      ∀ i, q i = a.f i.val := by
  have he : a.f m = a.f 0 := a.dst.trans a.src.symm
  have aux (i j : Fin m) (h : i.val < j.val) : a.f i.val ≠ a.f j.val := by
    by_cases hi : i.val=0
    · rw [hi,← he]
      exact (a.inj _ _ (by omega) j.isLt le_rfl).symm
    exact a.inj _ _ (by omega) h (by omega)
  refine ⟨fun i => a.f i.val, ?_, ?_, fun i => rfl⟩
  · intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (aux i j h e).elim
    · exact Fin.ext h
    · exact (aux j i h e.symm).elim
  · intro i
    have h := a.step _ i.isLt
    change G.Adj (a.f i.val) (a.f (i+1).val)
    rw [Fin.val_add, show (1 : Fin m).val = 1 from Nat.mod_eq_of_lt hm]
    by_cases hh : i.val+1 < m
    · rwa [Nat.mod_eq_of_lt hh]
    rw [show i.val+1=m by omega, Nat.mod_self, ← he]
    rwa [show i.val+1=m by omega] at h

lemma Trail.copy (a : Trail G x x m U) (hm : 1 < m) : cycleGraph m ⊑ G := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨q, h, g, _⟩ := a.cycle hm
  exact makeCycle q h g

lemma Trail.left (a : Trail G x y m U) (b : Trail G y z n W) (h : Disjoint U W)
    (i) (hi : i ≤ m) : (a.join b h).f i = a.f i := if_pos hi

lemma Trail.right (a : Trail G x y m U) (b : Trail G y z n W) (h : Disjoint U W)
    (i) (hi : 0 < i) : (a.join b h).f (m+i) = b.f i := by
  simp [Trail.join, Nat.ne_of_gt hi]

def rot (a : Ring V) (i : Fin 14) : Ring V := fun j => a (i+j)

lemma Good.rot {a : Ring V} (h : Good G a) (i : Fin 14) : Good G (rot a i) := by
  refine ⟨h.inj.comp (add_right_injective i), fun j => ?_⟩
  simpa [Fourteen.rot, add_assoc] using h.step (i+j)

def Good.arc {a : Ring V} (h : Good G a) (m : ℕ) (hm : m ≤ 13) (U : Set V)
    (hu : ∀ i : Fin 14, 1 ≤ i.val → i.val ≤ m → a i ∈ U) :
    Trail G (a 0) (a m) m U where
  f i := a i
  src := by simp
  dst := rfl
  step i _ := by simpa using h.step (i : Fin 14)
  inj i j _ hij hj he := by
    have ht := congrArg Fin.val (h.inj he)
    simp [Fin.val_natCast,Nat.mod_eq_of_lt (show i < 14 by omega),
      Nat.mod_eq_of_lt (show j < 14 by omega), hij.ne] at ht
  mem i hi hi' := by
    exact hu _ (by simpa [Fin.val_natCast,Nat.mod_eq_of_lt (show i < 14 by omega)])
      (by simpa [Fin.val_natCast,Nat.mod_eq_of_lt (show i < 14 by omega)])

end Fourteen
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen
variable {V : Type} {G : SimpleGraph V}

def free (a : Ring V) (i : Fin 14) : Set V :=
  {x | ∃ k, k ≠ i ∧ k ≠ i+1 ∧ a k = x}

structure Link (a b : Ring V) (i j : Fin 14) : Prop where
  edge : (a i=b j ∧ a (i+1)=b (j+1)) ∨ (a i=b (j+1) ∧ a (i+1)=b j)
  sep : Disjoint (Set.range a) (free b j)
  back : Disjoint (Set.range b) (free a i)

def Apart (a b : Ring V) := Disjoint (Set.range a) (Set.range b)

structure Fan (G : SimpleGraph V) (c : Ring V) (A : Fin 14 → Ring V) : Prop where
  gc : Good G c
  ga : ∀ i, Good G (A i)
  a0 : ∀ i, A i 0=c i
  a1 : ∀ i, A i 1=c (i+1)
  a2 : ∀ i, A i 2=A (i+1) 13
  ca : ∀ i, Link c (A i) i 0
  aa : ∀ i, Link (A i) (A (i+1)) 1 13
  far : ∀ i j, i ≠ j → i+1 ≠ j → j+1 ≠ i → Apart (A i) (A j)

structure Outer (G : SimpleGraph V) (c : Ring V) (A : Fin 14 → Ring V)
    (i : Fin 14) (x : Ring V) : Prop where
  gx : Good G x
  x0 : x 0 = A i 2
  x1 : x 1 = A i 3
  x13 : x 13 = A (i+1) 12
  left : Link (A i) x 2 0
  right : Link (A (i+1)) x 12 13
  out : Apart c x
  far : ∀ j, j ≠ i → j ≠ i+1 → j ≠ i+7 → j ≠ i+8 → Apart (A j) x
  one : Apart (A (i+7)) x ∨ Apart (A (i+8)) x

end Fourteen
end

section
open SimpleGraph Function Finset
open Fin.NatCast
namespace Fourteen
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {i j k l : Fin 14}

def gap (i j : Fin 14) := (j-i-1).val
abbrev Wide (i j : Fin 14) := 1 ≤ gap i j ∧ gap i j ≤ 11

lemma Apart.symm (h : Apart a b) : Apart b a := Disjoint.symm h
lemma Link.symm (h : Link a b i j) : Link b a j i := by
  refine ⟨?_, h.back,h.sep⟩
  rcases h.edge with ⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨u.symm,v.symm⟩
  · exact .inr ⟨v.symm,u.symm⟩

lemma Link.lmem (h : Link a b i j) : a i ∈ Set.range b := by
  rcases h.edge with ⟨u,_⟩|⟨u,_⟩ <;> exact ⟨_,u.symm⟩

lemma Link.rmem (h : Link a b i j) : a (i+1) ∈ Set.range b := by
  rcases h.edge with ⟨_,v⟩|⟨_,v⟩ <;> exact ⟨_,v.symm⟩

lemma Link.hit (h : Link a b i j) (hk : a k ∈ Set.range b) : k=i ∨ k=i+1 := by
  by_contra! he
  exact Set.disjoint_left.mp h.back hk ⟨k,he.1,he.2,rfl⟩

lemma Link.ne (h : Link a b i j) : ¬ Set.range a ⊆ Set.range b := by
  intro he
  have aux : ∀ i : Fin 14, ¬(i+2=i ∨ i+2=i+1) := by decide
  exact aux i (h.hit (he ⟨i+2,rfl⟩))

lemma Link.wide (h : Link a b i j) (f : Link a c k l) (ha : Apart b c) : Wide i k := by
  have h₁ (hi : k=i ∨ k=i+1) : False := by
    exact Set.disjoint_left.mp ha (by rcases hi with rfl|rfl; exact h.lmem;exact h.rmem) f.lmem
  have h₂ (hi : k+1=i) : False := by
    exact Set.disjoint_left.mp ha (show a (k+1) ∈ Set.range b by rw [hi]; exact h.lmem) f.rmem
  exact (by decide : ∀ i k : Fin 14, ¬ (k=i ∨ k=i+1) → k+1 ≠ i → Wide i k) i k h₁ h₂

lemma Link.free_disj (h : Link a b i j) (k : Fin 14) : Disjoint (free a k) (free b j) :=
  Disjoint.mono_left (show free a k ⊆ Set.range a from fun _ ⟨r,_,_,he⟩ => ⟨r,he⟩) h.sep

lemma Apart.free_disj (h : Apart a b) (i j : Fin 14) : Disjoint (free a i) (free b j) :=
  Disjoint.mono (show free a i ⊆ Set.range a from fun _ ⟨r,_,_,he⟩ => ⟨r,he⟩)
    (show free b j ⊆ Set.range b from fun _ ⟨r,_,_,he⟩ => ⟨r,he⟩) h

lemma range_rot (a : Ring V) (i : Fin 14) : Set.range (rot a i) = Set.range a := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩; exact ⟨i+j,rfl⟩
  · rintro ⟨j,rfl⟩; exact ⟨j-i, by simp [rot]⟩

lemma range_rev (a : Ring V) : Set.range (rev a) = Set.range a := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩; exact ⟨1-j,rfl⟩
  · rintro ⟨j,rfl⟩; exact ⟨1-j, by simp [rev]⟩

variable [Fintype V] [DecidableRel G.Adj]
lemma Setup.byturn (S : Setup G) (ha : Good G a) (hb : Good G b)
    (h0 : a 0=b 0) (h1 : a 1=b 1) (h13 : a 13=b 13) : a=b :=
  card_le_one.mp (S.uniq (b 0) (b 1) (b 13))
    _ (mt.mpr ⟨ha,h0,h1,h13⟩) _ (mt.mpr ⟨hb,rfl,rfl,rfl⟩)

lemma Setup.align (S : Setup G) (ha : Good G a) (hb : Good G b)
    (h0 : a 0=b 0) (h1 : a 1=b 1) (hne : a ≠ b) : Link a b 0 0 := by
  have h13 : a 13 ≠ b 13 := fun he => hne (S.byturn ha hb h0 h1 he)
  have h2 : a 2 ≠ b 2 := by
    intro he
    have hh := S.byturn ha.rev hb.rev h1 h0 he
    exact h13 (congrFun hh 2)
  refine ⟨.inl ⟨h0,h1⟩,Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_⟩
  · rintro _ ⟨i,rfl⟩ ⟨j,hj,hj',e⟩
    exact (hb.separate ha S.hg h0.symm h1.symm h2.symm h13.symm j i e).elim hj hj'
  · rintro _ ⟨i,rfl⟩ ⟨j,hj,hj',e⟩
    exact (ha.separate hb S.hg h0 h1 h2 h13 j i e).elim hj hj'

omit [Fintype V] [DecidableRel G.Adj] in
lemma Link.unrot (h : Link (rot a i) (rot b j) 0 0) : Link a b i j := by
  refine ⟨by simpa [rot] using h.edge,Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_⟩
  · rintro _ ⟨k,rfl⟩ ⟨l,hl,hl',e⟩
    exact Set.disjoint_left.mp h.sep (show a k ∈ Set.range (rot a i) by rw [range_rot];exact ⟨_,rfl⟩)
      ⟨l-j,sub_ne_zero.mpr hl,fun f => hl' (sub_eq_iff_eq_add'.mp f),by simpa [rot]⟩
  · rintro _ ⟨k,rfl⟩ ⟨l,hl,hl',e⟩
    exact Set.disjoint_left.mp h.back (show b k ∈ Set.range (rot b j) by rw [range_rot];exact ⟨_,rfl⟩)
      ⟨l-i,sub_ne_zero.mpr hl,fun f => hl' (sub_eq_iff_eq_add'.mp f),by simpa [rot]⟩

lemma Setup.ofEdge (S : Setup G) (ha : Good G a) (hb : Good G b)
    (hne : ¬ Set.range a ⊆ Set.range b)
    (he : (a i=b j ∧ a (i+1)=b (j+1)) ∨ (a i=b (j+1) ∧ a (i+1)=b j)) :
    Link a b i j := by
  apply Link.unrot
  rcases he with ⟨e,f⟩ | ⟨e,f⟩
  · refine S.align (ha.rot i) (hb.rot j) (by simpa [rot]) f (fun h => hne ?_)
    rw [← range_rot a i, h,range_rot]
  · have h := S.align (ha.rot i) (hb.rot j).rev (by simpa [rot,rev]) (by simpa [rot,rev])
      (fun h => hne (by rw [← range_rot a i,h,range_rev,range_rot]))
    refine ⟨.inr ⟨by simpa [rot],by simpa [rot]⟩,Set.disjoint_left.mpr ?_,by simpa [range_rev] using h.back⟩
    rintro _ hk ⟨l,hl,hl',rfl⟩
    exact Set.disjoint_left.mp h.sep hk
      ⟨1-l,sub_ne_zero.mpr (Ne.symm hl'),fun f => hl (by simpa using f),by simp [rev]⟩

lemma Setup.contact (S : Setup G) (ha : Good G a) (hb : Good G b)
    (hne : ¬ Set.range a ⊆ Set.range b) (h : ¬ Apart a b) : ∃ i j, Link a b i j := by
  unfold Apart at h
  rw [Set.not_disjoint_iff] at h
  obtain ⟨_,⟨i,rfl⟩,⟨j,e⟩⟩ := h
  have g : G.Adj (a i) (b (j+1)) := e ▸ hb.step j
  have t : G.Adj (a i) (b (j-1)) := by rw [← e];simpa using (hb.step (j-1)).symm
  by_cases h₁ : a (i+1) = b (j+1)
  · exact ⟨i,j,S.ofEdge ha hb hne (.inl ⟨e.symm,h₁⟩)⟩
  by_cases h₂ : a (i+1) = b (j-1)
  · exact ⟨i,j-1,S.ofEdge ha hb hne (.inr ⟨by simpa using e.symm,h₂⟩)⟩
  have ne : ∀ x : Fin 14, x+1 ≠ x-1 := by decide
  rcases three S.hd (ha.step i) g t (show G.Adj (a i) (a (i-1)) by simpa using
    (ha.step (i-1)).symm) h₁ h₂ (hb.inj.ne (ne _)) with f|f|f
  · exact (ha.inj.ne (ne i).symm f).elim
  · exact ⟨i-1,j,S.ofEdge ha hb hne (.inr ⟨f,by simpa using e.symm⟩)⟩
  · exact ⟨i-1,j-1,S.ofEdge ha hb hne (.inl ⟨f,by simpa using e.symm⟩)⟩

end Fourteen
end

section
/-
# Two arms cannot meet too early

Adapted from the decagon fork argument by @janusnode. If a path branches
off a tetradecagon, a 14-edge return following two edges of that face
would violate turn uniqueness. Lengths 15 and 16 are excluded separately.
-/

namespace Fourteen.Extension
open SimpleGraph Function Finset
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
variable {a : Ring V}

/-- A closed nonbacktracking path of length from 14 through 16 cannot
agree with a face on its initial turn and differ on its closing edge. -/
private theorem closed (S : Setup G) (ha : Good G a) {n : ℕ} {f : ℕ → V}
    (hp : Path G f n) (he : f n=f 0) (hl : 14 ≤ n) (hu : n ≤ 16)
    (h0 : f 0=a 0) (h1 : f 1=a 1) (h2 : f 2=a 2) (hd : f (n-1)≠a 13)
    (hn : f (n-1)≠f 1) : False := by
  have : NeZero n := ⟨by omega⟩
  let c := fun i : Fin n => f i.val
  have red (k : ℕ) (hk : k ≤ n) : f (k%n) = f k := by
    rcases hk.eq_or_lt with rfl|h
    · rw [Nat.mod_self,he]
    · rw [Nat.mod_eq_of_lt h]
  have hs (i : Fin n) : G.Adj (c i) (c (i+1)) := by
    dsimp only [c]
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<n by omega),red _ (by omega)]
    exact hp.step _ i.isLt
  have ht (i : Fin n) : c i ≠ c (i+2) := by
    dsimp only [c]
    rw [Fin.val_add,show (2:Fin n).val=2 from Nat.mod_eq_of_lt (by omega : 2<n)]
    by_cases hi : i.val+2 ≤ n
    · rw [red _ hi]
      exact hp.nb _ (by omega)
    rw [show i.val+2 = 1+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 1<n),
      show i.val=n-1 by omega]
    exact hn
  have hi := shortRing S.hg c hs ht (by interval_cases n <;> decide)
  rcases (show n=14 ∨ n=15 ∨ n=16 by omega) with rfl|rfl|rfl
  · have hc : Good G c := ⟨hi,hs⟩
    have heq : shift c = shift a :=
      card_le_one.mp (S.uniq (a 1) (a 2) (a 0))
        _ (mt.mpr ⟨hc.shift,h1,h2,h0⟩) _ (mt.mpr ⟨ha.shift,rfl,rfl,rfl⟩)
    exact hd (congrFun heq 12)
  · exact S.odd 7 (by decide) (makeCycle _ hi hs)
  · exact S.h16 (makeCycle _ hi hs)

private theorem distinct (S : Setup G) (ha : Good G a) {q : ℕ → V} {n m : ℕ}
    (hq : Path G q n) (h0 : q 0=a 0) (h1 : q 1≠a 1) (h13 : q 1≠a 13)
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hl : m+n ≤ 16)
    (hd : a ((m-1 : ℕ) : Fin 14) ≠ q (n-1)) : a (m : Fin 14) ≠ q n := by
  intro he
  have hp := ha.path m
  have hor : a (↑(0 : ℕ) : Fin 14) = q 0 := by simpa using h0.symm
  have hdir : a (↑(1 : ℕ) : Fin 14) ≠ q 1 := by simpa using h1.symm
  have hbig : 14 ≤ m+n := by
    by_contra! h
    exact Path.fork S.hg hp hq hor hdir (by omega) hn h he
  let f := fun k => if k ≤ m then a (k : Fin 14) else q (m+n-k)
  have left (k : ℕ) (hk : k ≤ m) : f k=a (k : Fin 14) := if_pos hk
  have right (k : ℕ) (hk : m≤k) : f k=q (m+n-k) := by
    rcases hk.eq_or_lt with rfl|hlt
    · rw [left _ le_rfl,Nat.add_sub_cancel_left]
      exact he
    · exact if_neg (not_le.mpr hlt)
  have hf : Path G f (m+n) := by
    constructor
    · intro k hk
      by_cases h : k < m
      · rw [left k h.le,left _ h]
        exact hp.step _ h
      · rw [right k (by omega),right (k+1) (by omega),
          show m+n-k=m+n-(k+1)+1 by omega]
        exact (hq.step _ (by omega)).symm
    · intro k hk
      by_cases h : k+2 ≤ m
      · rw [left k (by omega),left _ h]
        exact hp.nb _ (by omega)
      by_cases h' : m≤k
      · rw [right k h',right (k+2) (by omega),
          show m+n-k=m+n-(k+2)+2 by omega]
        exact (hq.nb _ (by omega)).symm
      rw [left k (by omega),right (k+2) (by omega),show k=m-1 by omega,
        show m+n-(m-1+2)=n-1 by omega]
      exact hd
  have eh : f (m+n)=f 0 := by
    rw [right _ (by omega),left _ (by omega),Nat.sub_self]; exact hor.symm
  have elast : f (m+n-1) = q 1 := by
    rw [right _ (by omega),show m+n-(m+n-1)=1 by omega]
  apply closed S ha hf eh hbig hl
  · exact left 0 (by omega)
  · exact left 1 (by omega)
  · exact left 2 (by omega)
  · rw [elast]; exact h13
  · rw [elast,left 1 (by omega)]; exact h1

theorem fork16 (S : Setup G) (ha : Good G a) {q : ℕ → V} {n m : ℕ}
    (hq : Path G q n) (h0 : q 0=a 0) (h1 : q 1≠a 1) (h13 : q 1≠a 13)
    (hm : 3 ≤ m) (hn : 2 ≤ n) (hl : m+n ≤ 16) : a (m : Fin 14) ≠ q n := by
  apply distinct S ha hq h0 h1 h13 (by omega) (by omega) hl
  have cut : Path G q (n-1) :=
    ⟨fun i hi => hq.step _ (by omega),fun i hi => hq.nb _ (by omega)⟩
  apply distinct S ha cut h0 h1 h13 (by omega) (by omega) (by omega)
  have prev : Path G q (n-1-1) :=
    ⟨fun i hi => hq.step _ (by omega),fun i hi => hq.nb _ (by omega)⟩
  by_cases h : n=2
  · rw [h]
    intro hh
    apply (ha.path (m-1-1)).ne S.hg (by omega) (by omega)
    simpa using (hh.trans h0).symm
  exact Path.fork S.hg (ha.path (m-1-1)) prev (by simpa using h0.symm)
    (by simpa using h1.symm) (by omega) (by omega) (by omega)

end Fourteen.Extension
end

section
/-
# Extending a twenty-cycle

A twenty-cycle that follows three consecutive edges of a face can
be enlarged by twelve. Across the middle edge take the other face.
At either end this face leaves the twenty-cycle immediately. An extra
contact would close a walk of length at most sixteen on one side,
contradicting girth, turn uniqueness or one of the forbidden lengths.
-/
namespace Fourteen
open SimpleGraph Function Finset
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {a : Ring V}
namespace Extension

structure Twenty (G : SimpleGraph V) (p : Fin 20 → V) : Prop where
  inj : Injective p
  step : ∀ i, G.Adj (p i) (p (i+1))

variable {p : Fin 20 → V}
lemma Twenty.mirror (h : Twenty G p) (o : Fin 20) :
    Twenty G (fun i => p (o-i)) := by
  refine ⟨h.inj.comp sub_right_injective,fun i => ?_⟩
  have hs := h.step (o-(i+1))
  rw [show o-(i+1)+1=o-i by abel] at hs
  exact hs.symm

lemma Twenty.path (h : Twenty G p) (n : ℕ) : Path G (fun i => p (i : Fin 20)) n := by
  constructor
  · intro i _
    simpa using h.step (i : Fin 20)
  · intro i _ he
    have := h.inj he
    simp at this

variable [Fintype V] [DecidableRel G.Adj]

lemma near (S : Setup G) (ha : Good G a) (hp : Twenty G p)
    (h0 : p 0=a 0) (h13 : p 19=a 13) (h1 : p 1≠a 1)
    (i : Fin 14) (j : Fin 20) (hi : 0 < i.val) (hj : 0 < j.val)
    (hl : i.val+j.val≤16) : a i ≠ p j := by
  intro he
  have low : 14 ≤ i.val+j.val := by
    by_contra! h
    apply Path.fork S.hg (ha.path i.val) (hp.path j.val)
      (by simpa using h0.symm) (by simpa using h1.symm) hi hj h
    simpa using he
  have low' : 14 ≤ i.val+(20-j.val) := by
    by_contra! h
    apply Path.fork S.hg (ha.path i.val) ((hp.mirror 0).path (20-j.val))
      (by simpa using h0.symm) _ hi (by omega) h
    · have hj' : (0 : Fin 20) - ↑(20-j.val : ℕ) = j :=
        (by decide : ∀ t : Fin 20, 0 - ↑(20-t.val : ℕ) = t) j
      simpa only [hj',Fin.cast_val_eq_self] using he
    · change a 1 ≠ p 19
      rw [h13]
      exact ha.inj.ne (by decide)
  have hle : i.val ≤ j.val := by
    by_contra! h
    apply Path.fork S.hg (ha.flip.path (14-i.val)) (hp.path j.val)
      (by simpa [flip] using h0.symm) _ (by omega) hj (by omega)
    · have hi' : -(↑(14-i.val : ℕ) : Fin 14) = i :=
        (by decide : ∀ t : Fin 14, -(↑(14-t.val : ℕ) : Fin 14) = t) i
      simpa only [flip,hi',Fin.cast_val_eq_self] using he
    · change a 13 ≠ p 1
      rw [← h13]
      exact hp.inj.ne (by decide)
  apply fork16 S ha (hp.path j.val) (by simpa using h0) (by simpa using h1)
    (by change p 1 ≠ a 13; rw [← h13]; exact hp.inj.ne (by decide))
    (by omega : 3 ≤ i.val) (by omega) hl
  simpa using he

lemma apart (S : Setup G) (ha : Good G a) (hp : Twenty G p)
    (h0 : p 0=a 0) (h13 : p 19=a 13) (h1 : p 1≠a 1) (h12 : p 18≠a 12)
    (i : Fin 14) (j : Fin 20) (hi : 0 < i.val) (hj : j.val<19) : a i ≠ p j := by
  by_cases h : j=0
  · rw [h,h0]
    exact ha.inj.ne (by omega)
  by_cases h' : i=13
  · rw [h',← h13]
    exact hp.inj.ne (by omega)
  by_cases hl : i.val+j.val ≤ 16
  · exact near S ha hp h0 h13 h1 i j hi (by omega) hl
  have hr : Good G (fun t => a (13-t)) := by
    refine ⟨ha.inj.comp sub_right_injective,fun k => ?_⟩
    have hs := ha.step (13-(k+1))
    rw [show 13-(k+1)+1=13-k by abel] at hs
    exact hs.symm
  have ei := (by decide : ∀ t : Fin 14, (13-t).val=13-t.val) i
  have ej := (by decide : ∀ t : Fin 20, (19-t).val=19-t.val) j
  have hne := near S hr (hp.mirror 19) h13 h0 h12 (13-i) (19-j)
    (by omega) (by omega) (by omega)
  simpa only [sub_sub_cancel] using hne

lemma detour (S : Setup G) (ha : Good G a) (hp : Twenty G p)
    (h0 : p 0=a 0) (h13 : p 19=a 13) (h1 : p 1≠a 1) (h12 : p 18≠a 12) :
    False := by
  let U := {v | ∃ i : Fin 14, 0 < i.val ∧ a i=v}
  let W := {v | ∃ i : Fin 20, i.val<19 ∧ p i=v}
  have dis : Disjoint U W := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,he⟩
    exact apart S ha hp h0 h13 h1 h12 i j hi hj he.symm
  let A := ha.arc 13 (by decide) U (fun i hi _ => ⟨i,hi,rfl⟩)
  let B : Trail G (a 13) (a 0) 19 W := {
    f := fun i => p (19 - (i : Fin 20))
    src := by simpa using h13
    dst := by simpa using h0
    step := fun i hi => ((hp.mirror 19).path 19).step _ hi
    inj := by
      intro i j _ hij hj he
      have hh := congrArg Fin.val ((hp.mirror 19).inj he)
      simp [Fin.val_natCast,Nat.mod_eq_of_lt (show i < 20 by omega),
        Nat.mod_eq_of_lt (show j < 20 by omega),hij.ne] at hh
    mem := by
      intro i hi hi'
      refine ⟨19 - (i : Fin 20),?_,rfl⟩
      rw [(by decide : ∀ t : Fin 20, (19-t).val=19-t.val) (i : Fin 20),
        Fin.val_natCast,Nat.mod_eq_of_lt (show i<20 by omega)]
      omega }
  exact S.h32 ((A.join B dis).copy (by decide))

end Extension

variable [Fintype V] [DecidableRel G.Adj]

theorem Setup.no20 (S : Setup G) (q : Fin 20 → V) (hi : Injective q)
    (hs : ∀ i, G.Adj (q i) (q (i+1))) {c : Ring V} (hc : Good G c)
    (ha : ∀ i : Fin 4, c i.val = q i.val) : False := by
  obtain ⟨x,hx,hx0,hx2⟩ := fourth S.hd ((hs 0).symm) (hs 1) (hi.ne (by decide))
  obtain ⟨a,hm⟩ := S.full (q 1) x (q 2) hx (hs 1) hx2.symm
  obtain ⟨hgood,e0,e1,e13⟩ := mt.mp hm
  have hq : Extension.Twenty G q := ⟨hi,hs⟩
  apply Extension.detour S hgood (hq.mirror 1) e0.symm e13.symm
  · exact fun e => hx0 (e.trans e1)
  · intro he
    change q 3 = a 12 at he
    have eq : shift (flip a) = shift (shift c) :=
      card_le_one.mp (S.uniq (q 2) (q 3) (q 1))
        _ (mt.mpr ⟨hgood.flip.shift,e13,he.symm,e0⟩)
        _ (mt.mpr ⟨hc.shift.shift,ha 2,ha 3,ha 1⟩)
    have ep : a 1 = c 0 := congrFun eq 12
    exact hx0 ((show c 0 = q 0 from ha 0).symm.trans (ep.symm.trans e1))

end Fourteen
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {i j k l : Fin 14}
  {x y z : V} {m n : ℕ} {U W : Set V}

structure Block (G : SimpleGraph V) (a : Ring V) (i : Fin 14) (x y : V) (m : ℕ)
    extends Trail G x y m (free a i) where
  len : 1 ≤ m ∧ m ≤ 12
  runs : ∃ f : Ring V, Good G f ∧ Set.range f = Set.range a ∧ ∀ t, t ≤ m → toTrail.f t=f t

def port (a : Ring V) (i : Fin 14) (x : Bool) := if x then a i else a (i+1)
def run (a : Ring V) (i : Fin 14) (x : Bool) :=
  if x then flip (rot a i) else rot a (i+1)

lemma Good.run {a : Ring V} (g : Good G a) (i : Fin 14) (x : Bool) : Good G (run a i x) := by
  cases x
  · exact g.rot _
  · exact (g.rot _).flip

lemma run_range (a : Ring V) (i : Fin 14) (x : Bool) : Set.range (run a i x)=Set.range a := by
  cases x
  · exact range_rot _ _
  change Set.range (flip (rot a i))=Set.range a

  ext v
  constructor
  · rintro ⟨j,rfl⟩; exact ⟨i + -j,rfl⟩
  · rintro ⟨j,rfl⟩; exact ⟨i-j,by simp [flip,rot]⟩

lemma run_free (a : Ring V) (i : Fin 14) (x : Bool) (r : Fin 14)
    (h : 1 ≤ r.val) (h' : r.val ≤ 12) : run a i x r ∈ free a i := by
  cases x
  · have u := (by decide : ∀ i r : Fin 14, 1 ≤ r.val → r.val ≤ 12 →
      i+1+r ≠ i ∧ i+1+r ≠ i+1) i r h h'
    exact ⟨_,u.1,u.2,rfl⟩
  · have u := (by decide : ∀ i r : Fin 14, 1 ≤ r.val → r.val ≤ 12 →
      i+ -r ≠ i ∧ i+ -r ≠ i+1) i r h h'
    exact ⟨_,u.1,u.2,rfl⟩

lemma run_end (a : Ring V) (i j : Fin 14) (x y : Bool) (h : Wide i j) :
    run a i x (↑(part (gap i j) x) + if y then 1 else 0) = port a j (!(x ^^ y)) := by
  cases x <;> cases y <;> apply congrArg a
  · exact (by decide : ∀ i j : Fin 14, i+1+((↑(gap i j) : Fin 14)+0)=j) i j
  · exact (by decide : ∀ i j : Fin 14, i+1+((↑(gap i j) : Fin 14)+1)=j+1) i j
  · exact (by decide : ∀ i j : Fin 14, Wide i j →
      i+ -((↑(12-gap i j) : Fin 14)+0)=j+1) i j h
  · exact (by decide : ∀ i j : Fin 14, Wide i j →
      i+ -((↑(12-gap i j) : Fin 14)+1)=j) i j h

lemma Link.sign (h : Link a b j k) :
    ∃ s : Bool, ∀ x y : Bool, port a j (!(x ^^ (s ^^ x ^^ y))) = port b k y := by
  rcases h.edge with ⟨e,f⟩|⟨e,f⟩
  · exact ⟨true, by intro x y;cases x <;> cases y <;> first | exact e | exact f⟩
  · exact ⟨false, by intro x y;cases x <;> cases y <;> first | exact e | exact f⟩

lemma Link.block (h : Link a b j k) (ga : Good G a) (w : Wide i j) :
    ∃ s : Bool, ∀ x y : Bool, Nonempty (Block G a i (port a i x) (port b k y)
      (part (gap i j) x + cost s x y)) := by
  obtain ⟨s,hs⟩ := h.sign
  refine ⟨s,fun x y => ?_⟩
  let m := part (gap i j) x + cost s x y
  have hm : 1 ≤ m ∧ m ≤ 12 := by
    unfold m part cost
    unfold Wide at w
    split_ifs <;> omega
  have ge := ga.run i x
  have he : run a i x (m : Fin 14)=port b k y := by
    unfold m cost
    rw [Nat.cast_add, apply_ite (fun n : ℕ => (n : Fin 14)),Nat.cast_one,Nat.cast_zero]
    exact (run_end a i j x _ w).trans (hs x y)
  have hz : run a i x 0=port a i x := by cases x <;> simp [run,port,rot,flip]
  rw [← he, ← hz]
  exact ⟨⟨ge.arc m (by omega) (free a i)
    (fun r hr hr' => run_free a i x r hr (by omega)),hm,
      _,ge,run_range a i x,fun _ _ => rfl⟩⟩

variable [Fintype V] [DecidableRel G.Adj]
lemma Setup.long (S : Setup G) (p : Block G a i x y m) (q : Trail G y x n U)
    (hd : Disjoint (free a i) U) (hn : 1 ≤ n) (hl : 3 ≤ m)
    (h : q.f 1 ∉ Set.range a) : valid (m+n) := by
  let t := p.toTrail.join q hd
  obtain ⟨f,gf,r,runf⟩ := p.runs
  have hi : ∀ i, i ≤ m → t.f i = f i :=
    fun i hi => (p.toTrail.left q hd i hi).trans (runf _ hi)
  have lo : 14 ≤ m+n := by
    by_contra! hh
    exact S.hg _ (by omega) hh (t.copy (by omega))
  have ne : m+n ≠ 14 := by
    intro eq
    have q14 : ∃ g : Ring V, Good G g ∧ ∀ i, g i = t.f i.val := by
      have aux {k : ℕ} (e : k = 14) (t : Trail G x x k (free a i ∪ U)) :
          ∃ g : Ring V, Good G g ∧ ∀ i, g i=t.f i.val := by
        subst k
        obtain ⟨g,hg,adj,he⟩ := t.cycle (by decide)
        exact ⟨g,⟨hg,adj⟩,he⟩
      exact aux eq t
    obtain ⟨g,hg,e⟩ := q14
    have eg : g=f := by
      have ex : ∀ i : Fin 14, i.val ≤ m → g i = f i := by
        intro i ih
        simpa [e] using hi i.val ih
      have eq' := S.byturn hg.shift gf.shift (ex 1 (show 1 ≤ m by omega))
        (ex 2 (show 2 ≤ m by omega)) (ex 0 (show 0 ≤ m by omega))
      funext i
      simpa [shift] using congrFun eq' (i-1)
    have le := p.len
    have e' : g ((m+1 : ℕ) : Fin 14) = q.f 1 := by
      rw [e,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
      exact p.toTrail.right q hd 1 (by decide)
    exact h (by rw [← e',eg,← r];exact ⟨_,rfl⟩)
  have h20 : m+n ≠ 20 := by
    intro eq
    have q20 : ∃ g : Fin 20 → V, Injective g ∧ (∀ i, G.Adj (g i) (g (i+1))) ∧
        ∀ i, g i=t.f i.val := by
      have aux {k : ℕ} (e : k = 20) (t : Trail G x x k (free a i ∪ U)) :
          ∃ g : Fin 20 → V, Injective g ∧ (∀ i, G.Adj (g i) (g (i+1))) ∧
            ∀ i, g i=t.f i.val := by subst k;exact t.cycle (by decide)
      exact aux eq t
    obtain ⟨g,hg,adj,e⟩ := q20
    apply S.no20 _ hg adj gf
    intro k
    rw [e,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    exact (hi k.val (by omega)).symm
  have hc := t.copy (by omega)
  have nodd : (m+n)%2=0 := by
    by_contra hn'
    exact S.odd ((m+n)/2) (by omega) (by rwa [show 2*((m+n)/2)+1=m+n by omega])
  have h16 : m+n ≠ 16 := fun e => S.h16 (e ▸ hc)
  have h32 : m+n ≠ 32 := fun e => S.h32 (e ▸ hc)
  unfold valid
  omega

end Fourteen
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen
variable {V : Type} {G : SimpleGraph V} {a b c d : Ring V} {i j k l i' j' k' l' : Fin 14}
  {x y z w : V} {m n r s : ℕ} {U : Set V}

lemma Wide.test (h : Wide i j) : i ≠ j ∧ i ≠ j+1 ∧ j ≠ i+1 :=
  (by decide : ∀ i j, Wide i j → i ≠ j ∧ i ≠ j+1 ∧ j ≠ i+1) i j h

lemma Wide.symm (h : Wide i j) : Wide j i :=
  (by decide : ∀ i j, Wide i j → Wide j i) i j h

lemma Link.exclusive (ab : Link a b i' j) (ac : Link a c i k')
    (h : Wide i i') (t : Fin 14) (u : t=j ∨ t=j+1) : b t ∉ Set.range c := by
  have e : b t = a i' ∨ b t = a (i'+1) := by
    rcases u with rfl|rfl <;> rcases ab.edge with ⟨h1,h2⟩|⟨h1,h2⟩ <;> first | exact .inl h1.symm | exact .inr h2.symm
  rcases h.test with ⟨e₁,e₂,e₃⟩
  rcases e with e|e <;> rw [e] <;> intro f
  · exact (ac.hit f).elim e₁.symm e₃
  · exact (ac.hit f).elim e₂.symm (fun g => e₁ (add_right_cancel g).symm)

lemma Link.shiftWide (ab : Link a b i' j) (bc : Link b c j' k) (ca : Link c a k' i)
    (h : Wide i i') : Wide j j' := by
  apply (by decide : ∀ j j', ¬ (j'=j ∨ j'=j+1) → j'+1 ≠ j → Wide j j') j j'
  · exact fun he => ab.exclusive ca.symm h j' he bc.lmem
  · exact fun he => ab.exclusive ca.symm h (j'+1) (.inl he) bc.rmem

variable [Fintype V] [DecidableRel G.Adj]
lemma Setup.measure (S : Setup G)
    (p : Block G a i x y m) (q : Block G b j y z n) (t : Trail G z x r U)
    (ab : Link a b i' j) (du : Disjoint (free a i) U) (dv : Disjoint (free b j) U)
    (hr : 0 < r) : 14 ≤ m+n+r ∧ (3 ≤ m → valid (m+n+r)) := by
  let qt := q.toTrail.join t dv
  have dh : Disjoint (free a i) (free b j ∪ U) :=
    Set.disjoint_union_right.mpr ⟨ab.free_disj i,du⟩
  have hm := p.len
  have hn := q.len
  rw [Nat.add_assoc]
  constructor
  · by_contra! hh
    exact S.hg _ (by omega) hh ((p.toTrail.join qt dh).copy (by omega))
  · intro h
    apply S.long p qt dh (by omega) h
    rw [show qt.f 1 = q.f 1 from q.toTrail.left t dv 1 hn.1]
    exact fun he => Set.disjoint_left.mp ab.sep he (q.mem 1 (by decide) hn.1)

lemma Setup.triLen (S : Setup G) (ab : Link a b i' j) (bc : Link b c j' k)
    (ca : Link c a k' i) (p : Block G a i x y m) (q : Block G b j y z n)
    (t : Block G c k z x r) : valid (m+n+r) := by
  have A := S.measure p q t.toTrail ab (ca.free_disj k).symm (bc.free_disj _) t.len.1
  have B := S.measure q t p.toTrail bc (ab.free_disj i).symm (ca.free_disj _) p.len.1
  have C := S.measure t p q.toTrail ca (bc.free_disj j).symm (ab.free_disj _) q.len.1
  rw [show n+r+m=m+n+r by omega] at B
  rw [show r+m+n=m+n+r by omega] at C
  rcases (show 3 ≤ m ∨ 3 ≤ n ∨ 3 ≤ r by omega) with h|h|h
  · exact A.2 h
  · exact B.2 h
  · exact C.2 h

lemma Setup.sqAux (S : Setup G) (ab : Link a b i' j) (bc : Link b c j' k)
    (cd : Link c d k' l) (da : Link d a l' i) (ac : Apart a c) (bd : Apart b d)
    (p : Block G a i x y m) (q : Block G b j y z n) (t : Block G c k z w r)
    (u : Block G d l w x s) : 14 ≤ m+n+r+s ∧ (3 ≤ m → valid (m+n+r+s)) := by
  rw [Nat.add_assoc (m+n)]
  exact S.measure p q (t.toTrail.join u.toTrail (cd.free_disj k)) ab
    (Set.disjoint_union_right.mpr ⟨ac.free_disj _ _,(da.free_disj l).symm⟩)
    (Set.disjoint_union_right.mpr ⟨bc.free_disj _,bd.free_disj _ _⟩)
    (Nat.add_pos_left t.len.1 _)

lemma Setup.sqLen (S : Setup G) (ab : Link a b i' j) (bc : Link b c j' k)
    (cd : Link c d k' l) (da : Link d a l' i) (ac : Apart a c) (bd : Apart b d)
    (p : Block G a i x y m) (q : Block G b j y z n) (t : Block G c k z w r)
    (u : Block G d l w x s) : valid (m+n+r+s) := by
  have A := S.sqAux ab bc cd da ac bd p q t u
  have B := S.sqAux bc cd da ab bd ac.symm q t u p
  have C := S.sqAux cd da ab bc ac.symm bd.symm t u p q
  have D := S.sqAux da ab bc cd bd.symm ac u p q t
  rw [show n+r+s+m=m+n+r+s by omega] at B
  rw [show r+s+m+n=m+n+r+s by omega] at C
  rw [show s+m+n+r=m+n+r+s by omega] at D
  rcases (show 3 ≤ m ∨ 3 ≤ n ∨ 3 ≤ r ∨ 3 ≤ s by omega) with h|h|h|h
  · exact A.2 h
  · exact B.2 h
  · exact C.2 h
  · exact D.2 h

lemma Setup.separated (S : Setup G) (ga : Good G a) (gb : Good G b) (gc : Good G c)
    (ab : Link a b i' j) (ac : Link a c i k') (h : Wide i i') : Apart b c := by
  by_contra hbc
  have ne : ¬ Set.range b ⊆ Set.range c := fun f =>
    ab.exclusive ac h j (.inl rfl) (f ⟨j,rfl⟩)
  obtain ⟨r,s,bc⟩ := S.contact gb gc ne hbc
  have hb := ab.shiftWide bc ac.symm h
  have hc := bc.shiftWide ac.symm ab hb
  obtain ⟨u,hu⟩ := ab.block ga h
  obtain ⟨v,hv⟩ := bc.block gb hb
  obtain ⟨w,hw⟩ := ac.symm.block gc hc
  exact bad3 _ _ _ u v w h hb hc (fun x y z =>
    S.triLen ab bc ac.symm (hu x y).some (hv y z).some (hw z x).some)

lemma Setup.square (S : Setup G) (ga : Good G a) (gb : Good G b) (gc : Good G c) (gd : Good G d)
    (ab : Link a b i' j) (bc : Link b c j' k) (cd : Link c d k' l) (da : Link d a l' i)
    (ac : Apart a c) (bd : Apart b d) (h1 : gap i i'=1 ∨ gap i i'=11) :
    (5 ≤ gap j j' ∧ gap j j' ≤ 7) ∧ (gap k k'=3 ∨ gap k k'=9) ∧
    5 ≤ gap l l' ∧ gap l l' ≤ 7 := by
  have ha := da.symm.wide ab bd.symm
  have hb := ab.symm.wide bc ac
  have hc := bc.symm.wide cd bd
  have hd := cd.symm.wide da ac.symm
  obtain ⟨u,hu⟩ := ab.block ga ha
  obtain ⟨v,hv⟩ := bc.block gb hb
  obtain ⟨w,hw⟩ := cd.block gc hc
  obtain ⟨z,hz⟩ := da.block gd hd
  exact bad4 _ _ _ _ u v w z ha hb hc hd h1 (fun e f g h =>
    S.sqLen ab bc cd da ac bd (hu e f).some (hv f g).some (hw g h).some (hz h e).some)

end Fourteen
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen
variable {V : Type} {G : SimpleGraph V} {a b c x : Ring V} {i j k l : Fin 14}

lemma Link.incomparable (ab : Link a b i j) (ac : Link a c k l) (h : i ≠ k) :
    ¬Set.range b ⊆ Set.range c := by
  intro he
  have h₁ := ac.hit (he ab.lmem)
  have h₂ := ac.hit (he ab.rmem)
  exact (by decide : ∀ i k : Fin 14, i ≠ k → (i=k ∨ i=k+1) →
    (i+1=k ∨ i+1=k+1) → False) i k h h₁ h₂

variable [Fintype V] [DecidableRel G.Adj]
lemma Setup.outside (S : Setup G) (ga : Good G a) (i : Fin 14) :
    ∃ b, Good G b ∧ b 0=a i ∧ b 1=a (i+1) ∧ Link a b i 0 := by
  let r := rot a i
  have gr := ga.rot i
  obtain ⟨z,hz,h1,h13⟩ := fourth S.hd (gr.step 0) (gr.step 13).symm (gr.inj.ne (by decide))
  obtain ⟨b,hb⟩ := S.full _ _ _ (gr.step 0) hz h1
  obtain ⟨gb,b0,b1,b13⟩ := mt.mp hb
  have l := S.align gr gb b0.symm b1.symm (by intro he;exact h13 (he ▸ b13))
  have ne : ¬Set.range a ⊆ Set.range b := by simpa [range_rot] using l.ne
  have g0 : b 0=a i := by simpa [rot] using b0
  exact ⟨b,gb,g0,b1,S.ofEdge ga gb ne (.inl ⟨g0.symm,b1.symm⟩)⟩

lemma Setup.fan (S : Setup G) (gc : Good G c) : ∃ A, Fan G c A := by
  choose A ga a0 a1 ca using S.outside gc
  have a2 (i : Fin 14) : A i 2=A (i+1) 13 := by
    have e : G.Adj (c (i+1)) (A i 2) := by rw [← a1];exact (ga i).step 1
    have f : G.Adj (c (i+1)) (A (i+1) 13) := by rw [← a0];exact ((ga _).step 13).symm
    have h (i j : Fin 14) (t : j ≠ 0) (u : j ≠ 1) (k : Fin 14) : c k ≠ A i j :=
      fun he => (ca i).symm.hit (show A i j ∈ Set.range c from ⟨k,he⟩) |>.elim t u
    rcases three S.hd (gc.step i).symm (gc.step (i+1)) e f
        (gc.inj.ne ((by decide : ∀ i : Fin 14, i ≠ i+1+1) i))
        (h i 2 (by decide) (by decide) _) (h i 2 (by decide) (by decide) _) with he|he|he
    · exact (h _ 13 (by decide) (by decide) _ he.symm).elim
    · exact (h _ 13 (by decide) (by decide) _ he.symm).elim
    · exact he.symm
  refine ⟨A,gc,ga,a0,a1,a2,ca,fun i => ?_,fun i j h e f => ?_⟩
  · exact S.ofEdge (ga _) (ga _) ((ca i).incomparable (ca (i+1))
      ((by decide : ∀ i : Fin 14, i ≠ i+1) _))
      (.inr ⟨(a1 i).trans (a0 _).symm,a2 i⟩)
  · exact S.separated gc (ga _) (ga _) (ca i) (ca j)
      ((by decide : ∀ i j : Fin 14, i ≠ j → i+1 ≠ j → j+1 ≠ i → Wide j i) i j h e f)

variable {A : Fin 14 → Ring V}
lemma Setup.above (S : Setup G) (F : Fan G c A) (i : Fin 14) :
    ∃ x, Good G x ∧ x 0 = A i 2 ∧ x 1 = A i 3 ∧ x 13 = A (i+1) 12 ∧
      Link (A i) x 2 0 ∧ Link (A (i+1)) x 12 13 := by
  obtain ⟨x,gx,x0,x1,l⟩ := S.outside (F.ga i) 2
  have u := F.aa i
  have g := F.ga i
  have g' := F.ga (i+1)
  have h13 : x 13 = A (i+1) 12 := by
    have e : G.Adj (A i 2) (x 13) := by rw [← x0];exact (gx.step 13).symm
    have f : G.Adj (A i 2) (A (i+1) 12) := by rw [F.a2];exact (g'.step 12).symm
    have h : A i 1 ≠ x 13 := by
      intro he
      exact (by decide : ¬ ((1 : Fin 14)=2 ∨ (1 : Fin 14)=2+1))
        (l.hit (show A i 1 ∈ Set.range x from ⟨_,he.symm⟩))
    have q : A i 3 ≠ x 13 := by rw [← (show x 1 = A i 3 from x1)]; exact gx.inj.ne (by decide)
    rcases three S.hd (g.step 1).symm (g.step 2) e f (g.inj.ne (by decide)) h q with he|he|he
    · exact (by decide : ¬ ((12 : Fin 14)=13 ∨ (12 : Fin 14)=13+1))
        (u.symm.hit (show A (i+1) 12 ∈ Set.range (A i) from ⟨_,he.symm⟩)) |>.elim
    · exact (by decide : ¬ ((12 : Fin 14)=13 ∨ (12 : Fin 14)=13+1))
        (u.symm.hit (show A (i+1) 12 ∈ Set.range (A i) from ⟨_,he.symm⟩)) |>.elim
    · exact he.symm
  exact ⟨x,gx,x0,x1,h13,l,S.ofEdge g' gx (u.incomparable l (by decide))
    (.inl ⟨h13.symm,(F.a2 i).symm.trans x0.symm⟩)⟩

end Fourteen
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen
variable {V : Type} {G : SimpleGraph V} {c x : Ring V} {A : Fin 14 → Ring V}
  {i j : Fin 14} [Fintype V] [DecidableRel G.Adj]

lemma Setup.barrier (S : Setup G) (F : Fan G c A) (gx : Good G x)
    (l : Link (A i) x 2 0) (r : Link (A (i+1)) x 12 13)
    (out : Apart c x) (h : j ≠ i) (h' : j ≠ i+1) (hax : ¬ Apart (A j) x) :
    (j=i+7 ∨ j=i+8) ∧ Apart (A (j+1)) x := by
  have hj : j+1 ≠ i := by
    intro he
    subst i
    exact hax (S.separated (F.ga _) (F.ga _) gx (F.aa j).symm l (by decide))
  have hj' : i+1+1 ≠ j := by
    rintro rfl
    exact hax (S.separated (F.ga _) (F.ga _) gx (F.aa (i+1)) r (by decide))
  have ac := F.far i j h.symm h'.symm hj
  have bc := F.far (i+1) j h'.symm hj' (fun e => h (add_right_cancel e))
  have ne : ¬Set.range (A j) ⊆ Set.range x :=
    fun he => Set.disjoint_left.mp out (Set.mem_range_self j) (he (F.ca j).lmem)
  obtain ⟨k,t,q⟩ := S.contact (F.ga j) gx ne hax
  have u := S.square (F.ga i) F.gc (F.ga j) gx (F.ca i).symm (F.ca j) q l.symm ac out (by decide)
  have v := S.square (F.ga (i+1)) F.gc (F.ga j) gx (F.ca (i+1)).symm (F.ca j) q r.symm bc out (by decide)
  constructor
  · exact (by decide : ∀ i j : Fin 14, (5 ≤ gap i j ∧ gap i j ≤ 7) →
      (5 ≤ gap (i+1) j ∧ gap (i+1) j ≤ 7) → j=i+7 ∨ j=i+8) i j u.1 v.1
  · exact S.separated (F.ga j) (F.ga _) gx (F.aa j) q
      ((by decide : ∀ k, gap 0 k=3 ∨ gap 0 k=9 → Wide k 1) k u.2.1)

lemma Setup.outer (S : Setup G) (F : Fan G c A) (i : Fin 14) :
    ∃ x, Outer G c A i x := by
  obtain ⟨x,gx,e0,e1,e13,l,r⟩ := S.above F i
  have out := S.separated (F.ga _) F.gc gx (F.ca _).symm l (by decide)
  refine ⟨x,gx,e0,e1,e13,l,r,out,fun j h h' u v => ?_,?_⟩
  · by_contra he
    exact (S.barrier F gx l r out h h' he).1.elim u v
  · by_cases he : Apart (A (i+7)) x
    · exact Or.inl he
    exact Or.inr (by rw [← (by decide : ∀ i : Fin 14, i+7+1=i+8) i]
                     exact (S.barrier F gx l r out
                       ((by decide : ∀ i : Fin 14, i+7 ≠ i) _)
                       ((by decide : ∀ i : Fin 14, i+7 ≠ i+1) _) he).2)

end Fourteen
end

section
/-
# Keeping the vertices of an eleven-face boundary distinct

Take the central face, eight faces of its fan and two outer faces.
Use the central label at a shared vertex on the center. At a vertex
between adjacent selected fan faces use the later face. An outer
face adds only the vertices off its common edge with the fan.
-/
namespace Fourteen.Boundary
open SimpleGraph Function

inductive Mark where
  | core : Fin 14 → Mark
  | rim : Fin 14 → Fin 14 → Mark
  | left : Fin 14 → Mark
  | right : Fin 14 → Mark
  deriving DecidableEq

def used (p i : Fin 14) : Bool :=
  decide (i=0 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=10 ∨ i=12 ∨ i=p ∨
    (i=5 ∧ p≠9) ∨ (i=6 ∧ p=9))

def ok (p : Fin 14) : Mark → Prop
  | .core _ => True
  | .rim i k => used p i = true ∧ k ≠ 0 ∧ k ≠ 1 ∧ (used p (i+1) = true → k ≠ 2)
  | .left k => k ≠ 0 ∧ k ≠ 1
  | .right k => k ≠ 13 ∧ k ≠ 0

instance (p : Fin 14) (a : Mark) : Decidable (ok p a) := by
  cases a <;> unfold ok <;> infer_instance

lemma used_points : ∀ p i : Fin 14, (p=7 ∨ p=8 ∨ p=9) → used p i = true →
    i ≠ 1 ∧ (i=7 ∨ i=8 ∨ i=9 → i=p) := by decide

variable {V : Type} {G : SimpleGraph V}
variable {c x y : Ring V} {A : Fin 14 → Ring V}
variable {p i j k l : Fin 14}

def point (c : Ring V) (A : Fin 14 → Ring V) (x y : Ring V) : Mark → V
  | .core k => c k
  | .rim i k => A i k
  | .left k => x k
  | .right k => y k

structure Choice (A : Fin 14 → Ring V) (x y : Ring V) (p : Fin 14) : Prop where
  pos : p=7 ∨ p=8 ∨ p=9
  hx : Apart (A p) x
  hy : Apart (A p) y

lemma choose (X : Outer G c A 0 x) (Y : Outer G c A 1 y) :
    ∃ p, Choice A x y p := by
  rcases X.one with h|h
  · exact ⟨7,.inl rfl,h,Y.far 7 (by decide) (by decide) (by decide) (by decide)⟩
  rcases Y.one with h'|h'
  · exact ⟨8,.inr (.inl rfl),h,h'⟩
  · exact ⟨9,.inr (.inr rfl),X.far 9 (by decide) (by decide) (by decide) (by decide),h'⟩

private lemma away {a b : Ring V} (h : Apart a b) (k l : Fin 14) : a k ≠ b l :=
  fun he => Set.disjoint_left.mp h ⟨k,he⟩ ⟨l,rfl⟩

private lemma off {a b : Ring V} (h : Link a b i j) (hl : l ≠ j) (hl' : l ≠ j+1)
    (k : Fin 14) : a k ≠ b l :=
  fun he => Set.disjoint_left.mp h.sep ⟨k,he⟩ ⟨l,hl,hl',rfl⟩

private lemma side_core (F : Fan G c A) (hi : ok p (.rim i k)) (l : Fin 14) :
    c l ≠ A i k :=
  off (F.ca i) hi.2.1 hi.2.2.1 l

private lemma side_left (X : Outer G c A 0 x) (T : Choice A x y p)
    (hi : ok p (.rim i k)) (hl : ok p (.left l)) : A i k ≠ x l := by
  by_cases h : i=0
  · subst i
    exact off X.left hl.1 hl.2 k
  obtain ⟨h1,hfar⟩ := used_points p i T.pos hi.1
  by_cases hh : i=7 ∨ i=8 ∨ i=9
  · rw [hfar hh]
    exact away T.hx _ _
  push Not at hh
  exact away (X.far i h h1 hh.1 hh.2.1) k l

private lemma side_right (Y : Outer G c A 1 y) (T : Choice A x y p)
    (hi : ok p (.rim i k)) (hl : ok p (.right l)) : A i k ≠ y l := by
  by_cases h : i=2
  · subst i
    exact off Y.right hl.1 hl.2 k
  obtain ⟨h1,hfar⟩ := used_points p i T.pos hi.1
  by_cases hh : i=7 ∨ i=8 ∨ i=9
  · rw [hfar hh]
    exact away T.hy _ _
  push Not at hh
  exact away (Y.far i h1 h hh.2.1 hh.2.2) k l

private lemma different (F : Fan G c A) (hi : ok p (.rim i k))
    (hj : ok p (.rim j l)) (hne : i ≠ j) : A i k ≠ A j l := by
  by_cases h : i+1=j
  · subst j
    exact fun he => Set.disjoint_left.mp (F.aa i).back ⟨l,rfl⟩
      ⟨k,hi.2.2.1,hi.2.2.2 hj.1,he⟩
  by_cases h' : j+1=i
  · subst i
    exact fun he => Set.disjoint_left.mp (F.aa j).back ⟨k,rfl⟩
      ⟨l,hj.2.2.1,hj.2.2.2 hi.1,he.symm⟩
  exact away (F.far i j hne h h') k l

lemma faithful (F : Fan G c A) (X : Outer G c A 0 x) (Y : Outer G c A 1 y)
    (Z : Apart x y) (T : Choice A x y p) {a b : Mark}
    (ha : ok p a) (hb : ok p b) (he : point c A x y a = point c A x y b) :
    a=b := by
  cases a <;> cases b
  · exact congrArg Mark.core (F.gc.inj he)
  · exact (side_core F hb _ he).elim
  · exact (away X.out _ _ he).elim
  · exact (away Y.out _ _ he).elim
  · exact (side_core F ha _ he.symm).elim
  · rename_i i k j l
    by_cases h : i=j
    · subst j
      exact congrArg (Mark.rim i) ((F.ga i).inj he)
    exact (different F ha hb h he).elim
  · exact (side_left X T ha hb he).elim
  · exact (side_right Y T ha hb he).elim
  · exact (away X.out _ _ he.symm).elim
  · exact (side_left X T hb ha he.symm).elim
  · exact congrArg Mark.left (X.gx.inj he)
  · exact (away Z _ _ he).elim
  · exact (away Y.out _ _ he.symm).elim
  · exact (side_right Y T hb ha he.symm).elim
  · exact (away Z _ _ he.symm).elim
  · exact congrArg Mark.right (Y.gx.inj he)

end Fourteen.Boundary
end

section
/- Adjacency across and within the four classes of boundary vertices. -/
namespace Fourteen.Boundary
open SimpleGraph Function
variable {V : Type} {G : SimpleGraph V}
variable {c x y : Ring V} {A : Fin 14 → Ring V}

def move : Mark → Mark → Bool
  | .core i, .core j => decide (i+1=j)
  | .core i, .rim j k => decide (i=j ∧ k=13)
  | .rim i k, .core j => decide (k=2 ∧ i+1=j)
  | .rim i k, .rim j l => decide ((i=j ∧ l+1=k) ∨ (i+1=j ∧ k=3 ∧ l=13))
  | .rim i k, .left l => decide (i=0 ∧ k=3 ∧ l=2)
  | .rim i k, .right l => decide (i=2 ∧ k=13 ∧ l=1)
  | .left k, .rim i l => decide (k=13 ∧ i=0 ∧ l=2)
  | .left k, .left l => decide (k+1=l)
  | .right k, .rim i l => decide (k=12 ∧ i=2 ∧ l=12)
  | .right k, .right l => decide (k+1=l)
  | _,_ => false

lemma follows (F : Fan G c A) (X : Outer G c A 0 x) (Y : Outer G c A 1 y)
    (a b : Mark) (he : move a b = true) :
    G.Adj (point c A x y a) (point c A x y b) := by
  cases a <;> cases b <;> simp only [move,decide_eq_true_eq,Bool.false_eq_true] at he
  all_goals simp only [point]
  · subst_vars; exact F.gc.step _
  · rename_i i j k
    obtain ⟨h,rfl⟩ := he
    subst j
    rw [← F.a0 i]
    exact ((F.ga i).step 13).symm
  · rename_i i k j
    obtain ⟨rfl,rfl⟩ := he
    rw [← F.a1 i]
    exact ((F.ga i).step 1).symm
  · rename_i i k j l
    rcases he with ⟨h,rfl⟩|⟨rfl,rfl,rfl⟩
    · subst j
      exact ((F.ga i).step l).symm
    · rw [← F.a2 i]
      exact ((F.ga i).step 2).symm
  · obtain ⟨rfl,rfl,rfl⟩ := he
    rw [← X.x1]
    exact X.gx.step 1
  · obtain ⟨rfl,rfl,rfl⟩ := he
    rw [← show A 1 2=A 2 13 from F.a2 1,← Y.x0]
    exact Y.gx.step 0
  · obtain ⟨rfl,rfl,rfl⟩ := he
    rw [← X.x0]
    exact X.gx.step 13
  · subst_vars; exact X.gx.step _
  · obtain ⟨rfl,rfl,rfl⟩ := he
    rw [← show y 13=A 2 12 from Y.x13]
    exact Y.gx.step 12
  · subst_vars; exact Y.gx.step _

end Fourteen.Boundary
end

section
/-
# A perimeter of 128 edges

There are three candidate face selections. Each uses the central
face, eight neighbors, and the two outer faces. Thirteen edges lie
between selected faces, giving a boundary of length 11⋅14−2⋅13.
The finite witnesses below check every step and all distinct labels.
-/
namespace Fourteen
open SimpleGraph Function
namespace Boundary

private def ring7 : List Mark := [
  .core 0,.rim 0 13,.rim 0 12,.rim 0 11,.rim 0 10,.rim 0 9,.rim 0 8,
  .rim 0 7,.rim 0 6,.rim 0 5,.rim 0 4,.rim 0 3,.left 2,.left 3,
  .left 4,.left 5,.left 6,.left 7,.left 8,.left 9,.left 10,
  .left 11,.left 12,.left 13,.rim 0 2,
  .core 1,
  .core 2,.rim 2 13,.right 1,.right 2,.right 3,.right 4,.right 5,
  .right 6,.right 7,.right 8,.right 9,.right 10,.right 11,.right 12,
  .rim 2 12,.rim 2 11,.rim 2 10,.rim 2 9,.rim 2 8,.rim 2 7,.rim 2 6,
  .rim 2 5,.rim 2 4,.rim 2 3,
  .rim 3 13,.rim 3 12,.rim 3 11,.rim 3 10,.rim 3 9,.rim 3 8,.rim 3 7,
  .rim 3 6,.rim 3 5,.rim 3 4,.rim 3 3,
  .rim 4 13,.rim 4 12,.rim 4 11,.rim 4 10,.rim 4 9,.rim 4 8,.rim 4 7,
  .rim 4 6,.rim 4 5,.rim 4 4,.rim 4 3,
  .rim 5 13,.rim 5 12,.rim 5 11,.rim 5 10,.rim 5 9,.rim 5 8,.rim 5 7,
  .rim 5 6,.rim 5 5,.rim 5 4,.rim 5 3,.rim 5 2,
  .core 6,
  .core 7,.rim 7 13,.rim 7 12,.rim 7 11,.rim 7 10,.rim 7 9,.rim 7 8,
  .rim 7 7,.rim 7 6,.rim 7 5,.rim 7 4,.rim 7 3,.rim 7 2,
  .core 8,
  .core 9,
  .core 10,.rim 10 13,.rim 10 12,.rim 10 11,.rim 10 10,.rim 10 9,.rim 10 8,
  .rim 10 7,.rim 10 6,.rim 10 5,.rim 10 4,.rim 10 3,.rim 10 2,
  .core 11,
  .core 12,.rim 12 13,.rim 12 12,.rim 12 11,.rim 12 10,.rim 12 9,.rim 12 8,
  .rim 12 7,.rim 12 6,.rim 12 5,.rim 12 4,.rim 12 3,.rim 12 2,
  .core 13]

private def ring8 : List Mark := [
  .core 0,.rim 0 13,.rim 0 12,.rim 0 11,.rim 0 10,.rim 0 9,.rim 0 8,
  .rim 0 7,.rim 0 6,.rim 0 5,.rim 0 4,.rim 0 3,.left 2,.left 3,
  .left 4,.left 5,.left 6,.left 7,.left 8,.left 9,.left 10,
  .left 11,.left 12,.left 13,.rim 0 2,
  .core 1,
  .core 2,.rim 2 13,.right 1,.right 2,.right 3,.right 4,.right 5,
  .right 6,.right 7,.right 8,.right 9,.right 10,.right 11,.right 12,
  .rim 2 12,.rim 2 11,.rim 2 10,.rim 2 9,.rim 2 8,.rim 2 7,.rim 2 6,
  .rim 2 5,.rim 2 4,.rim 2 3,
  .rim 3 13,.rim 3 12,.rim 3 11,.rim 3 10,.rim 3 9,.rim 3 8,.rim 3 7,
  .rim 3 6,.rim 3 5,.rim 3 4,.rim 3 3,
  .rim 4 13,.rim 4 12,.rim 4 11,.rim 4 10,.rim 4 9,.rim 4 8,.rim 4 7,
  .rim 4 6,.rim 4 5,.rim 4 4,.rim 4 3,
  .rim 5 13,.rim 5 12,.rim 5 11,.rim 5 10,.rim 5 9,.rim 5 8,.rim 5 7,
  .rim 5 6,.rim 5 5,.rim 5 4,.rim 5 3,.rim 5 2,
  .core 6,
  .core 7,
  .core 8,.rim 8 13,.rim 8 12,.rim 8 11,.rim 8 10,.rim 8 9,.rim 8 8,
  .rim 8 7,.rim 8 6,.rim 8 5,.rim 8 4,.rim 8 3,.rim 8 2,
  .core 9,
  .core 10,.rim 10 13,.rim 10 12,.rim 10 11,.rim 10 10,.rim 10 9,.rim 10 8,
  .rim 10 7,.rim 10 6,.rim 10 5,.rim 10 4,.rim 10 3,.rim 10 2,
  .core 11,
  .core 12,.rim 12 13,.rim 12 12,.rim 12 11,.rim 12 10,.rim 12 9,.rim 12 8,
  .rim 12 7,.rim 12 6,.rim 12 5,.rim 12 4,.rim 12 3,.rim 12 2,
  .core 13]

private def ring9 : List Mark := [
  .core 0,.rim 0 13,.rim 0 12,.rim 0 11,.rim 0 10,.rim 0 9,.rim 0 8,
  .rim 0 7,.rim 0 6,.rim 0 5,.rim 0 4,.rim 0 3,.left 2,.left 3,
  .left 4,.left 5,.left 6,.left 7,.left 8,.left 9,.left 10,
  .left 11,.left 12,.left 13,.rim 0 2,
  .core 1,
  .core 2,.rim 2 13,.right 1,.right 2,.right 3,.right 4,.right 5,
  .right 6,.right 7,.right 8,.right 9,.right 10,.right 11,.right 12,
  .rim 2 12,.rim 2 11,.rim 2 10,.rim 2 9,.rim 2 8,.rim 2 7,.rim 2 6,
  .rim 2 5,.rim 2 4,.rim 2 3,
  .rim 3 13,.rim 3 12,.rim 3 11,.rim 3 10,.rim 3 9,.rim 3 8,.rim 3 7,
  .rim 3 6,.rim 3 5,.rim 3 4,.rim 3 3,
  .rim 4 13,.rim 4 12,.rim 4 11,.rim 4 10,.rim 4 9,.rim 4 8,.rim 4 7,
  .rim 4 6,.rim 4 5,.rim 4 4,.rim 4 3,.rim 4 2,
  .core 5,
  .core 6,.rim 6 13,.rim 6 12,.rim 6 11,.rim 6 10,.rim 6 9,.rim 6 8,
  .rim 6 7,.rim 6 6,.rim 6 5,.rim 6 4,.rim 6 3,.rim 6 2,
  .core 7,
  .core 8,
  .core 9,.rim 9 13,.rim 9 12,.rim 9 11,.rim 9 10,.rim 9 9,.rim 9 8,
  .rim 9 7,.rim 9 6,.rim 9 5,.rim 9 4,.rim 9 3,
  .rim 10 13,.rim 10 12,.rim 10 11,.rim 10 10,.rim 10 9,.rim 10 8,.rim 10 7,
  .rim 10 6,.rim 10 5,.rim 10 4,.rim 10 3,.rim 10 2,
  .core 11,
  .core 12,.rim 12 13,.rim 12 12,.rim 12 11,.rim 12 10,.rim 12 9,.rim 12 8,
  .rim 12 7,.rim 12 6,.rim 12 5,.rim 12 4,.rim 12 3,.rim 12 2,
  .core 13]

def walk (p : Fin 14) (i : Fin 128) : Mark :=
  let route := if p=7 then ring7 else if p=8 then ring8 else ring9
  route[i.val]?.getD (.core 0)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem check7 : ∀ i : Fin 128, ok 7 (walk 7 i) ∧
    move (walk 7 i) (walk 7 (i+1)) = true ∧
    ∀ j : Fin 128, walk 7 i = walk 7 j → i=j := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem check8 : ∀ i : Fin 128, ok 8 (walk 8 i) ∧
    move (walk 8 i) (walk 8 (i+1)) = true ∧
    ∀ j : Fin 128, walk 8 i = walk 8 j → i=j := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem check9 : ∀ i : Fin 128, ok 9 (walk 9 i) ∧
    move (walk 9 i) (walk 9 (i+1)) = true ∧
    ∀ j : Fin 128, walk 9 i = walk 9 j → i=j := by decide +kernel


theorem checked (p : Fin 14) (h : p=7 ∨ p=8 ∨ p=9) :
    ∀ i : Fin 128, ok p (walk p i) ∧ move (walk p i) (walk p (i+1)) = true ∧
    ∀ j : Fin 128, walk p i = walk p j → i=j := by
  rcases h with rfl|rfl|rfl
  · exact check7
  · exact check8
  · exact check9

end Boundary

variable {V : Type} {G : SimpleGraph V}
variable {c x y : Ring V} {A : Fin 14 → Ring V}

theorem perimeter (F : Fan G c A) (X : Outer G c A 0 x) (Y : Outer G c A 1 y)
    (Z : Apart x y) : cycleGraph 128 ⊑ G := by
  obtain ⟨p,hp⟩ := Boundary.choose X Y
  have h := Boundary.checked p hp.pos
  apply makeCycle (fun i : Fin 128 => Boundary.point c A x y (Boundary.walk p i))
  · intro i j he
    exact (h i).2.2 j (Boundary.faithful F X Y Z hp (h i).1 (h j).1 he)
  · exact fun i => Boundary.follows F X Y _ _ (h i).2.1

end Fourteen
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem Setup.large (S : Setup G) {c : Ring V} (gc : Good G c) : cycleGraph 128 ⊑ G := by
  obtain ⟨A,F⟩ := S.fan gc
  obtain ⟨x,X⟩ := S.outer F 0
  obtain ⟨y,Y⟩ := S.outer F 1
  exact perimeter F X Y (S.separated (F.ga 1) X.gx Y.gx X.right Y.left (by decide))

theorem dyadic (hd : ∀ v, G.degree v=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty)
    (uniq : ∀ x u v, (turn G x u v).card ≤ 1) (C : (cycleGraph 14).Copy G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases h16 : cycleGraph 16 ⊑ G
  · exact ⟨4,by decide,h16⟩
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact ⟨5,by decide,h32⟩
  have S : Setup G := ⟨hd,hg,odd,full,uniq,h16,h32⟩
  have gc : Good G C := ⟨C.injective,fun i => C.toHom.map_rel'
    ((by decide : ∀ i : Fin 14, (cycleGraph 14).Adj i (i+1)) i)⟩
  exact ⟨7,by decide,S.large gc⟩

end Fourteen
end

/-
# A missing turn in girth fourteen

By @janusnode. Assume vertex transitivity and a 14-cycle on every edge.
A missing two-edge path determines a perfect matching. Every 14-cycle
alternates between matching and nonmatching edges.

If every nonmatching edge lies in exactly one such cycle, construct a
ring of cycles with independently variable connecting arcs. The length
arithmetic produces a dyadic cycle or contradicts girth and uniqueness.

Otherwise, three successive nonmatching edges determine a 14-cycle.
Distinguishing the two nonmatching edges at a vertex by multiplicity
would give a binary word of length seven with unique continuation from
any three consecutive letters, also under reversal. Such words are
constant, contradicting the repeated edge. Equal multiplicities imply
all four transitions across each matching edge occur. Two adjacent
detours of length eleven then give an explicit 32-cycle.
-/

section
/-
# A missing turn determines an invariant perfect matching

In a cubic vertex-transitive graph with a tetradecagon on every edge, an
uncovered two-edge path determines a distinguished edge at every vertex.
These edges form a perfect matching. Every tetradecagon alternates between
matching edges and the two remaining neighbors.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Fourteen
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {x y u v w : V}

def atIndex (c : Ring V) (i : Fin 14) : Ring V := fun j => c (j+i)

lemma Good.atIndex (h : Good G c) (i : Fin 14) : Good G (Fourteen.atIndex c i) :=
  ⟨h.inj.comp (add_left_injective i), fun j => by
    simpa only [Fourteen.atIndex, add_right_comm j 1 i] using h.step (j+i)⟩

lemma Good.map (h : Good G c) (g : G ≃g G) : Good G (g ∘ c) :=
  ⟨g.injective.comp h.inj, fun i => g.map_rel_iff.mpr (h.step i)⟩

namespace Missing
variable [Fintype V]

lemma symmetricTurn (x u v : V) : (turn G x u v).card = (turn G x v u).card := by
  have aux (r s : V) : (turn G x r s).card ≤ (turn G x s r).card := by
    apply card_le_card_of_injOn flip
    · intro c hc
      obtain ⟨h,h0,h1,h9⟩ := mt.mp hc
      exact mt.mpr ⟨h.flip,h0,h9,h1⟩
    · intro a _ b _ he
      funext i
      simpa [flip] using congrFun he (-i)
  exact le_antisymm (aux u v) (aux v u)

lemma symmetricSide (x u : V) : (side G x u).card = (side G u x).card := by
  have aux (r s : V) : (side G r s).card ≤ (side G s r).card := by
    apply card_le_card_of_injOn rev
    · intro c hc
      obtain ⟨h,h0,h1⟩ := ms.mp hc
      exact ms.mpr ⟨h.rev,h1,h0⟩
    · intro a _ b _ he
      funext i
      simpa [rev] using congrFun he (1-i)
  exact le_antisymm (aux x u) (aux u x)

lemma uniform (ht : ∀ x y, ∃ g : G ≃g G, g x = y) (x y : V) :
    (base G x).card = (base G y).card := by
  have aux (x y : V) : (base G x).card ≤ (base G y).card := by
    obtain ⟨g,rfl⟩ := ht x y
    apply card_le_card_of_injOn (fun c => g ∘ c)
    · intro c hc
      obtain ⟨h,he⟩ := mb.mp hc
      exact mb.mpr ⟨⟨g.injective.comp h.inj, fun i => g.map_rel_iff.mpr (h.step i)⟩,
        congrArg g he⟩
    · intro a _ b _ he
      exact funext fun i => g.injective (congrFun he i)
  exact le_antisymm (aux x y) (aux y x)

structure Star (G : SimpleGraph V) (x y u v : V) : Prop where
  e : G.Adj x y
  f : G.Adj x u
  g : G.Adj x v
  ne1 : y ≠ u
  ne2 : y ≠ v
  ne3 : u ≠ v

omit [Fintype V] in
lemma Star.sw (h : Star G x y u v) : Star G x y v u :=
  ⟨h.e,h.g,h.f,h.ne2,h.ne1,h.ne3.symm⟩
omit [Fintype V] in
lemma Star.tr (h : Star G x y u v) : Star G x u y v :=
  ⟨h.f,h.e,h.g,h.ne1.symm,h.ne3,h.ne2⟩

section Counts
variable [DecidableRel G.Adj]

lemma Star.split (h : Star G x y u v) (hd : ∀ v, G.degree v = 3) :
    (side G x y).card = (turn G x y u).card + (turn G x y v).card := by
  have he : side G x y = turn G x y u ∪ turn G x y v := by
    ext c
    rw [ms, mem_union, mt, mt]
    constructor
    · rintro ⟨hc,h0,h1⟩
      have adj : G.Adj x (c 13) := by rw [← h0]; exact (hc.step 13).symm
      rcases three hd h.e h.f h.g adj h.ne1 h.ne2 h.ne3 with hy|hu|hv
      · exact (hc.inj.ne (by decide : (13 : Fin 14) ≠ 1) (hy.trans h1.symm)).elim
      · exact Or.inl ⟨hc,h0,h1,hu⟩
      · exact Or.inr ⟨hc,h0,h1,hv⟩
    · tauto
  rw [he, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ ha hb =>
    h.ne3 ((mt.mp ha).2.2.2.symm.trans (mt.mp hb).2.2.2)

lemma Star.total (h : Star G x y u v) (hd : ∀ v, G.degree v = 3) :
    (base G x).card = 2 * ((side G x y).card + (turn G x u v).card) := by
  have he : base G x = side G x y ∪ (side G x u ∪ side G x v) := by
    ext c
    simp only [mb, mem_union, ms]
    constructor
    · rintro ⟨hc,h0⟩
      have adj : G.Adj x (c 1) := by rw [← h0]; exact hc.step 0
      have := three hd h.e h.f h.g adj h.ne1 h.ne2 h.ne3
      tauto
    · tauto
  have dd (r s : V) (hne : r ≠ s) : Disjoint (side G x r) (side G x s) :=
    disjoint_left.mpr fun _ ha hb => hne ((ms.mp ha).2.2.symm.trans (ms.mp hb).2.2)
  rw [he,card_union_of_disjoint (disjoint_union_right.mpr ⟨dd y u h.ne1,dd y v h.ne2⟩),
    card_union_of_disjoint (dd u v h.ne3),h.tr.split hd,h.sw.tr.split hd,h.split hd,
    symmetricTurn x u y, symmetricTurn x v y, symmetricTurn x v u]
  omega

end Counts

lemma side_le_of_map {x y : V} (g : G ≃g G) :
    (side G x y).card ≤ (side G (g x) (g y)).card := by
  apply card_le_card_of_injOn (fun c => g ∘ c)
  · intro c hc
    obtain ⟨h,h0,h1⟩ := ms.mp hc
    exact ms.mpr ⟨⟨g.injective.comp h.inj, fun i => g.map_rel_iff.mpr (h.step i)⟩,
      congrArg g h0,congrArg g h1⟩
  · intro a _ b _ he
    exact funext fun i => g.injective (congrFun he i)



def Forced (G : SimpleGraph V) (x y : V) :=
  G.Adj x y ∧ (base G x).card = 2 * (side G x y).card

lemma side_map (g : G ≃g G) (x y : V) :
    (side G (g x) (g y)).card = (side G x y).card := by
  apply le_antisymm _ (side_le_of_map g)
  simpa using side_le_of_map (x := g x) (y := g y) g.symm

structure Setup (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop where
  cubic : ∀ v, G.degree v = 3
  vt : ∀ x y, ∃ g : G ≃g G, g x = y
  girth : Girth G
  used : ∀ x y, G.Adj x y → (side G x y).Nonempty
  missing : ∃ x y u v, Star G x y u v ∧ (turn G x u v).card = 0

variable [DecidableRel G.Adj]

lemma Forced.symm (h : Forced G x y) (S : Setup G) : Forced G y x := by
  refine ⟨h.1.symm, ?_⟩
  rw [uniform S.vt y x, symmetricSide y x]
  exact h.2

lemma Forced.map (h : Forced G x y) (S : Setup G) (g : G ≃g G) :
    Forced G (g x) (g y) := by
  refine ⟨g.map_rel_iff.mpr h.1, ?_⟩
  rw [side_map, uniform S.vt (g x) x]
  exact h.2

lemma Setup.exists_forced (S : Setup G) (x : V) : ∃ y, Forced G x y := by
  obtain ⟨t,z,p,q,h,he⟩ := S.missing
  have hF : Forced G t z := ⟨h.e, by rw [h.total S.cubic, he, add_zero]⟩
  obtain ⟨g,hg⟩ := S.vt t x
  exact ⟨g z,hg ▸ hF.map S g⟩

lemma Forced.miss (h : Forced G x y) (S : Setup G) (t : Star G x y u v) :
    (turn G x u v).card = 0 := by
  have hh := h.2
  rw [t.total S.cubic] at hh
  omega

lemma Forced.contains (h : Forced G x y) (S : Setup G) (hc : Good G c)
    (h0 : c 0 = x) : c 1 = y ∨ c 13 = y := by
  by_contra! hn
  have hs : Star G x y (c 1) (c 13) :=
    ⟨h.1, by rw [← h0]; exact hc.step 0, by rw [← h0]; exact (hc.step 13).symm,
      hn.1.symm,hn.2.symm,hc.inj.ne (by decide)⟩
  have he := h.miss S hs
  have hp := card_pos.mpr (show (turn G x (c 1) (c 13)).Nonempty from
    ⟨c,mt.mpr ⟨hc,h0,rfl,rfl⟩⟩)
  omega

lemma Forced.unique (h : Forced G x y) (S : Setup G) (h' : Forced G x u) : y = u := by
  by_contra hn
  obtain ⟨v,hv,hyv,huv⟩ := fourth S.cubic h.1 h'.1 hn
  obtain ⟨c,hc⟩ := S.used x v hv
  obtain ⟨hc',h0,h1⟩ := ms.mp hc
  have h9 := (h.contains S hc' h0).resolve_left (by rw [h1]; exact hyv.symm)
  have h9' := (h'.contains S hc' h0).resolve_left (by rw [h1]; exact huv.symm)
  exact hn (h9.symm.trans h9')

lemma Setup.either (S : Setup G) (hc : Good G c) :
    Forced G (c 0) (c 1) ∨ Forced G (c 0) (c 13) := by
  obtain ⟨w,hw⟩ := S.exists_forced (c 0)
  rcases hw.contains S hc rfl with h1|h9
  · exact Or.inl (h1.symm ▸ hw)
  · exact Or.inr (h9.symm ▸ hw)

lemma Setup.not_next (S : Setup G) (hc : Good G c) (h : Forced G (c 0) (c 1)) :
    ¬ Forced G (c 1) (c 2) := fun hh =>
  hc.inj.ne (by decide : (0 : Fin 14) ≠ 2) ((h.symm S).unique S hh)

lemma Setup.next (S : Setup G) (hc : Good G c) (h : ¬ Forced G (c 0) (c 1)) :
    Forced G (c 1) (c 2) := by
  rcases S.either hc.shift with hh|hh
  · exact hh
  · exact (h (hh.symm S)).elim

lemma Setup.two (S : Setup G) (hc : Good G c) (h : Forced G (c 0) (c 1)) :
    Forced G (c 2) (c 3) := S.next hc.shift (S.not_next hc h)

lemma Setup.alternating (S : Setup G) (hc : Good G c) (h : Forced G (c 0) (c 1)) :
    ∀ i : Fin 14, Forced G (c i) (c (i+1)) ↔ i.val % 2 = 0 := by
  have h2 := S.two hc h
  have h4 : Forced G (c 4) (c 5) := S.two (hc.atIndex 2) h2
  have h6 : Forced G (c 6) (c 7) := S.two (hc.atIndex 4) h4
  have h8 : Forced G (c 8) (c 9) := S.two (hc.atIndex 6) h6
  have h10 : Forced G (c 10) (c 11) := S.two (hc.atIndex 8) h8
  have h12 : Forced G (c 12) (c 13) := S.two (hc.atIndex 10) h10
  intro i
  fin_cases i
  · exact iff_of_true h (by decide)
  · exact iff_of_false (S.not_next hc h) (by decide)
  · exact iff_of_true h2 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 2) h2) (by decide)
  · exact iff_of_true h4 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 4) h4) (by decide)
  · exact iff_of_true h6 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 6) h6) (by decide)
  · exact iff_of_true h8 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 8) h8) (by decide)
  · exact iff_of_true h10 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 10) h10) (by decide)
  · exact iff_of_true h12 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 12) h12) (by decide)

end Missing
end Fourteen
end

section
/-
# Determination of an alternating tetradecagon by five edges

Three consecutive nonmatching edges with the intervening matching edges determine the
entire tetradecagon. The two outer endpoints after seven steps are determined
by the matching. A second possible seven-step return path would produce
a tetradecagon avoiding a forced edge.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Fourteen.Missing
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {x y u v w : V}

/-- Two seven-step arms beginning with the same edge and ending at the same
vertex agree everywhere by the girth bound. -/
lemma arm_eq (hg : Girth G) (ha : Good G a) (hb : Good G b)
    (h1 : a 1 = b 1) (h7 : a 7 = b 7) :
    a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4 ∧ a 5 = b 5 ∧ a 6 = b 6 := by
  have h2 : a 2 = b 2 := by
    by_contra hn
    exact (ha.atIndex 1).apart (hb.atIndex 1) hg h1 hn 6 6 (by decide) (by decide)
      (by decide) h7
  have h3 : a 3 = b 3 := by
    by_contra hn
    exact (ha.atIndex 2).apart (hb.atIndex 2) hg h2 hn 5 5 (by decide) (by decide)
      (by decide) h7
  have h4 : a 4 = b 4 := by
    by_contra hn
    exact (ha.atIndex 3).apart (hb.atIndex 3) hg h3 hn 4 4 (by decide) (by decide)
      (by decide) h7
  have h5 : a 5 = b 5 := by
    by_contra hn
    exact (ha.atIndex 4).apart (hb.atIndex 4) hg h4 hn 3 3 (by decide) (by decide)
      (by decide) h7
  have h6 : a 6 = b 6 := by
    by_contra hn
    exact (ha.atIndex 5).apart (hb.atIndex 5) hg h5 hn 2 2 (by decide) (by decide)
      (by decide) h7
  exact ⟨h2,h3,h4,h5,h6⟩

lemma two_arms (hg : Girth G) (ha : Good G a) (hb : Good G b)
    (h0 : a 0 = b 0) (h7 : a 7 = b 7) (h1 : a 1 ≠ b 1) :
    ∃ c : Ring V, Good G c ∧ c 0 = a 0 ∧ c 1 = a 1 ∧ c 13 = b 1 := by
  let f : Ring V := ![a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,b 6,b 5,b 4,b 3,b 2,b 1]
  have hs : ∀ i, G.Adj (f i) (f (i+1)) := by
    intro i
    fin_cases i
    · exact ha.step 0
    · exact ha.step 1
    · exact ha.step 2
    · exact ha.step 3
    · exact ha.step 4
    · exact ha.step 5
    · exact ha.step 6
    · change G.Adj (a 7) (b 6)
      rw [h7]
      exact (hb.step 6).symm
    · exact (hb.step 5).symm
    · exact (hb.step 4).symm
    · exact (hb.step 3).symm
    · exact (hb.step 2).symm
    · exact (hb.step 1).symm
    · change G.Adj (b 1) (a 0)
      rw [h0]
      exact (hb.step 0).symm
  refine ⟨f, ⟨shortRing hg _ hs ?_ (by decide),hs⟩,rfl,rfl,rfl⟩
  intro i
  fin_cases i
  · exact ha.inj.ne (by decide : (0 : Fin 14) ≠ 2)
  · exact ha.inj.ne (by decide : (1 : Fin 14) ≠ 3)
  · exact ha.inj.ne (by decide : (2 : Fin 14) ≠ 4)
  · exact ha.inj.ne (by decide : (3 : Fin 14) ≠ 5)
  · exact ha.inj.ne (by decide : (4 : Fin 14) ≠ 6)
  · exact ha.inj.ne (by decide : (5 : Fin 14) ≠ 7)
  · exact ha.apart hb hg h0 h1 6 6 (by decide) (by decide) (by decide)
  · change a 7 ≠ b 5
    rw [h7]
    exact hb.inj.ne (by decide)
  · exact hb.inj.ne (by decide : (6 : Fin 14) ≠ 4)
  · exact hb.inj.ne (by decide : (5 : Fin 14) ≠ 3)
  · exact hb.inj.ne (by decide : (4 : Fin 14) ≠ 2)
  · exact hb.inj.ne (by decide : (3 : Fin 14) ≠ 1)
  · change b 2 ≠ a 0
    rw [h0]
    exact hb.inj.ne (by decide)
  · exact h1.symm

variable [Fintype V] [DecidableRel G.Adj]

lemma Setup.arm_unique (S : Setup G) (ha : Good G a) (hb : Good G b)
    (h0 : a 0 = b 0) (h7 : a 7 = b 7) (h13 : a 13 = b 13)
    (hf : Forced G (a 0) (a 13)) :
    a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4 ∧ a 5 = b 5 ∧ a 6 = b 6 := by
  have h1 : a 1 = b 1 := by
    by_contra hn
    obtain ⟨d,hd,d0,d1,d13⟩ := two_arms S.girth ha hb h0 h7 hn
    rcases hf.contains S hd d0 with he|he
    · exact ha.inj.ne (by decide : (1 : Fin 14) ≠ 13) (d1.symm.trans he)
    · exact hb.inj.ne (by decide : (1 : Fin 14) ≠ 13) (d13.symm.trans (he.trans h13))
  exact ⟨h1,arm_eq S.girth ha hb h1 h7⟩

lemma Setup.by_triple (S : Setup G) (ha : Good G a) (hb : Good G b)
    (h : Forced G (a 0) (a 1)) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h13 : a 13 = b 13) (h2 : a 2 = b 2) (h4 : a 4 = b 4) : a = b := by
  have h' : Forced G (b 0) (b 1) := by rw [← h0, ← h1]; exact h
  have h3 : a 3 = b 3 := (S.two ha h).unique S (by rw [h2]; exact S.two hb h')
  have h5 : a 5 = b 5 := (S.two (ha.atIndex 2) (S.two ha h)).unique S
    (by change Forced G (a 4) (b 5); rw [h4]; exact S.two (hb.atIndex 2) (S.two hb h'))
  have h12a := (S.alternating ha h 12).mpr (by decide)
  have h12b := (S.alternating hb h' 12).mpr (by decide)
  have h12 : a 12 = b 12 := (h12a.symm S).unique S
    (by change Forced G (a 13) (b 12); rw [h13]; exact h12b.symm S)
  have hrest : a 11=b 11 ∧ a 10=b 10 ∧ a 9=b 9 ∧ a 8=b 8 ∧ a 7=b 7 ∧ a 6=b 6 :=
    S.arm_unique (ha.atIndex 12).flip (hb.atIndex 12).flip h12 h5 h13 h12a
  obtain ⟨h11,h10,h9,h8,h7,h6⟩ := hrest
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13

end Fourteen.Missing
end

section
/-
# Two nonmatching colors cannot distinguish the local directions

Write the labels of the seven nonmatching edges in cyclic order, using the
number of 14-cycles incident with that edge. Mark incidence of a chosen multiplicity.
If they distinguish the two nonmatching directions at one vertex, then
they do so everywhere. Three consecutive labels now determine the next one
by transitivity and five-edge uniqueness, also when compared with the reversed word. Every cyclic word satisfying
this condition on seven positions is constant. This contradicts the
existence of two different 14-cycles through any nonmatching edge.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Fourteen.Missing

/- Binary three-letter continuations respecting reversal have no orbit of length seven. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma seven_letters (w : Fin 7 → Bool)
    (h : ∀ i j, w i = w j → w (i+1) = w (j+1) → w (i+2) = w (j+2) →
      w (i+3) = w (j+3))
    (g : ∀ i, w i = w (i+2) → w (i+3) = w (i-1)) :
    w 0 = w 1 := by
  have aux : ∀ a b c d e f g : Bool,
      let v : Fin 7 → Bool := ![a,b,c,d,e,f,g]
      (∀ i, v i = v (i+2) → v (i+3) = v (i-1)) →
      (∀ i j, v i = v j → v (i+1) = v (j+1) → v (i+2) = v (j+2) →
        v (i+3) = v (j+3)) → v 0 = v 1 :=
    by decide +kernel
  have he : w = ![w 0,w 1,w 2,w 3,w 4,w 5,w 6] := by funext i; fin_cases i <;> rfl
  rw [he] at h g ⊢
  exact aux _ _ _ _ _ _ _ g h

variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {x y u v w : V} [Fintype V]

noncomputable def mark (r : ℕ) (G : SimpleGraph V) (x y : V) : Bool :=
  decide ((side G x y).card = r)

variable {r : ℕ}

lemma mark_map (g : G ≃g G) (x y : V) : mark r G (g x) (g y) = mark r G x y := by
  unfold mark
  rw [side_map]

lemma mark_symm (G : SimpleGraph V) (x y : V) : mark r G x y = mark r G y x := by
  unfold mark
  rw [symmetricSide x y]

def Distinct (r : ℕ) (G : SimpleGraph V) :=
  ∀ x y p q, Forced G x y → G.Adj x p → G.Adj x q →
    p ≠ y → q ≠ y → mark r G x p = mark r G x q → p = q

section Incidence
variable [DecidableRel G.Adj]

lemma Setup.distinct (S : Setup G) (hs : Star G x y u v)
    (hf : Forced G x y) (hm : mark r G x u ≠ mark r G x v) : Distinct r G := by
  intro z f p q hz hp hq hpf hqf he
  obtain ⟨g,hg⟩ := S.vt z x
  have hy : g f = y := (hz.map S g).unique S (by rw [hg]; exact hf)
  have hport (t : V) (ht : G.Adj z t) (htf : t ≠ f) : g t = u ∨ g t = v := by
    apply (three S.cubic hs.e hs.f hs.g (z := g t) (by rw [← hg]; exact g.map_rel_iff.mpr ht)
      hs.ne1 hs.ne2 hs.ne3).resolve_left
    rw [← hy]
    exact g.injective.ne htf
  have he' : mark r G x (g p) = mark r G x (g q) := by rw [← hg,mark_map,mark_map]; exact he
  apply g.injective
  rcases hport p hp hpf with hpu|hpv <;> rcases hport q hq hqf with hqu|hqv
  · exact hpu.trans hqu.symm
  · exact (hm (by rw [hpu,hqv] at he'; exact he')).elim
  · exact (hm (by rw [hpv,hqu] at he'; exact he'.symm)).elim
  · exact hpv.trans hqv.symm

/-- Knowing the label before and after a matching edge uniquely specifies
the adjacent nonmatching edges once the root of that edge is fixed. -/
lemma Setup.by_marks (S : Setup G) (hd : Distinct r G)
    (ha : Good G a) (hb : Good G b)
    (hf : Forced G (a 0) (a 1)) (hf' : Forced G (b 0) (b 1)) (h0 : a 0 = b 0)
    (hp : mark r G (a 0) (a 13) = mark r G (b 0) (b 13))
    (hq : mark r G (a 1) (a 2) = mark r G (b 1) (b 2))
    (hr : mark r G (a 3) (a 4) = mark r G (b 3) (b 4)) : a = b := by
  have h1 := hf.unique S (u := b 1) (by rw [h0]; exact hf')
  have h2 : a 2 = b 2 := hd _ _ _ _ (hf.symm S) (ha.step 1)
    (by rw [h1];exact hb.step 1) (ha.inj.ne (by decide))
    (by rw [h0];exact hb.inj.ne (by decide)) (by rw [hq,h1])
  have h3 : a 3 = b 3 := (S.two ha hf).unique S (by rw [h2]; exact S.two hb hf')
  refine S.by_triple ha hb hf h0 h1 ?_ h2 ?_
  · refine hd _ _ _ _ hf (ha.step 13).symm ?_ (ha.inj.ne (by decide)) ?_ ?_
    · rw [h0]; exact (hb.step 13).symm
    · rw [h1]; exact hb.inj.ne (by decide)
    · rw [hp,h0]
  · refine hd _ _ _ _ ((S.two ha hf).symm S) (ha.step 3) ?_ (ha.inj.ne (by decide)) ?_ ?_
    · rw [h3]; exact hb.step 3
    · rw [h2]; exact hb.inj.ne (by decide)
    · rw [hr,h3]

lemma Setup.next_mark (S : Setup G) (hd : Distinct r G)
    (ha : Good G a) (hb : Good G b)
    (hf : Forced G (a 0) (a 1)) (hf' : Forced G (b 0) (b 1))
    (hp : mark r G (a 0) (a 13) = mark r G (b 0) (b 13))
    (hq : mark r G (a 1) (a 2) = mark r G (b 1) (b 2))
    (hr : mark r G (a 3) (a 4) = mark r G (b 3) (b 4)) :
    mark r G (a 5) (a 6) = mark r G (b 5) (b 6) := by
  obtain ⟨g,hg⟩ := S.vt (a 0) (b 0)
  have he : g ∘ a = b := by
    refine S.by_marks hd (ha.map g) hb (hf.map S g) hf' hg ?_ ?_ ?_
    · simpa only [comp_apply,mark_map] using hp
    · simpa only [comp_apply,mark_map] using hq
    · simpa only [comp_apply,mark_map] using hr
  rw [← he,comp_apply,comp_apply,mark_map]


lemma Setup.palindrome (S : Setup G) (hd : Distinct r G) (ha : Good G a)
    (hf : Forced G (a 0) (a 1)) (hp : mark r G (a 0) (a 13) = mark r G (a 3) (a 4)) :
    mark r G (a 5) (a 6) = mark r G (a 12) (a 11) :=
  S.next_mark hd ha (ha.atIndex 3).flip hf ((S.two ha hf).symm S)
    hp (mark_symm G _ _) hp.symm

end Incidence

def slot (i : Fin 7) : Fin 14 := ⟨2*i.val,by omega⟩

noncomputable def word (r : ℕ) (G : SimpleGraph V) (c : Ring V) (i : Fin 7) : Bool :=
  mark r G (c (slot i)) (c (13 + slot i))

lemma word_1 (G : SimpleGraph V) (c : Ring V) (i : Fin 7) :
    word r G c (i+1) = mark r G (c (1+slot i)) (c (2+slot i)) := by
  rw [mark_symm]
  fin_cases i <;> rfl

lemma word_2 (G : SimpleGraph V) (c : Ring V) (i : Fin 7) :
    word r G c (i+2) = mark r G (c (3+slot i)) (c (4+slot i)) := by
  rw [mark_symm]
  fin_cases i <;> rfl

lemma word_3 (G : SimpleGraph V) (c : Ring V) (i : Fin 7) :
    word r G c (i+3) = mark r G (c (5+slot i)) (c (6+slot i)) := by
  rw [mark_symm]
  fin_cases i <;> rfl

lemma word_back (G : SimpleGraph V) (c : Ring V) (i : Fin 7) :
    word r G c (i-1) = mark r G (c (12+slot i)) (c (11+slot i)) := by
  fin_cases i <;> rfl

variable [DecidableRel G.Adj]
lemma Setup.constant_mark (S : Setup G) (hd : Distinct r G)
    (hc : Good G c) (hf : Forced G (c 0) (c 1)) :
    mark r G (c 0) (c 13) = mark r G (c 1) (c 2) := by
  have rot (i : Fin 7) : Forced G (atIndex c (slot i) 0) (atIndex c (slot i) 1) := by
    unfold atIndex
    rw [zero_add,add_comm 1]
    exact (S.alternating hc hf _).mpr (by fin_cases i <;> decide)
  have hw : word r G c 0 = word r G c 1 := by
    apply seven_letters
    · intro i j hi hj hk
      rw [word_1,word_1] at hj
      rw [word_2,word_2] at hk
      rw [word_3,word_3]
      apply S.next_mark hd (hc.atIndex (slot i)) (hc.atIndex (slot j)) (rot i) (rot j) _ hj hk
      simpa only [atIndex,zero_add,word] using hi
    · intro i hi
      rw [word_2] at hi
      rw [word_3,word_back]
      apply S.palindrome hd (hc.atIndex (slot i)) (rot i)
      simpa only [atIndex,zero_add,word] using hi
  rw [show (1 : Fin 7) = 0 + 1 from rfl,word_1] at hw
  exact hw

lemma Setup.constant_next (S : Setup G) (hd : Distinct r G)
    (hc : Good G c) (hf : Forced G (c 0) (c 1)) :
    mark r G (c 1) (c 2) = mark r G (c 3) (c 4) :=
  (mark_symm G _ _).trans (S.constant_mark hd (hc.atIndex 2) (S.two hc hf))

def Single (G : SimpleGraph V) :=
  ∀ x y, G.Adj x y → ¬ Forced G x y → (side G x y).card = 1

lemma Setup.distinct_one (S : Setup G) (hd : Distinct r G) : Single G := by
  intro x y hx hn
  have hle : (side G x y).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha',ha0,ha1⟩ := ms.mp ha
    obtain ⟨hb',hb0,hb1⟩ := ms.mp hb
    have hfa := S.next ha' (by rw [ha0,ha1]; exact hn)
    have hfb := S.next hb' (by rw [hb0,hb1]; exact hn)
    have hp : mark r G (shift a 0) (shift a 13) = mark r G (shift b 0) (shift b 13) := by
      change mark r G (a 1) (a 0) = mark r G (b 1) (b 0)
      rw [ha0,hb0,ha1,hb1]
    have hq := (S.constant_mark hd ha'.shift hfa).symm.trans
      (hp.trans (S.constant_mark hd hb'.shift hfb))
    have hr := (S.constant_next hd ha'.shift hfa).symm.trans
      (hq.trans (S.constant_next hd hb'.shift hfb))
    have he := S.by_marks hd ha'.shift hb'.shift hfa hfb (ha1.trans hb1.symm) hp hq hr
    funext i
    simpa [shift] using congrFun he (i-1)
  exact le_antisymm hle (card_pos.mpr (S.used _ _ hx))

end Fourteen.Missing
end

section
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical

namespace Fourteen.Missing
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {a b c : Ring V} {x y u v p q : V}

lemma Forced.peripheral (h : Forced G x y) (S : Setup G) (ne : u ≠ y) :
    ¬ Forced G x u := fun g => ne (g.unique S h)

lemma Setup.uniform_pair (S : Setup G) (h : ¬ Single G)
    (hf : Forced G x y) (hu : G.Adj x u) (hv : G.Adj x v)
    (un : u ≠ y) (vn : v ≠ y) :
    (side G x u).card=(side G x v).card := by
  by_cases he : u=v
  · rw [he]
  by_contra hne
  have T : Star G x y u v := ⟨hf.1,hu,hv,un.symm,vn.symm,he⟩
  exact h (S.distinct_one (S.distinct (r := (side G x v).card) T hf (by simp [mark,hne])))

lemma Setup.equal_sides (S : Setup G) (h : ¬ Single G)
    (hf : Forced G x y) (hu : G.Adj x u) (hv : G.Adj y v)
    (un : u ≠ y) (vn : v ≠ x) :
    (side G x u).card=(side G y v).card := by
  obtain ⟨g,e⟩ := S.vt x y
  have hg : g y = x := (hf.map S g).unique S (by rw [e];exact hf.symm S)
  rw [← side_map g x u,e]
  exact S.uniform_pair h (hf.symm S) (by rw [← e];exact g.map_rel_iff.mpr hu) hv
    (by rw [← hg];exact g.injective.ne un) vn

lemma Setup.incoming (S : Setup G) (hf : Forced G x y) (un : u ≠ y) :
    (turn G x y u).card = (side G x u).card := by
  rw [symmetricTurn x y u]
  suffices turn G x u y = side G x u by rw [this]
  ext a
  rw [mt,ms]
  exact ⟨fun ⟨ga,e,f,_⟩ => ⟨ga,e,f⟩,fun ⟨ga,e,f⟩ =>
    ⟨ga,e,f,(hf.contains S ga e).resolve_left (by rw [f];exact un)⟩⟩

noncomputable def exits (G : SimpleGraph V) (x y v : V) :=
  (side G x y).filter fun c => c 2 = v

omit [DecidableRel G.Adj] in
lemma ex : c ∈ exits G x y v ↔ Good G c ∧ c 0=x ∧ c 1=y ∧ c 2=v := by
  simp [exits,ms,and_assoc]

omit [Fintype V] [DecidableRel G.Adj] in
lemma rev_invol (c : Ring V) : rev (rev c) = c := by funext i; simp [rev]

omit [DecidableRel G.Adj] in
lemma exits_card (G : SimpleGraph V) (x y v : V) :
    (exits G x y v).card = (turn G y x v).card := by
  have h : (turn G y x v).image rev = exits G x y v := by
    ext c
    rw [mem_image,ex]
    constructor
    · rintro ⟨d,hd,rfl⟩
      obtain ⟨g,e,f,h⟩ := mt.mp hd
      exact ⟨g.rev,f,e,h⟩
    · rintro ⟨g,e,f,h⟩
      exact ⟨_,mt.mpr ⟨g.rev,f,e,h⟩,rev_invol c⟩
  rw [← h]
  exact card_image_of_injective _ (show Injective (rev (V := V)) from
    LeftInverse.injective (fun c => rev_invol c))

def Determined (G : SimpleGraph V) (x y : V) := ∀ a b : Ring V, Good G a → Good G b →
  a 0=x → b 0=x → a 1=y → b 1=y → a 13=b 13 → a 2=b 2

lemma Setup.all_determined (S : Setup G) (hf : Forced G x y) (hd : Determined G x y)
    (hf' : Forced G u v) : Determined G u v := by
  intro a b ga gb e f h k j
  obtain ⟨g,hg⟩ := S.vt u x
  have he := (hf'.map S g).unique S (u := y) (by rw [hg]; exact hf)
  exact g.injective (hd _ _ (ga.map g) (gb.map g) (by simp [e,hg]) (by simp [f,hg])
    (by simp [h,he]) (by simp [k,he]) (congrArg g j))

lemma Setup.single_of_determined (S : Setup G) (hf : Forced G x y) (hd : Determined G x y) :
    Single G := by
  intro z w h hn
  refine le_antisymm (card_le_one.mpr ?_) (card_pos.mpr (S.used _ _ h))
  intro a ha b hb
  obtain ⟨ga,e,f⟩ := ms.mp ha
  obtain ⟨gb,e',f'⟩ := ms.mp hb
  have h0 := e.trans e'.symm
  have h1 := f.trans f'.symm
  have hfa := S.next ga (by rwa [e,f])
  have hfb := S.next gb (by rwa [e',f'])
  have h2 := hfa.unique S (u := b 2) (by rw [h1]; exact hfb)
  have h3 : a 3=b 3 := S.all_determined hf hd hfa _ _ ga.shift gb.shift rfl h1.symm rfl h2.symm h0
  have h4 : a 4=b 4 := (S.two ga.shift hfa).unique S (u := b 4)
    (by change Forced G (a 3) (b 4);rw [h3];exact S.two gb.shift hfb)
  have h5 : a 5=b 5 := S.all_determined hf hd (S.two ga.shift hfa) _ _
    (ga.atIndex 3) (gb.atIndex 3) rfl h3.symm rfl h4.symm h2
  have eq := S.by_triple ga.shift gb.shift hfa h1 h2 h0 h3 h5
  funext i
  simpa [shift] using congrFun eq (i-1)

end Fourteen.Missing
end

section
/-
# Exterior paths along a tetradecagon

A detour replaces a three-edge segment of a central tetradecagon by the
complementary eleven-edge arc of another tetradecagon. At each endpoint
the complementary arc must leave via the third edge.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Fourteen
namespace Clean
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {i j : Fin 14}

/-- An oriented arm leaves the central tetradecagon at position i. -/
structure Arm (G : SimpleGraph V) (c a : Ring V) (i : Fin 14) : Prop where
  good : Good G a
  origin : a 0 = c i
  forward : a 1 ≠ c (1+i)
  backward : a 1 ≠ c (13+i)

structure Detour (G : SimpleGraph V) (c a : Ring V) (i : Fin 14) : Prop where
  left : Arm G c (flip a) i
  right : Arm G c (atIndex a 3) (3+i)

def interior (a : Ring V) (u : Fin 10) : V := a ⟨4+u.val,by omega⟩

def fromLeft (u : Fin 10) : Fin 14 := ⟨10-u.val,by omega⟩
def fromRight (u : Fin 10) : Fin 14 := ⟨1+u.val,by omega⟩

lemma at_left (a : Ring V) (u : Fin 10) : flip a (fromLeft u) = interior a u := by
  fin_cases u <;> rfl

lemma at_right (a : Ring V) (u : Fin 10) :
    atIndex a 3 (fromRight u) = interior a u := by
  fin_cases u <;> rfl

lemma Arm.avoids (hg : Girth G) (hc : Good G c) (h : Arm G c a i)
    (k : Fin 14) (hl : 0 < k.val) (hu : k.val ≤ 6) (j : Fin 14) :
    a k ≠ c j := by
  by_cases he : j = i
  · subst j
    rw [← h.origin]
    exact h.good.inj.ne (by omega)
  have hh : ∀ i j : Fin 14, j ≠ i →
      (j-i ≠ 0 ∧ (j-i).val ≤ 7) ∨ (i-j ≠ 0 ∧ (i-j).val ≤ 7) := by decide
  rcases hh i j he with hd|hd
  · have ha := h.good.apart (hc.atIndex i) hg (by simpa [atIndex] using h.origin)
      h.forward k (j-i) (by omega) hd.1 (by omega)
    simpa only [atIndex, sub_add_cancel] using ha
  · have ha := h.good.apart (hc.atIndex i).flip hg
      (by simpa [flip,atIndex] using h.origin) h.backward k (i-j)
      (by omega) hd.1 (by omega)
    simpa only [flip,atIndex,neg_sub,sub_add_cancel] using ha

lemma Detour.avoids (hg : Girth G) (hc : Good G c) (h : Detour G c a i)
    (u : Fin 10) (j : Fin 14) : interior a u ≠ c j := by
  by_cases he : u.val < 5
  · rw [← at_right]
    exact h.right.avoids hg hc _ (by simp [fromRight]) (by simp [fromRight]; omega) j
  · rw [← at_left]
    exact h.left.avoids hg hc _ (by simp [fromLeft]) (by simp [fromLeft]; omega) j

lemma Detour.inj (h : Detour G c a i) : Injective (interior a) := by
  intro u v he
  rw [← at_right, ← at_right] at he
  have hh := h.right.good.inj he
  apply Fin.ext
  simpa [fromRight] using congrArg Fin.val hh

lemma join {p q : ℕ → V} {m n : ℕ} (hp : Path G p m) (hq : Path G q n)
    (hm : 0 < m) (he : p m = q 0) (hn : p (m-1) ≠ q 1) :
    ∃ f : ℕ → V, Path G f (m+n) ∧ f 0 = p 0 ∧ f 1 = p 1 ∧ f (m+n) = q n := by
  let f := fun i => if i < m then p i else q (i-m)
  have h1 (i) (hi : i ≤ m) : f i = p i := by
    rcases hi.eq_or_lt with rfl|hh
    · simp [f,he]
    · simp [f,hh]
  have h2 (i) (hi : m ≤ i) : f i = q (i-m) := by simp [f, not_lt.mpr hi]
  refine ⟨f,?_,h1 0 (by omega),h1 1 hm,by rw [h2 _ (by omega),Nat.add_sub_cancel_left]⟩
  constructor
  · intro i hi
    by_cases h : i < m
    · rw [h1 _ h.le,h1 _ h]
      exact hp.step _ h
    · rw [h2 _ (by omega), h2 _ (by omega), show i+1-m=i-m+1 by omega]
      exact hq.step _ (by omega)
  · intro i hi
    by_cases h : i+2 ≤ m
    · rw [h1 _ (by omega),h1 _ h]
      exact hp.nb _ (by omega)
    by_cases h' : m ≤ i
    · rw [h2 _ h',h2 _ (by omega),show i+2-m=i-m+2 by omega]
      exact hq.nb _ (by omega)
    rw [h1 _ (by omega), h2 _ (by omega),show i+2-m=1 by omega,
      show i=m-1 by omega]
    exact hn

/-- If two exterior vertices were identified, the two arms and a short
intervening arc on the central tetradecagon would violate the girth bound. -/
lemma Arm.apart_forward (hg : Girth G) (hc : Good G c)
    (ha : Arm G c a i) (hb : Arm G c b j) (k l : Fin 14)
    (hk : 0 < k.val) (hl : 0 < l.val) (hij : i ≠ j)
    (h : k.val + l.val + (j-i).val < 14) : a k ≠ b l := by
  have hd : 0 < (j-i).val := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr hij.symm)
  have hor : atIndex c i (↑(j-i).val) = b 0 := by
    simpa [atIndex] using hb.origin.symm
  have hpre : atIndex c i (↑((j-i).val-1)) ≠ b 1 := by
    have ht : ∀ i j : Fin 14, i ≠ j →
        (↑((j-i).val-1) : Fin 14)+i = 13+j := by decide
    unfold atIndex
    rw [ht i j hij]
    exact hb.backward.symm
  obtain ⟨p,hp,h0,h1,he⟩ := join ((hc.atIndex i).path (j-i).val) (hb.good.path l.val)
    hd hor (by simpa using hpre)
  have hx := Path.fork hg (ha.good.path k.val) hp
    (by simpa [atIndex] using ha.origin.trans (by simpa [atIndex] using h0.symm))
    (by rw [h1]; simpa [atIndex] using ha.forward) hk (by omega) (by omega)
  rw [he] at hx
  simpa using hx

end Clean
end Fourteen
end

section
/-
# Two adjacent detours produce a 32-cycle

Take the exterior arcs from 0 to 3 and from 2 to 5, each of length 11.
Join them by the edge 3 to 2 and the nine-edge path 5 to 0. Interior
points cannot coincide, since their distances through the two left
endpoints and through the two right endpoints sum to 26.
-/
namespace Fourteen.Clean
open SimpleGraph Function
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {i : Fin 14}

lemma Detour.enter (h : Detour G c a i) : G.Adj (c i) (interior a 9) := by
  rw [← h.left.origin]
  exact h.left.good.step 0

lemma Detour.exit (h : Detour G c a i) : G.Adj (interior a 0) (c (3+i)) := by
  rw [← h.right.origin]
  exact (h.right.good.step 0).symm

lemma Detour.apart (hg : Girth G) (hc : Good G c)
    (ha : Detour G c a 0) (hb : Detour G c b 2) (u v : Fin 10) :
    interior a u ≠ interior b v := by
  by_cases h : u.val+v.val ≤ 9
  · rw [← at_right,← at_right]
    apply ha.right.apart_forward hg hc hb.right _ _ (by simp [fromRight]) (by simp [fromRight])
      (by decide)
    change 1+u.val+(1+v.val)+2 < 14
    omega
  · rw [← at_left,← at_left]
    apply ha.left.apart_forward hg hc hb.left _ _ (by simp [fromLeft]) (by simp [fromLeft])
      (by decide)
    change 10-u.val+(10-v.val)+2 < 14
    omega

abbrev Tag := Fin 14 ⊕ Fin 10 ⊕ Fin 10

def put (c a b : Ring V) : Tag → V
  | .inl i => c i
  | .inr (.inl i) => interior a i
  | .inr (.inr i) => interior b i

lemma put_inj (hg : Girth G) (hc : Good G c)
    (ha : Detour G c a 0) (hb : Detour G c b 2) : Injective (put c a b) := by
  rintro (i|i|i) (j|j|j) he
  · exact congrArg Sum.inl (hc.inj he)
  · exact (ha.avoids hg hc j i he.symm).elim
  · exact (hb.avoids hg hc j i he.symm).elim
  · exact (ha.avoids hg hc i j he).elim
  · exact congrArg (fun t => Sum.inr (Sum.inl t)) (ha.inj he)
  · exact (ha.apart hg hc hb i j he).elim
  · exact (hb.avoids hg hc i j he).elim
  · exact (ha.apart hg hc hb j i he.symm).elim
  · exact congrArg (fun t => Sum.inr (Sum.inr t)) (hb.inj he)

def order : Fin 32 → Tag :=
  ![.inl 0,
    .inr (.inl 9),.inr (.inl 8),.inr (.inl 7),.inr (.inl 6),.inr (.inl 5),
    .inr (.inl 4),.inr (.inl 3),.inr (.inl 2),.inr (.inl 1),.inr (.inl 0),
    .inl 3,.inl 2,
    .inr (.inr 9),.inr (.inr 8),.inr (.inr 7),.inr (.inr 6),.inr (.inr 5),
    .inr (.inr 4),.inr (.inr 3),.inr (.inr 2),.inr (.inr 1),.inr (.inr 0),
    .inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13]

set_option maxRecDepth 20000 in
lemma order_inj : Injective order := by decide

theorem cycle32 (hg : Girth G) (hc : Good G c)
    (ha : Detour G c a 0) (hb : Detour G c b 2) : cycleGraph 32 ⊑ G := by
  apply makeCycle _ ((put_inj hg hc ha hb).comp order_inj)
  intro i
  fin_cases i
  · exact ha.enter
  · exact ha.left.good.step 1
  · exact ha.left.good.step 2
  · exact ha.left.good.step 3
  · exact ha.left.good.step 4
  · exact ha.left.good.step 5
  · exact ha.left.good.step 6
  · exact ha.left.good.step 7
  · exact ha.left.good.step 8
  · exact ha.left.good.step 9
  · exact ha.exit
  · exact (hc.step 2).symm
  · exact hb.enter
  · exact hb.left.good.step 1
  · exact hb.left.good.step 2
  · exact hb.left.good.step 3
  · exact hb.left.good.step 4
  · exact hb.left.good.step 5
  · exact hb.left.good.step 6
  · exact hb.left.good.step 7
  · exact hb.left.good.step 8
  · exact hb.left.good.step 9
  · exact hb.exit
  · exact hc.step 5
  · exact hc.step 6
  · exact hc.step 7
  · exact hc.step 8
  · exact hc.step 9
  · exact hc.step 10
  · exact hc.step 11
  · exact hc.step 12
  · exact hc.step 13

end Fourteen.Clean
end

section
namespace Fourteen.Missing
open SimpleGraph Function
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}

theorem adjacent_clean (hg : Girth G) (hc : Good G c) (ha : Good G a) (hb : Good G b)
    (ha0 : a 0=c 0) (ha1 : a 1=c 1) (ha2 : a 2=c 2) (ha3 : a 3=c 3)
    (ha13 : a 13≠c 13) (ha4 : a 4≠c 4)
    (hb0 : b 0=c 2) (hb1 : b 1=c 3) (hb2 : b 2=c 4) (hb3 : b 3=c 5)
    (hb13 : b 13≠c 1) (hb4 : b 4≠c 6) : cycleGraph 32 ⊑ G := by
  have ad : Clean.Detour G c a 0 := by
    refine ⟨⟨ha.flip,ha0,?_,ha13⟩,⟨ha.atIndex 3,ha3,ha4,?_⟩⟩
    · change a 13 ≠ c 1
      rw [← ha1]
      exact ha.inj.ne (by decide)
    · change a 4 ≠ c 2
      rw [← ha2]
      exact ha.inj.ne (by decide)
  have bd : Clean.Detour G c b 2 := by
    refine ⟨⟨hb.flip,hb0,?_,hb13⟩,⟨hb.atIndex 3,hb3,hb4,?_⟩⟩
    · change b 13 ≠ c 3
      rw [← hb1]
      exact hb.inj.ne (by decide)
    · change b 4 ≠ c 4
      rw [← hb2]
      exact hb.inj.ne (by decide)
  exact Clean.cycle32 hg hc ad bd

end Fourteen.Missing
end

section
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Fourteen.Missing
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {a b c : Ring V} {x y u v p q : V}

lemma Setup.all_pairs (S : Setup G) (h : ¬ Single G)
    (hf : Forced G x y) (hu : G.Adj x u) (hv : G.Adj y v)
    (un : u ≠ y) (vn : v ≠ x) :
    ∃ a : Ring V, Good G a ∧ a 0=x ∧ a 1=y ∧ a 13=u ∧ a 2=v := by
  by_contra hn
  obtain ⟨w,hw,vw,xw⟩ := fourth S.cubic hv hf.1.symm vn
  have next (a : Ring V) (ga : Good G a) (e : a 0=x) (f : a 1=y) : a 2=v ∨ a 2=w := by
    have g : G.Adj y (a 2) := by rw [← f];exact ga.step 1
    rcases three S.cubic hv hf.1.symm hw g vn vw xw with he|he|he
    · exact .inl he
    · exact (ga.inj.ne (by decide : (2 : Fin 14) ≠ 0) (he.trans e.symm)).elim
    · exact .inr he
  have he : turn G x y u = exits G x y w := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨ga,e,f,k⟩ := mt.mp ha
      exact ex.mpr ⟨ga,e,f,(next a ga e f).resolve_left (fun q => hn ⟨a,ga,e,f,k,q⟩)⟩
    · rw [S.incoming hf un,exits_card,S.incoming (hf.symm S) xw.symm,S.equal_sides h hf hu hw un xw.symm]
  apply h
  apply S.single_of_determined hf
  intro a b ga gb e e' f f' k
  by_cases g : b 13 = u
  · have ha : a ∈ turn G x y u := mt.mpr ⟨ga,e,f,k.trans g⟩
    have hb : b ∈ turn G x y u := mt.mpr ⟨gb,e',f',g⟩
    rw [he] at ha hb
    exact (ex.mp ha).2.2.2.trans (ex.mp hb).2.2.2.symm
  have aux (c) (gc : Good G c) (u₀ : c 0=x) (u₁ : c 1=y) (u₂ : c 13 ≠ u) : c 2=v := by
    apply (next _ gc u₀ u₁).resolve_right
    intro q
    have hc : c ∈ exits G x y w := ex.mpr ⟨gc,u₀,u₁,q⟩
    rw [← he] at hc
    exact u₂ (mt.mp hc).2.2.2
  exact (aux a ga e f (by rwa [k])).trans (aux b gb e' f' g).symm

def UniquePair (G : SimpleGraph V) (c : Ring V) :=
  ∀ a, Good G a → a 0=c 0 → a 1=c 1 → a 13=c 13 → a 2=c 2 → a=c

omit [Fintype V] [DecidableRel G.Adj] in
lemma UniquePair.rev {c : Ring V} (h : UniquePair G c) : UniquePair G (rev c) := by
  intro a ga e f k l
  have he := h _ ga.rev f e l k
  exact (rev_invol a).symm.trans (congrArg Fourteen.rev he)

def Alter (G : SimpleGraph V) (c : Ring V) :=
  ∃ a : Ring V, Good G a ∧ a 0=c 0 ∧ a 1=c 1 ∧ a 2=c 2 ∧ a 3=c 3 ∧ a 13 ≠ c 13 ∧ a 4 ≠ c 4

lemma Setup.alter_unique (S : Setup G) (h : ¬ Single G)
    (gc : Good G c) (hf : Forced G (c 0) (c 1)) (un : UniquePair G c) : Alter G c := by
  obtain ⟨v,hv,h2,h4⟩ := fourth S.cubic (gc.step 2).symm (gc.step 3) (gc.inj.ne (by decide))
  obtain ⟨a,ga,e,f,k,l⟩ := S.all_pairs h (S.two gc hf) (gc.step 1).symm hv
    (gc.inj.ne (by decide)) h2.symm
  let b := atIndex a 12
  have gb := ga.atIndex 12
  have b1 : b 1=c 1 := k
  have b2 : b 2=c 2 := e
  have b3 : b 3=c 3 := f
  have b4 : b 4 ≠ c 4 := fun he => h4 (he.symm.trans l)
  have fn : ¬ Forced G (b 1) (b 2) := by rw [b1,b2];exact S.not_next gc hf
  have f0 : Forced G (b 1) (b 0) := (S.either gb.shift).resolve_left fn
  have b0 := f0.unique S (u := c 0) (by rw [b1];exact hf.symm S)
  exact ⟨b,gb,b0,b1,b2,b3,fun he => b4 (congrFun (un b gb b0 b1 he b2) 4),b4⟩

lemma Setup.alter_repeat (S : Setup G) (h : ¬ Single G)
    (gc : Good G c) (hf : Forced G (c 0) (c 1))
    (un : ∀ d, Good G d → Forced G (d 0) (d 1) → ¬ UniquePair G d) : Alter G c := by
  obtain ⟨v,hv,h1,h13⟩ := fourth S.cubic (gc.step 0) (gc.step 13).symm (gc.inj.ne (by decide))
  obtain ⟨a,ga,e,f,k,l⟩ := S.all_pairs h hf hv (gc.step 1) h1.symm (gc.inj.ne (by decide))
  have ha : Forced G (a 0) (a 1) := by rw [e,f];exact hf
  have h3 := (S.two ga ha).unique S (u := c 3) (by rw [l];exact S.two gc hf)
  have h13' : a 13 ≠ c 13 := by rw [k];exact h13.symm
  by_cases h4 : a 4=c 4
  · have hn := un a ga ha
    unfold UniquePair at hn
    push Not at hn
    obtain ⟨b,gb,e',f',k',l',hne⟩ := hn
    have hb : Forced G (b 0) (b 1) := by rw [e',f'];exact ha
    have b3 := (S.two gb hb).unique S (u := a 3) (by rw [l'];exact S.two ga ha)
    exact ⟨b,gb,e'.trans e,f'.trans f,l'.trans l,b3.trans h3,(by rwa [k']),
      fun q => hne (S.by_triple gb ga hb e' f' k' l' (q.trans h4.symm))⟩
  exact ⟨a,ga,e,f,l,h3,h13',h4⟩

lemma Setup.spliced (S : Setup G) (gc : Good G c)
    (u : Alter G c) (v : Alter G (rev c)) : cycleGraph 32 ⊑ G := by
  obtain ⟨b,gb,b0,b1,b2,b3,b13,b4⟩ := u
  obtain ⟨a,ga,a0,a1,a2,a3,a13,a4⟩ := v
  exact adjacent_clean S.girth (gc.atIndex 12) (ga.atIndex 3).flip gb
    a3 a2 a1 a0 a4 a13 b0 b1 b2 b3 b13 b4

lemma Setup.repeated (S : Setup G) (h : ¬ Single G) : cycleGraph 32 ⊑ G := by
  by_cases hu : ∃ c, Good G c ∧ Forced G (c 0) (c 1) ∧ UniquePair G c
  · obtain ⟨c,gc,hf,un⟩ := hu
    exact S.spliced gc (S.alter_unique h gc hf un) (S.alter_unique h gc.rev (hf.symm S) un.rev)
  push Not at hu
  obtain ⟨x,_⟩ := S.missing
  obtain ⟨y,hf⟩ := S.exists_forced x
  obtain ⟨c,hc⟩ := S.used x y hf.1
  obtain ⟨gc,e,f⟩ := ms.mp hc
  have ff : Forced G (c 0) (c 1) := by rw [e,f];exact hf
  exact S.spliced gc (S.alter_repeat h gc ff hu) (S.alter_repeat h gc.rev (ff.symm S) hu)

end Fourteen.Missing
end

section
/-
# Length choices on a ring of tetradecagons

Consecutive tetradecagons share a single matching edge. A path through one
tetradecagon takes the short or the long arc between the two matching edges,
excluding those edges. Switching the arc changes both ends. The shared
edge is traversed precisely when the chosen ends disagree.

The two end tetradecagons have short lengths 1, 3 or 5. Between them are m ≥ 1
tetradecagons with short length 1, and all junctions between these m tetradecagons
skip the shared edge in the all-short configuration. The three other
junctions are unrestricted. This module proves the arithmetic alone.
-/

namespace Q14Dyadic

/-- Gap indices 0, 1, 2 mean short lengths 1, 3, 5. A true choice takes the complementary arc. -/
def arc (gap : Fin 3) (choice : Bool) : ℕ :=
  if choice then 11-2*gap.val else 1+2*gap.val

/-- The sign records whether the two short arcs need the shared edge. -/
def seam (sign x y : Bool) : ℕ :=
  if x = y then sign.toNat else (!sign).toNat

/-- Traverse remaining inner tetradecagons and the last junction, excluding the right end arc. -/
def spine (right q : Bool) : Bool → List Bool → ℕ
  | x, [] => seam q x right
  | x, y :: ys => seam false x y + arc 0 y + spine right q y ys

/-- The complete length for end gaps a,b, junctions p,q,t and choices A,B,xs.
The empty inner list is excluded from the theorem. -/
def cost (a b : Fin 3) (p q t A B : Bool) : List Bool → ℕ
  | [] => 0
  | x :: xs => arc a A + seam p A x + arc 0 x + spine B q x xs +
      arc b B + seam t B A

def base (m : ℕ) (a b : Fin 3) (p q t : Bool) : ℕ :=
  cost a b p q t false false (List.replicate m false)

private lemma spine_zero (B q : Bool) (m : ℕ) :
    spine B q false (List.replicate m false) = m + seam q false B := by
  induction m with
  | zero => simp [spine]
  | succ m ih =>
    change 1 + spine B q false (List.replicate m false) = _
    rw [ih]
    omega

lemma base_formula {m : ℕ} (hm : 1 ≤ m) (a b : Fin 3) (p q t : Bool) :
    base m a b p q t = m + arc a false + arc b false +
      seam p false false + seam q false false + seam t false false := by
  cases m with
  | zero => omega
  | succ n =>
    unfold base
    rw [List.replicate_succ, cost, spine_zero]
    change _ + _ + 1 + _ + _ + _ = _
    omega

lemma base_bound {m : ℕ} (hm : 1 ≤ m) (a b : Fin 3) (p q t : Bool) :
    base m a b p q t ≤ m + 13 := by
  have ha : ∀ a, arc a false ≤ 5 := by decide
  have hs : ∀ p, seam p false false ≤ 1 := by decide
  rw [base_formula hm]
  have := ha a
  have := ha b
  have := hs p
  have := hs q
  have := hs t
  omega

/-- Isolated long arcs separated by one short arc each. -/
private def marks : ℕ → List Bool → List Bool
  | 0, xs => xs
  | j+1, xs => true :: false :: marks j xs

private lemma marks_length (j : ℕ) (xs : List Bool) :
    (marks j xs).length = 2*j + xs.length := by
  induction j with
  | zero => simp [marks]
  | succ j ih =>
    rw [marks, List.length_cons, List.length_cons, ih]
    omega

private lemma marks_cost (B q : Bool) (j : ℕ) (xs : List Bool) :
    spine B q false (marks j xs) = 14*j + spine B q false xs := by
  induction j with
  | zero => simp [marks]
  | succ j ih =>
    change 12 + (2 + spine B q false (marks j xs)) = _
    rw [ih]
    omega

private lemma run_cost (B q : Bool) (k z : ℕ) :
    spine B q true (List.replicate k true ++ (false :: List.replicate z false)) =
      11*k + 2 + (z + seam q false B) := by
  induction k with
  | zero =>
    change 2 + spine B q false (List.replicate z false) = _
    rw [spine_zero]
  | succ k ih =>
    change 11 + spine B q true (List.replicate k true ++ (false :: List.replicate z false)) = _
    rw [ih]
    omega

/-- A short arc, j isolated long arcs, one run of k+1 long arcs, and z+1 short arcs. -/
private def block (j k z : ℕ) :=
  false :: marks j (true :: (List.replicate k true ++ (false :: List.replicate z false)))

private lemma block_length (j k z : ℕ) :
    (block j k z).length = 2*j+k+3+z := by
  simp only [block, List.length_cons, marks_length, List.length_append, List.length_replicate]
  omega

private lemma block_cost {m j k z : ℕ} (hm : 2*j+k+3+z = m) (a b : Fin 3) (p q t : Bool) :
    cost a b p q t false false (block j k z) = base m a b p q t + 2*(6*j+5*k+6) := by
  rw [base_formula (by omega), block, cost, marks_cost, spine, run_cost]
  have h0 : arc 0 false = 1 := rfl
  have h1 : arc 0 true = 11 := rfl
  have h2 : seam false false true = 1 := rfl
  omega

private lemma fit {m d : ℕ} (lo : 26 ≤ d) (hi : d+25 ≤ 5*m) :
    ∃ j k z : ℕ, 2*j+k+3+z = m ∧ 6*j+5*k+6 = d := by
  let j := (d-6)%5
  let k := (d-6-6*j)/5
  have h : 6*j+6 ≤ d := by unfold j; omega
  refine ⟨j,k,m-(2*j+k+3),?_,?_⟩ <;> unfold k j <;> omega

/-- Every even gain from 52 through 10m−50 can be attained without altering the end choices. -/
lemma fill {m d : ℕ} (a b : Fin 3) (p q t : Bool) (lo : 26 ≤ d) (hi : d+25 ≤ 5*m) :
    ∃ xs : List Bool, xs.length = m ∧
      cost a b p q t false false xs = base m a b p q t + 2*d := by
  obtain ⟨j,k,z,h,h'⟩ := fit lo hi
  exact ⟨block j k z, (block_length j k z).trans h, by rw [block_cost h, h']⟩

/-- For m ≥ 19 the interval of gains reaches the next power of two. -/
theorem large {m : ℕ} (hm : 19 ≤ m) (a b : Fin 3) (p q t : Bool)
    (he : base m a b p q t % 2 = 0) :
    ∃ xs : List Bool, xs.length = m ∧ ∃ e : ℕ, 2 ≤ e ∧
      cost a b p q t false false xs = 2^e := by
  let L := base m a b p q t
  let e := Nat.log 2 (L+51)
  have h1 : 1 ≤ e := Nat.le_log_of_pow_le (by decide) (by change 2 ≤ L+51; omega)
  have h2 : 2^e ≤ L+51 := Nat.pow_log_le_self 2 (by omega)
  have h3 : L+51 < 2^(e+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [Nat.pow_succ] at h3
  have h4 : L ≤ m+13 := base_bound (by omega) a b p q t
  change L % 2 = 0 at he
  obtain ⟨xs,hlen,hcost⟩ := fill (m := m) (d := 2^e - L/2) a b p q t (by omega) (by omega)
  refine ⟨xs,hlen,e+1,by omega,?_⟩
  rw [hcost, Nat.pow_succ]
  change L + 2 * (2^e - L/2) = _
  omega


/- The finite table supplies choices for the eighteen small values of m.
The key digits are a,b,p,q,t in radices 3,3,2,2,2. The answer bits
are the two end choices followed by the inner choices in traversal order.
Every entry needed in the proof is verified by the kernel below. -/
private def masks : ℕ → List ℕ
  | 1 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 6 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 61, 5]
  | 8 => [0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 10, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 0, 10, 5, 0, 0, 0, 0, 0, 9, 0, 61, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 9 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 6, 8, 0, 0, 0, 0, 0, 5, 0, 6, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 6, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 87, 0, 6, 5, 87, 8, 4]
  | 10 => [0, 0, 0, 0, 0, 5, 0, 62, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 62, 8, 10, 6, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 0, 47, 5, 10, 6, 4, 0, 0, 9, 0, 61, 4, 87, 4, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 11 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 47, 8, 6, 8, 4, 0, 0, 5, 0, 87, 4, 6, 4, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 4, 3, 4, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 5, 3, 8, 4, 8, 4, 60]
  | 12 => [0, 0, 3, 0, 3, 4, 3, 4, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 3, 8, 4, 6, 4, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61, 3, 62, 3, 4, 3, 4, 60, 0, 31, 3, 31, 3, 60, 3, 60, 171, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 13 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 86, 2, 85, 3, 4, 3, 4, 60, 0, 31, 3, 31, 3, 60, 1, 60, 169, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61, 4, 169, 4, 3, 4, 3, 87, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 340, 8, 3, 8, 3, 47, 3, 47, 87]
  | 14 => [0, 46, 2, 85, 4, 3, 1, 3, 86, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 85, 8, 2, 8, 3, 47, 1, 45, 85, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170, 8, 2, 8, 4, 3, 4, 3, 47, 169, 4, 31, 4, 31, 3, 1, 3, 87, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 15 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 85, 2, 4, 8, 4, 2, 1, 3, 47, 85, 4, 2, 1, 31, 3, 29, 1, 85, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 4, 2, 4, 60, 31, 1, 31, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 4, 2, 4, 60, 3, 1, 3, 47]
  | 16 => [43, 2, 60, 1, 46, 2, 29, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 2, 30, 1, 45, 2, 60, 1, 45, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 2, 30, 4, 60, 2, 1, 45, 3, 4, 46, 2, 1, 85, 31, 29, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 17 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 60, 1, 2, 30, 60, 1, 2, 1, 2, 169, 29, 1, 2, 3069, 29, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 2047, 1, 46, 2, 29, 1, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 30, 1, 45, 2, 2047, 1, 3]
  | 18 => [1, 43, 169, 29, 1, 85, 86, 29, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 30, 85, 60, 1, 30, 170, 86, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 23, 3070, 1, 2, 30, 170, 1, 2, 1, 2, 169, 29, 1, 2, 2047, 29, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

private def mask (m : ℕ) (a b : Fin 3) (p q t : Bool) : ℕ :=
  ((masks m)[a.val+3*b.val+9*p.toNat+18*q.toNat+36*t.toNat]?).getD 0

private def bit (x : ℕ) : Bool := decide (x % 2 = 1)

private def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, n => bit n :: bits k (n/2)

private lemma bit_count (m n : ℕ) : (bits m n).length = m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => rw [bits, List.length_cons, ih]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8000 in
private lemma small_table : ∀ m : Fin 19, ∀ a b : Fin 3, ∀ p q t : Bool,
    1 ≤ m.val → base m.val a b p q t % 2 = 0 →
    let v := mask m.val a b p q t
    let z := cost a b p q t (bit v) (bit (v/2)) (bits m.val (v/4))
    z ≤ 14 ∨ z = 16 ∨ z = 32 ∨ z = 64 ∨ z = 128 := by decide +kernel

/-- One concrete choice gives a length at most fourteen or a dyadic length.
No upper bound on the number of tetradecagons is needed. -/
theorem select {m : ℕ} (hm : 1 ≤ m) (a b : Fin 3) (p q t : Bool)
    (he : base m a b p q t % 2 = 0) :
    ∃ (A B : Bool) (xs : List Bool), xs.length = m ∧
      (cost a b p q t A B xs ≤ 14 ∨
        ∃ e : ℕ, 2 ≤ e ∧ cost a b p q t A B xs = 2^e) := by
  by_cases h : 19 ≤ m
  · obtain ⟨xs,hlen,hex⟩ := large h a b p q t he
    exact ⟨false,false,xs,hlen,Or.inr hex⟩
  let v := mask m a b p q t
  refine ⟨bit v,bit (v/2),bits m (v/4),bit_count _ _,?_⟩
  rcases small_table ⟨m,by omega⟩ a b p q t hm he with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨4,by decide,h⟩
  · exact Or.inr ⟨5,by decide,h⟩
  · exact Or.inr ⟨6,by decide,h⟩
  · exact Or.inr ⟨7,by decide,h⟩

end Q14Dyadic
end

section
/-
# An induced ring of tetradecagon supports

Assume every nonmatching edge lies on exactly one tetradecagon. Start with
a matching edge, follow a single nonmatching edge to the next matching
edge. Switch to the other tetradecagon at the same endpoint and repeat
without crossing that matching edge.
The earliest intersection, minimized over starting times, closes a ring
in which non-neighboring supports are disjoint.
-/

open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Fourteen.Missing.Two
variable {V : Type} {G : SimpleGraph V} [Fintype V]

def Single (G : SimpleGraph V) : Prop :=
  ∀ x y, G.Adj x y → ¬ Forced G x y → (side G x y).card = 1

lemma Single.equal (Q : Single G) {a b : Ring V} (ha : Good G a) (hb : Good G b)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (hm : ¬ Forced G (a 0) (a 1)) : a = b := by
  have ha' : a ∈ side G (a 0) (a 1) := ms.mpr ⟨ha,rfl,rfl⟩
  have hb' : b ∈ side G (a 0) (a 1) := ms.mpr ⟨hb,h0.symm,h1.symm⟩
  exact Finset.card_le_one_iff.mp (Q _ _ (ha.step 0) hm).le ha' hb'

/-- Oriented tetradecagon whose first edge is in the perfect matching. -/
structure Face (G : SimpleGraph V) [Fintype V] where
  c : Ring V
  ok : Good G c
  first : Forced G (c 0) (c 1)

def Face.car (A : Face G) := Set.range A.c

lemma Face.mem (A : Face G) (i : Fin 14) : A.c i ∈ A.car := ⟨i,rfl⟩

omit [Fintype V] in
lemma rot_range (a : Ring V) (i : Fin 14) : Set.range (atIndex a i) = Set.range a := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j+i,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j-i,by simp [atIndex]⟩

omit [Fintype V] in
lemma flip_range (a : Ring V) : Set.range (flip a) = Set.range a := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨-j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨-j,by simp [flip]⟩

variable [DecidableRel G.Adj]

lemma orient (S : Setup G) (A : Face G) {x y : V} (hx : x ∈ A.car)
    (hf : Forced G x y) :
    ∃ B : Face G, B.car = A.car ∧ B.c 0 = x ∧ B.c 1 = y := by
  obtain ⟨i,rfl⟩ := hx
  have h0 : atIndex A.c i 0 = A.c i := by simp [atIndex]
  have h := A.ok.atIndex i
  rcases hf.contains S h h0 with h1|h9
  · exact ⟨⟨_,h,by rw [h0,h1]; exact hf⟩,rot_range A.c i,h0,h1⟩
  · have h1 : flip (atIndex A.c i) 1 = y := h9
    have hf' : Forced G (flip (atIndex A.c i) 0) (flip (atIndex A.c i) 1) := by
      change Forced G (atIndex A.c i 0) _
      rw [h0,h1]; exact hf
    exact ⟨⟨_,h.flip,hf'⟩,(flip_range _).trans (rot_range A.c i),h0,h1⟩

lemma paired (S : Setup G) (A : Face G) {x y : V} (hx : x ∈ A.car)
    (hf : Forced G x y) : y ∈ A.car := by
  obtain ⟨B,hB,_,h1⟩ := orient S A hx hf
  rw [← hB,← h1]
  exact B.mem 1

lemma separate (S : Setup G) (Q : Single G) (A B : Face G)
    (h0 : A.c 0 = B.c 0) (h1 : A.c 1 = B.c 1) (hd : A.c 2 ≠ B.c 2)
    {x : V} (ha : x ∈ A.car) (hb : x ∈ B.car) : x = A.c 0 ∨ x = A.c 1 := by
  have h9 : A.c 13 ≠ B.c 13 := by
    intro he
    have hm : ¬ Forced G (A.c 0) (A.c 13) :=
      fun hh => A.ok.inj.ne (by decide : (1 : Fin 14) ≠ 13) (A.first.unique S hh)
    have hf := Q.equal A.ok.flip B.ok.flip h0 he hm
    exact hd (congrFun hf 12)
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,hj⟩ := hb
  rcases A.ok.separate B.ok S.girth h0 h1 hd h9 i j hj.symm with h|h
  · exact Or.inl (congrArg A.c h)
  · exact Or.inr (congrArg A.c h)

lemma intersection (S : Setup G) (Q : Single G) (A B : Face G) (hd : A.car ≠ B.car)
    {x y : V} (hx : x ∈ A.car) (hx' : x ∈ B.car) (hf : Forced G x y)
    {z : V} (ha : z ∈ A.car) (hb : z ∈ B.car) : z = x ∨ z = y := by
  obtain ⟨C,hc,hc0,hc1⟩ := orient S A hx hf
  obtain ⟨D,hd',hd0,hd1⟩ := orient S B hx' hf
  have h0 := hc0.trans hd0.symm
  have h1 := hc1.trans hd1.symm
  have h2 : C.c 2 ≠ D.c 2 := by
    intro he
    have eq := Q.equal C.ok.shift D.ok.shift h1 he (S.not_next C.ok C.first)
    have ec : C.c = D.c := by
      funext i
      simpa [shift] using congrFun eq (i-1)
    apply hd
    rw [← hc,← hd']
    exact congrArg Set.range ec
  rw [← hc] at ha
  rw [← hd'] at hb
  rw [← hc0,← hc1]
  exact separate S Q C D h0 h1 h2 ha hb

/-- The c2–c3 port becomes the next c1–c0 port, with a new exit at c2. -/
structure Next (A B : Face G) : Prop where
  h0 : A.c 2 = B.c 1
  h1 : A.c 3 = B.c 0
  h2 : A.c 4 ≠ B.c 13

lemma next_exists (S : Setup G) (A : Face G) : ∃ B, Next A B := by
  have hf := S.two A.ok A.first
  obtain ⟨w,hw,h2w,h4w⟩ := fourth S.cubic hf.1.symm (A.ok.step 3) (A.ok.inj.ne (by decide))
  obtain ⟨d,hd⟩ := S.used _ _ hw
  obtain ⟨hd,h0,h1⟩ := ms.mp hd
  have h9 := ((hf.symm S).contains S hd h0).resolve_left (by rw [h1]; exact h2w.symm)
  have hf' : Forced G (atIndex d 13 0) (atIndex d 13 1) := by
    change Forced G (d 13) (d 0)
    rw [h9,h0]; exact hf
  exact ⟨⟨_,(hd.atIndex 13).rev,hf'.symm S⟩,h9.symm,h0.symm,fun he => h4w (he.trans h1)⟩

lemma Next.only {A B : Face G} (h : Next A B) (S : Setup G) (Q : Single G)
    {x : V} (ha : x ∈ A.car) (hb : x ∈ B.car) : x = A.c 2 ∨ x = A.c 3 := by
  let A' : Face G := ⟨_,A.ok.atIndex 2,S.two A.ok A.first⟩
  have hh : A'.car = A.car := rot_range _ _
  rw [← hh] at ha
  let B' : Face G := ⟨_,B.ok.rev,B.first.symm S⟩
  have hb' : x ∈ B'.car := by
    obtain ⟨i,rfl⟩ := hb
    exact ⟨1-i,show B.c (1-(1-i)) = B.c i by simp⟩
  exact separate S Q A' B' h.h0 h.h1 h.h2 ha hb'

lemma Next.only' {A B : Face G} (h : Next A B) (S : Setup G) (Q : Single G)
    {x : V} (ha : x ∈ A.car) (hb : x ∈ B.car) : x = B.c 0 ∨ x = B.c 1 := by
  rw [← h.h1,← h.h0]
  exact (h.only S Q ha hb).symm

lemma stream_exists (S : Setup G) : ∃ f : ℕ → Face G, ∀ i, Next (f i) (f (i+1)) := by
  obtain ⟨x,_,_,_,_,_⟩ := S.missing
  obtain ⟨y,hf⟩ := S.exists_forced x
  obtain ⟨a,ha⟩ := S.used x y hf.1
  obtain ⟨ha,h0,h1⟩ := ms.mp ha
  let A : Face G := ⟨a,ha,by rw [h0,h1]; exact hf⟩
  choose next hn using next_exists S
  exact ⟨fun i => Nat.rec A (fun _ B => next B) i,fun _ => hn _⟩

/-- The final index is m+1. Its support meets the first one, and all
strictly shorter non-neighbor pairs are disjoint. -/
structure Chord (f : ℕ → Face G) (m : ℕ) : Prop where
  pos : 1 ≤ m
  follows : ∀ i, Next (f i) (f (i+1))
  meet : ∃ x, x ∈ (f 0).car ∧ x ∈ (f (m+1)).car
  disjoint : ∀ i j, i+2 ≤ j → j ≤ i+m → ∀ x, x ∈ (f i).car → x ∉ (f j).car

lemma chord_exists (S : Setup G) : ∃ (f : ℕ → Face G) (m : ℕ), Chord f m := by
  obtain ⟨F,hF⟩ := stream_exists S
  let P (n : ℕ) := 2 ≤ n ∧ ∃ i x, x ∈ (F i).car ∧ x ∈ (F (i+n)).car
  have hp : ∃ n, P n := by
    have ne := not_injective_infinite_finite (fun i : ℕ => (F (2*i)).c 0)
    unfold Injective at ne
    push Not at ne
    obtain ⟨i,j,he,hij⟩ := ne
    have aux : ∀ s t : ℕ, s < t → (F (2*s)).c 0 = (F (2*t)).c 0 → ∃ n, P n := by
      intro s t h e
      refine ⟨2*t-2*s,by omega,2*s,_,(F _).mem 0,?_⟩
      rw [show 2*s + (2*t-2*s) = 2*t by omega,e]
      exact (F _).mem 0
    rcases hij.lt_or_gt with h|h
    · exact aux i j h he
    · exact aux j i h he.symm
  obtain ⟨h2,i,x,hx,hx'⟩ := Nat.find_spec hp
  refine ⟨fun j => F (i+j), Nat.find hp-1,by omega,fun j => hF (i+j),?_ ,?_⟩
  · refine ⟨x,hx,?_⟩
    rwa [show Nat.find hp - 1 + 1 = Nat.find hp by omega]
  · intro j k hj hk y hy hy'
    apply Nat.find_min hp (m := k-j) (by omega)
    refine ⟨by omega,i+j,y,hy,?_⟩
    rw [show i+j+(k-j) = i+k by omega]
    exact hy'

end Fourteen.Missing.Two
end

section
/-
# Orienting both exceptional tetradecagons

A tile is entered on c0–c1 and left on c2–c3, c4–c5 or c6–c7. Orientations of
successive shared edges specify exactly which joins need a crossing.
-/
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace Fourteen.Missing.Two
variable {V : Type} {G : SimpleGraph V} [Fintype V]

structure Tile (G : SimpleGraph V) [Fintype V] where
  face : Face G
  gap : Fin 3

def Tile.entry (A : Tile G) (x : Bool) := A.face.c (if x then 0 else 1)
def Tile.exit (A : Tile G) (x : Bool) :=
  A.face.c (if A.gap = 2 then (if x then 7 else 6) else if A.gap = 1 then (if x then 5 else 4) else (if x then 3 else 2))

def turnBit (p x : Bool) := if p then !x else x

structure Join (A B : Tile G) (p : Bool) : Prop where
  align : ∀ x, A.exit x = B.entry (turnBit p x)
  only : ∀ z, z ∈ A.face.car → z ∈ B.face.car → z = A.exit false ∨ z = A.exit true

structure Circuit (G : SimpleGraph V) [Fintype V] (m : ℕ) where
  F : ℕ → Tile G
  p : Bool
  q : Bool
  t : Bool
  pos : 1 ≤ m
  left : Join (F 0) (F 1) p
  right : Join (F m) (F (m+1)) q
  close : Join (F (m+1)) (F 0) t
  inner : ∀ i, 1 ≤ i → i < m → Join (F i) (F (i+1)) false
  gap : ∀ i, 1 ≤ i → i ≤ m → (F i).gap = 0
  far : ∀ i j, i+2 ≤ j → j ≤ i+m → j ≤ m+1 →
    ∀ x, x ∈ (F i).face.car → x ∉ (F j).face.car

variable [DecidableRel G.Adj]

lemma Tile.entry_pair (A : Tile G) (S : Setup G) : Forced G (A.entry false) (A.entry true) :=
  A.face.first.symm S

lemma Tile.exit_pair (A : Tile G) (S : Setup G) : Forced G (A.exit false) (A.exit true) := by
  cases A with
  | mk B d =>
    fin_cases d
    · exact S.two B.ok B.first
    · exact (S.alternating B.ok B.first 4).mpr (by decide)
    · exact (S.alternating B.ok B.first 6).mpr (by decide)

def Face.back (A : Face G) (S : Setup G) : Face G := ⟨_,A.ok.rev,A.first.symm S⟩

lemma Face.back_car (A : Face G) (S : Setup G) : (A.back S).car = A.car := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨1-i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨1-i,show A.c (1-(1-i)) = A.c i by simp⟩

lemma frame (S : Setup G) (A : Face G) (x u : V)
    (hx : x ∈ A.car) (hu : u ∈ A.car) (hne : x ≠ u) (hn : ¬ Forced G x u) :
    ∃ B : Tile G, B.face.car = A.car ∧
      (B.entry false = x ∨ B.entry true = x) ∧ (B.exit false = u ∨ B.exit true = u) := by
  obtain ⟨y,hf⟩ := S.exists_forced x
  obtain ⟨C,hc,h0,h1⟩ := orient S A hx hf
  rw [← hc] at hu
  obtain ⟨i,rfl⟩ := hu
  have hb := (C.back_car S).trans hc
  fin_cases i
  · exact (hne h0.symm).elim
  · exact (hn (show Forced G x (C.c 1) by rw [h1]; exact hf)).elim
  · exact ⟨⟨C,0⟩,hc,Or.inr h0,Or.inl rfl⟩
  · exact ⟨⟨C,0⟩,hc,Or.inr h0,Or.inr rfl⟩
  · exact ⟨⟨C,1⟩,hc,Or.inr h0,Or.inl rfl⟩
  · exact ⟨⟨C,1⟩,hc,Or.inr h0,Or.inr rfl⟩
  · exact ⟨⟨C,2⟩,hc,Or.inr h0,Or.inl rfl⟩
  · exact ⟨⟨C,2⟩,hc,Or.inr h0,Or.inr rfl⟩
  · exact ⟨⟨C.back S,2⟩,hb,Or.inl h0,Or.inr rfl⟩
  · exact ⟨⟨C.back S,2⟩,hb,Or.inl h0,Or.inl rfl⟩
  · exact ⟨⟨C.back S,1⟩,hb,Or.inl h0,Or.inr rfl⟩
  · exact ⟨⟨C.back S,1⟩,hb,Or.inl h0,Or.inl rfl⟩
  · exact ⟨⟨C.back S,0⟩,hb,Or.inl h0,Or.inr rfl⟩
  · exact ⟨⟨C.back S,0⟩,hb,Or.inl h0,Or.inl rfl⟩

lemma same_pair (S : Setup G) {a b c d x : V} (h : Forced G a b) (h' : Forced G c d)
    (ha : a=x ∨ b=x) (hb : c=x ∨ d=x) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact Or.inl ⟨rfl,h.unique S h'⟩
  · exact Or.inr ⟨rfl,h.unique S (h'.symm S)⟩
  · exact Or.inr ⟨(h.symm S).unique S h',rfl⟩
  · exact Or.inl ⟨(h.symm S).unique S (h'.symm S),rfl⟩

lemma join_of_point (S : Setup G) (Q : Single G) (A B : Tile G) (h : A.face.car ≠ B.face.car)
    (x : V) (ha : A.exit false = x ∨ A.exit true = x)
    (hb : B.entry false = x ∨ B.entry true = x) : ∃ p, Join A B p := by
  have he : ∃ p, ∀ y, A.exit y = B.entry (turnBit p y) := by
    rcases same_pair S (A.exit_pair S) (B.entry_pair S) ha hb with ⟨h0,h1⟩|⟨h0,h1⟩
    · refine ⟨false,?_⟩
      rintro (_|_) <;> assumption
    · refine ⟨true,?_⟩
      rintro (_|_) <;> assumption
  obtain ⟨p,hp⟩ := he
  refine ⟨p,hp,?_⟩
  have hh : A.exit false ∈ B.face.car := by
    rw [hp]
    exact B.face.mem _
  intro z hz hz'
  exact intersection S Q A.face B.face h (A.face.mem _) hh (A.exit_pair S) hz hz'

lemma Next.neq {A B : Face G} (h : Next A B) (S : Setup G) (Q : Single G) : A.car ≠ B.car := by
  intro he
  rcases h.only S Q (A.mem 0) (he ▸ A.mem 0) with he0|he0 <;>
    exact A.ok.inj.ne (by decide) he0

lemma Next.as_join {A B : Face G} (h : Next A B) (S : Setup G) (Q : Single G) :
    Join ⟨A,0⟩ ⟨B,0⟩ false := by
  constructor
  · rintro (_|_)
    · exact h.h0
    · exact h.h1
  · exact fun _ => h.only S Q

variable {f : ℕ → Face G} {m : ℕ}

lemma Chord.no_triple (h : Chord f m) (S : Setup G) (Q : Single G)
    {x : V} (hx : x ∈ (f 0).car) (hx' : x ∈ (f (m+1)).car) :
    x ∉ (f 1).car ∧ x ∉ (f m).car := by
  have hm := h.pos
  by_cases he : m = 1
  · subst m
    have hh : x ∉ (f 1).car := by
      intro h1
      rcases (h.follows 0).only' S Q hx h1 with h0|h0 <;>
        rcases (h.follows 1).only S Q h1 hx' with h2|h2 <;>
          exact (f 1).ok.inj.ne (by decide) (h0.symm.trans h2)
    exact ⟨hh,hh⟩
  exact ⟨fun h1 => h.disjoint 1 (m+1) (by omega) (by omega) x h1 hx',
    h.disjoint 0 m (by omega) (by omega) x hx⟩

lemma circuit_exists (S : Setup G) (Q : Single G) : ∃ m, Nonempty (Circuit G m) := by
  obtain ⟨f,m,h⟩ := chord_exists S
  obtain ⟨x,hx,hx'⟩ := h.meet
  have hm := h.pos
  obtain ⟨hl,hr⟩ := h.no_triple S Q hx hx'
  have hu : (f 1).c 0 ∈ (f 0).car := by
    rw [← (h.follows 0).h1]
    exact (f 0).mem 3
  have hv : (f m).c 2 ∈ (f (m+1)).car := by
    rw [(h.follows m).h0]
    exact (f _).mem _
  have hne : (f (m+1)).car ≠ (f 0).car := by
    intro he
    exact (h.no_triple S Q hu (he.symm ▸ hu)).1 ((f 1).mem 0)
  obtain ⟨L,hL,hL0,hL1⟩ := frame S (f 0) x ((f 1).c 0) hx hu
    (fun e => hl (e.symm ▸ (f 1).mem 0))
    (fun H => hl (paired S (f 1) ((f 1).mem 0) (H.symm S)))
  obtain ⟨R,hR,hR0,hR1⟩ := frame S (f (m+1)) ((f m).c 2) x hv hx'
    (fun e => hr (e ▸ (f m).mem 2))
    (fun H => hr (paired S (f m) ((f m).mem 2) H))
  obtain ⟨p,hp⟩ := join_of_point S Q L ⟨f 1,0⟩
    (by rw [hL];exact (h.follows 0).neq S Q) _ hL1 (Or.inr rfl)
  obtain ⟨q,hq⟩ := join_of_point S Q ⟨f m,0⟩ R
    (by rw [hR];exact (h.follows m).neq S Q) _ (Or.inl rfl) hR0
  obtain ⟨t,ht⟩ := join_of_point S Q R L (by rw [hR,hL];exact hne) x hR1 hL0
  let F := fun i => if i = 0 then L else if i = m+1 then R else (⟨f i,0⟩ : Tile G)
  have f0 : F 0 = L := by simp [F]
  have fm : F (m+1) = R := by simp [F]
  have fi (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ m) : F i = ⟨f i,0⟩ := by
    simp [F,show i ≠ 0 by omega,show i ≠ m+1 by omega]
  have fc (i : ℕ) (hi : i ≤ m+1) : (F i).face.car = (f i).car := by
    by_cases h0 : i = 0
    · rw [h0,f0,hL]
    by_cases he : i = m+1
    · rw [he,fm,hR]
    rw [fi i (by omega) (by omega)]
  refine ⟨m,⟨F,p,q,t,hm,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [f0,fi 1 le_rfl hm]
    exact hp
  · rw [fm,fi m hm le_rfl]
    exact hq
  · rw [f0,fm]
    exact ht
  · intro i hi hi'
    rw [fi i hi hi'.le,fi (i+1) (by omega) hi']
    exact (h.follows i).as_join S Q
  · intro i hi hi'
    rw [fi i hi hi']
  · intro i j hij hij' hj
    rw [fc i (by omega),fc j hj]
    exact h.disjoint i j hij hij'

end Fourteen.Missing.Two
end

section
/-
# Gluing half-open simple paths

Every route owns its initial vertex and omits its terminal vertex from its
support. A circular list of routes with disjoint supports therefore yields
a simple cycle, whether or not a junction traverses a matching edge.
-/
open SimpleGraph Function Finset
open scoped Classical
namespace Fourteen.Missing.Two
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

lemma Route.not_fourteen [Fintype V] (P : Route G) (h : P.last = P.v 0)
    (Q : Single G) {a : Ring V} (ha : Good G a)
    (h0 : a 0 = P.v 0) (h1 : a 1 = P.v 1) (hF : ¬ Forced G (a 0) (a 1))
    {x : V} (hx : P.sees x) (hxa : x ∉ Set.range a) : P.n ≠ 14 := by
  intro he
  obtain ⟨c,hi,hs,hc0,hc1,hc⟩ := P.wrap h he (by decide)
  have hgood : Good G c := ⟨hi,hs⟩
  have heq := Q.equal ha hgood (h0.trans hc0.symm) (h1.trans hc1.symm) hF
  apply hxa
  rw [heq]
  exact hc x hx

end Fourteen.Missing.Two
end

section
/-
# Arcs within an alternating tetradecagon

The forward arc begins 1,2 and the backward arc begins 0,13. When the
neighbor's chosen entry differs from the previous exit, simply extend
the same arc by one step across the exit matching edge.
-/
open SimpleGraph Function Q14Dyadic
open Fin.NatCast
open scoped Classical
namespace Fourteen.Missing.Two
variable {V : Type} {G : SimpleGraph V} [Fintype V]

private def idx (x : Bool) (i : ℕ) : Fin 14 :=
  if x then -(i : Fin 14) else (i : Fin 14)+1

private lemma idx_inj (x : Bool) {i j : ℕ} (hi : i < 14) (hj : j < 14)
    (eq : idx x i = idx x j) : i = j := by
  have he : (i : Fin 14) = (j : Fin 14) := by
    cases x <;> simpa [idx] using eq
  have := congrArg Fin.val he
  simpa [Fin.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using this

private lemma idx_bounds : ∀ g : Fin 3, ∀ x y s : Bool, 1 ≤ arc g x + seam s x y ∧
    arc g x + seam s x y < 14 := by decide

private lemma idx_last : ∀ g : Fin 3, ∀ x y s : Bool,
    idx x (arc g x + seam s x y) =
      (if g = 2 then (if turnBit s y then 7 else 6) else if g = 1 then (if turnBit s y then 5 else 4) else (if turnBit s y then 3 else 2)) := by
  decide

private lemma idx_avoid : ∀ g : Fin 3, ∀ x y s : Bool, ∀ i : Fin 14, i.val < arc g x + seam s x y →
    idx x i.val ≠ (if !x then 0 else 1) := by decide

def Tile.trace (A : Tile G) (x y s : Bool) : Route G where
  n := arc A.gap x + seam s x y
  v i := A.face.c (idx x i)
  pos := (idx_bounds _ _ _ _).1
  step i _ := by
    cases x
    · simpa [idx,shift] using A.face.ok.shift.step (i : Fin 14)
    · simpa [idx,flip] using A.face.ok.flip.step (i : Fin 14)
  inj i j hi hj he := idx_inj x (hi.trans (idx_bounds _ _ _ _).2)
    (hj.trans (idx_bounds _ _ _ _).2) (A.face.ok.inj he)

lemma Tile.trace_mem (A : Tile G) {x y s : Bool} {v : V} (h : (A.trace x y s).sees v) :
    v ∈ A.face.car := by
  obtain ⟨i,_,rfl⟩ := h
  exact A.face.mem _

lemma Tile.trace_zero (A : Tile G) (x y s : Bool) : (A.trace x y s).v 0 = A.entry x := by
  cases x <;> rfl

lemma Tile.trace_avoid (A : Tile G) (x y s : Bool) :
    ¬ (A.trace x y s).sees (A.entry (!x)) := by
  rintro ⟨i,hi,he⟩
  exact idx_avoid A.gap x y s ⟨i,hi.trans (idx_bounds _ _ _ _).2⟩ hi (A.face.ok.inj he)

lemma Tile.trace_end (A : Tile G) (x y s : Bool) : ¬ (A.trace x y s).sees (A.trace x y s).last := by
  rintro ⟨i,hi,he⟩
  have hb := (idx_bounds A.gap x y s).2
  exact hi.ne (idx_inj x (hi.trans hb) hb (A.face.ok.inj he))

lemma Tile.starts_private [DecidableRel G.Adj] (A : Tile G) (S : Setup G) (x y s : Bool) :
    ∃ a : Ring V, Good G a ∧ a 0 = (A.trace x y s).v 0 ∧ a 1 = (A.trace x y s).v 1 ∧
      ¬ Forced G (a 0) (a 1) ∧ Set.range a = A.face.car := by
  cases x
  · exact ⟨shift A.face.c,A.face.ok.shift,rfl,rfl,S.not_next A.face.ok A.face.first,
      rot_range A.face.c 1⟩
  · exact ⟨flip A.face.c,A.face.ok.flip,rfl,rfl,
      fun h => A.face.ok.inj.ne (by decide : (1 : Fin 14) ≠ 13) (A.face.first.unique S h),
      flip_range A.face.c⟩

variable {A B : Tile G} {s : Bool}

lemma Join.endpoint (h : Join A B s) (x y : Bool) :
    (A.trace x y s).last = B.entry y := by
  change A.face.c (idx x (arc A.gap x + seam s x y)) = _
  rw [idx_last]
  change A.exit (turnBit s y) = _
  rw [h.align, (by decide : ∀ p i, turnBit p (turnBit p i) = i) s y]

lemma Join.apart (h : Join A B s) (x y z t : Bool) {v : V}
    (ha : (A.trace x y s).sees v) (hb : (B.trace y z t).sees v) : False := by
  have ne : v ≠ B.entry y := by
    intro he
    rw [← h.endpoint x y] at he
    exact A.trace_end x y s (he ▸ ha)
  have ne' : v ≠ B.entry (!y) := fun he => B.trace_avoid y z t (he ▸ hb)
  have aux (w : Bool) : v ≠ A.exit w := by
    rw [h.align]
    rcases (by decide : ∀ i j : Bool, i = j ∨ i = !j) (turnBit s w) y with hw|hw
    · rwa [hw]
    · rwa [hw]
  exact (h.only v (A.trace_mem ha) (B.trace_mem hb)).elim (aux false) (aux true)

end Fourteen.Missing.Two
end

section
/-
# From an induced ring to a mixed simple cycle

Every list of independent arc choices is realized. The intervening
matching-edge crossings are determined by the signs of the joins.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Fourteen.Missing.Two
open Q14Dyadic

private def readBit (xs : List Bool) (i : ℕ) (b : Bool) : Bool := (xs[i]?).getD b

private def innerTerm (xs : List Bool) (B q : Bool) (i : ℕ) : ℕ :=
  arc 0 (readBit xs i B) +
    seam (if i+1 = xs.length then q else false) (readBit xs i B) (readBit xs (i+1) B)

private lemma sum_spine (B q x : Bool) (xs : List Bool) :
    (∑ i ∈ range (x::xs).length, innerTerm (x::xs) B q i) =
      arc 0 x + spine B q x xs := by
  induction xs generalizing x with
  | nil =>
    rw [List.length_cons,List.length_nil,sum_range_one]
    rfl
  | cons y ys ih =>
    rw [List.length_cons, sum_range_succ']
    have hh (i : ℕ) : innerTerm (x::y::ys) B q (i+1) = innerTerm (y::ys) B q i := by
      simp only [innerTerm,readBit,List.length_cons,List.getElem?_cons_succ,Nat.succ.injEq]
    simp_rw [hh]
    rw [ih y,spine]
    have h0 : innerTerm (x::y::ys) B q 0 = arc 0 x + seam false x y := by
      unfold innerTerm
      rw [if_neg (show 0+1 ≠ (x::y::ys).length by simp)]
      rfl
    rw [h0]
    omega

variable {V : Type} {G : SimpleGraph V} [Fintype V] {m : ℕ}

namespace Circuit
def next (m i : ℕ) := if i = m+1 then 0 else i+1

def sign (R : Circuit G m) (i : ℕ) :=
  if i = 0 then R.p else if i = m+1 then R.t else if i = m then R.q else false

lemma along (R : Circuit G m) (i : ℕ) (hi : i ≤ m+1) :
    Join (R.F i) (R.F (next m i)) (R.sign i) := by
  have hm := R.pos
  by_cases h : i = 0
  · subst i
    simpa [next,sign] using R.left
  by_cases he : i = m+1
  · subst i
    simpa [next,sign] using R.close
  by_cases he' : i = m
  · subst i
    simpa [next,sign,h] using R.right
  simpa [next,sign,h,he,he'] using R.inner i (by omega) (by omega)

def choice (A B : Bool) (xs : List Bool) : ℕ → Bool
  | 0 => A
  | i+1 => readBit xs i B

def piece (R : Circuit G m) (f : ℕ → Bool) (i : ℕ) :=
  (R.F i).trace (f i) (f (next m i)) (R.sign i)

lemma total (R : Circuit G m) (A B : Bool) {xs : List Bool} (hl : xs.length=m) :
    (∑ i ∈ range (m+2), (R.piece (choice A B xs) i).n) =
      Q14Dyadic.cost (R.F 0).gap (R.F (m+1)).gap R.p R.q R.t A B xs := by
  have hm := R.pos
  have hB : choice A B xs (m+1) = B := by
    rw [choice,readBit,List.getElem?_eq_none (by omega)]
    rfl
  have hR : (R.piece (choice A B xs) (m+1)).n =
      arc (R.F (m+1)).gap B + seam R.t B A := by
    simp [piece,Tile.trace,hB,next,sign,show choice A B xs 0 = A from rfl]
  have hmid (i : ℕ) (hi : i ∈ range m) :
      (R.piece (choice A B xs) (i+1)).n = innerTerm xs B R.q i := by
    rw [mem_range] at hi
    change arc (R.F (i+1)).gap _ + seam (R.sign (i+1)) _ _ = _
    rw [R.gap _ (by omega) hi]
    simp only [innerTerm,hl,sign,next,show i+1 ≠ m+1 by omega,Nat.succ_ne_zero,if_false,choice]
  rw [sum_range_succ,sum_range_succ',hR,sum_congr rfl hmid]
  cases xs with
  | nil => simp at hl; omega
  | cons x ys =>
    have hs := sum_spine B R.q x ys
    rw [hl] at hs
    rw [hs,Q14Dyadic.cost]
    have hL : (R.piece (choice A B (x::ys)) 0).n = arc (R.F 0).gap A + seam R.p A x := by
      simp [piece,Tile.trace,next,sign,choice,readBit]
    rw [hL]
    omega

lemma piece_connect (R : Circuit G m) (f : ℕ → Bool) (i : ℕ) (hi : i ≤ m+1) :
    (R.piece f i).last = (R.piece f (next m i)).v 0 := by
  unfold piece
  rw [Tile.trace_zero]
  exact (R.along i hi).endpoint _ _

lemma piece_apart (R : Circuit G m) (f : ℕ → Bool) (i j : ℕ) (hij : i < j) (hj : j ≤ m+1)
    (x : V) (hx : (R.piece f i).sees x) (hx' : (R.piece f j).sees x) : False := by
  by_cases he : j = i+1
  · have hh : next m i = j := by simp [next,show i ≠ m+1 by omega,he]
    unfold piece at hx hx'
    rw [← hh] at hx'
    exact (R.along i (by omega)).apart _ _ _ _ hx hx'
  by_cases h : j ≤ i+m
  · exact R.far i j (by omega) h hj x ((R.F i).trace_mem hx) ((R.F j).trace_mem hx')
  have hi : next m j = i := by simp [next,show j = m+1 by omega,show i = 0 by omega]
  unfold piece at hx hx'
  rw [← hi] at hx
  exact (R.along j hj).apart _ _ _ _ hx' hx

lemma route (R : Circuit G m) (f : ℕ → Bool) :
    ∃ P : Route G, P.n = ∑ i ∈ range (m+2), (R.piece f i).n ∧
      3 ≤ P.n ∧ P.v 0 = (R.piece f 0).v 0 ∧ P.v 1 = (R.piece f 0).v 1 ∧
      P.last = P.v 0 ∧ P.sees ((R.piece f 2).v 0) ∧
      (R.piece f 2).v 0 ∉ (R.F 0).face.car := by
  have hm := R.pos
  have hn (i : ℕ) (hi : i < m+1) : (R.piece f i).last = (R.piece f (i+1)).v 0 := by
    simpa [next,hi.ne] using R.piece_connect f i hi.le
  obtain ⟨P,hP,h0,h1,hl,hx⟩ := join_routes (R.piece f) (m+1) hn (R.piece_apart f)
  have low : m+2 ≤ P.n := by
    rw [hP]
    calc
      _ = ∑ _i ∈ range (m+2), (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => (R.piece f i).pos
  have h_end := R.piece_connect f (m+1) le_rfl
  rw [show next m (m+1) = 0 by simp [next]] at h_end
  refine ⟨P,hP,by omega,h0,h1,hl.trans (h_end.trans h0.symm),
    (hx _).mpr ⟨2,by omega,(R.piece f 2).first⟩,?_⟩
  have h2 : (R.piece f 2).v 0 = (R.F 2).entry (f 2) := Tile.trace_zero _ _ _ _
  rw [h2]
  have he := R.along 1 (by omega)
  rw [show next m 1 = 2 by simp only [next,if_neg (show 1 ≠ m+1 by omega)]] at he
  let w := turnBit (R.sign 1) (f 2)
  have hw : (R.F 1).exit w = (R.F 2).entry (f 2) := by
    rw [he.align]
    exact congrArg _ ((by decide : ∀ p i, turnBit p (turnBit p i) = i) _ _)
  rw [← hw]
  intro hbad
  have hh := R.left.only _ hbad ((R.F 1).face.mem _)
  have hdiff (u : Bool) : (R.F 1).exit w ≠ (R.F 1).entry u := by
    apply (R.F 1).face.ok.inj.ne
    exact (by decide : ∀ g : Fin 3, ∀ x y : Bool,
      (if g = 2 then (if x then 7 else 6) else if g = 1 then (if x then 5 else 4) else (if x then 3 else 2) : Fin 14) ≠
        (if y then 0 else 1)) _ _ _
  rw [R.left.align,R.left.align] at hh
  exact hh.elim (hdiff _) (hdiff _)

end Circuit
end Fourteen.Missing.Two
end

section
/-
# The single-multiplicity case of a missing tetradecagon turn

A finite cubic vertex-transitive graph of girth at least fourteen with no odd
cycles, a tetradecagon on every edge and a missing turn contains a dyadic
cycle if each nonmatching edge lies on a unique tetradecagon.
-/
open SimpleGraph
open scoped Classical
namespace Fourteen.Missing.Two
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- Every independent choice gives a genuine cycle. It leaves the first
tetradecagon despite traversing its initial nonmatching edge, so by uniqueness
and girth its length is greater than fourteen. -/
theorem Circuit.realize {m : ℕ} (R : Circuit G m) (S : Setup G) (Q : Single G)
    (A B : Bool) {xs : List Bool} (hl : xs.length = m) :
    let n := Q14Dyadic.cost (R.F 0).gap (R.F (m+1)).gap R.p R.q R.t A B xs
    14 < n ∧ cycleGraph n ⊑ G := by
  let f := Circuit.choice A B xs
  obtain ⟨P,hP,h3,h0,h1,he,hx,hout⟩ := R.route f
  obtain ⟨a,ha,ha0,ha1,hf,hr⟩ :=
    (R.F 0).starts_private S (f 0) (f (Circuit.next m 0)) (R.sign 0)
  rw [← hr] at hout
  have hn := P.not_fourteen he Q ha (ha0.trans h0.symm) (ha1.trans h1.symm) hf hx hout
  have hc := P.cycle he h3
  have ht : 14 < P.n := by
    by_contra! h
    exact S.girth P.n h3 (by omega) hc
  have hcost := hP.trans (R.total A B hl)
  dsimp only
  rw [← hcost]
  exact ⟨ht,hc⟩

/-- The first intersection in the induced ring suffices, of whatever size. -/
theorem dyadic (S : Setup G) (Q : Single G)
    (odd : ∀ k : ℕ, 1 ≤ k → ¬cycleGraph (2*k+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨m,⟨R⟩⟩ := circuit_exists S Q
  let n := Q14Dyadic.base m (R.F 0).gap (R.F (m+1)).gap R.p R.q R.t
  have he : n % 2 = 0 := by
    have h : 14 < n ∧ cycleGraph n ⊑ G :=
      R.realize S Q false false (List.length_replicate (a := false) (n := m))
    by_contra hn
    have hh := h.1
    exact odd (n/2) (by omega) ((show n = 2*(n/2)+1 by omega) ▸ h.2)
  obtain ⟨A,B,xs,hlen,h⟩ :=
    Q14Dyadic.select R.pos (R.F 0).gap (R.F (m+1)).gap R.p R.q R.t he
  obtain ⟨hl,hc⟩ := R.realize S Q A B hlen
  rcases h with hshort|⟨k,hk,hpow⟩
  · exact (hl.not_ge hshort).elim
  · exact ⟨k,hk,hpow ▸ hc⟩

end Fourteen.Missing.Two
end

section
open SimpleGraph Finset
namespace Fourteen
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- One missing two-edge path forces a dyadic cycle if every edge
lies on at least one tetradecagon. -/
theorem missing_turn_dyadic (hd : ∀ x, G.degree x = 3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x = y) (hg : Girth G)
    (odd : ∀ k : ℕ, 1 ≤ k → ¬cycleGraph (2*k+1) ⊑ G)
    (hu : ∀ x y, G.Adj x y → (side G x y).Nonempty)
    (hm : ¬ ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  push Not at hm
  obtain ⟨x,u,v,hx,hy,hne,h⟩ := hm
  obtain ⟨y,hz,hu',hv'⟩ := fourth hd hx hy hne
  have S : Missing.Setup G := ⟨hd,ht,hg,hu,x,y,u,v,⟨hz,hx,hy,hu'.symm,hv'.symm,hne⟩,
    card_eq_zero.mpr h⟩
  by_cases q : Missing.Single G
  · exact Missing.Two.dyadic S q odd
  · exact ⟨5,by decide,S.repeated q⟩

end Fourteen
end

section
/-
# A local obstruction at a single vertex

Choose one face for each turn at a cubic vertex. Each pair shares an
initial path in one of the three directions. If the lengths of these
paths sum to five, their exterior arcs combine into a cycle of length 32.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen.Junction
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {p q r : ℕ}

structure Spoke (a b : Ring V) (p : ℕ) : Prop where
  len : 1 ≤ p ∧ p ≤ 3
  common : ∀ i : Fin 14, i.val ≤ p → a i=b i
  diverge : a (p+1 : ℕ) ≠ b (p+1 : ℕ)
  outset : a 13 ≠ b 13

def outside (a : Ring V) (p : ℕ) : Set V := {x | ∃ i : Fin 14, p < i.val ∧ a i = x}

lemma Spoke.exclusive (h : Spoke a b p) (ha : Good G a) (hb : Good G b) (hg : Girth G) :
    Disjoint (outside a p) (Set.range b) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,hi,rfl⟩ ⟨j,e⟩
  have hj : p < j.val := by
    by_contra! hh
    have he := ha.inj ((h.common _ hh).trans e)
    omega
  have hl := h.len
  by_cases hs : i.val+j.val < 14+2*p
  · let t : Fin 14 := ⟨p,by omega⟩
    have aux (k : Fin 14) (hk : p < k.val) : (k-t).val = k.val-p := by
      exact (by decide : ∀ t k : Fin 14, t.val < k.val → (k-t).val=k.val-t.val) t k hk
    have h0 : rot a t 0 = rot b t 0 := by simpa [rot] using h.common t le_rfl
    have h1 : rot a t 1 ≠ rot b t 1 := by
      have eq : ((p+1 : ℕ) : Fin 14)=t+1 := by
        rw [Nat.cast_add, Nat.cast_one]
        exact congrArg (·+1) (Fin.ext (Nat.mod_eq_of_lt (show p < 14 by omega)))
      exact (show a (t+1) ≠ b (t+1) from eq ▸ h.diverge)
    have he := (ha.rot t).apart (hb.rot t) hg h0 h1 (i-t) (j-t)
      (by have := aux i hi;omega) (by have := aux j hj;omega)
      (by rw [aux i hi,aux j hj];omega)
    exact he (by simpa [rot] using e.symm)
  · have hv : ∀ k : Fin 14, 0 < k.val → (-k).val = 14-k.val := by decide
    have he := ha.flip.apart hb.flip hg (h.common 0 (by simp)) h.outset (-i) (-j)
      (by simp;omega) (by simp;omega)
      (by rw [hv i (by omega),hv j (by omega)];omega)
    exact he (by simpa [flip] using e.symm)

lemma Spoke.disjoint (h : Spoke a (flip b) p) (ha : Good G a) (hb : Good G b) (hg : Girth G)
    (q : ℕ) : Disjoint (outside a p) (outside b q) := by
  refine Disjoint.mono_right ?_ (h.exclusive ha hb.flip hg)
  rintro _ ⟨i,_,rfl⟩
  exact ⟨-i,by simp [flip]⟩

def perimeterArc (ha : Good G a) (hp : 1 ≤ p ∧ p ≤ 3) (hr : 1 ≤ r ∧ r ≤ 3) :
    Trail G (a p) (a (-(r : Fin 14))) (14-p-r) (outside a p) := by
  have he : rot a p 0=a p := by simp [rot]
  have hf : rot a p (↑(14-p-r))=a (-(r : Fin 14)) := by
    apply congrArg a
    obtain ⟨_,_⟩ := hp
    obtain ⟨_,_⟩ := hr
    interval_cases p <;> interval_cases r <;> decide
  rw [← he,← hf]
  refine (ha.rot p).arc _ (by omega) _ (fun k _ kh => ⟨(p : Fin 14)+k,?_,rfl⟩)
  rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (show p < 14 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

lemma perimeter (hg : Girth G) (ha : Good G a) (hb : Good G b) (hc : Good G c)
    (ab : Spoke a (flip b) p) (bc : Spoke b (flip c) q) (ca : Spoke c (flip a) r)
    (h : p+q+r=5) : cycleGraph 32 ⊑ G := by
  have e : a (-(r : Fin 14)) = c r := (ca.common r (by rw [Fin.val_natCast];exact Nat.mod_le _ _)).symm
  have f : c (-(q : Fin 14)) = b q := (bc.common q (by rw [Fin.val_natCast];exact Nat.mod_le _ _)).symm
  have g : b (-(p : Fin 14)) = a p := (ab.common p (by rw [Fin.val_natCast];exact Nat.mod_le _ _)).symm
  have A := perimeterArc ha ab.len ca.len
  have B := perimeterArc hb bc.len ab.len
  have C := perimeterArc hc ca.len bc.len
  rw [e] at A
  rw [f] at C
  rw [g] at B
  have cyc := ((A.join C (ca.disjoint hc ha hg p).symm).join B
    (Set.disjoint_union_left.mpr ⟨ab.disjoint ha hb hg q,(bc.disjoint hb hc hg r).symm⟩)).copy
      (by omega)
  rwa [show 14-p-r+(14-r-q)+(14-q-p)=32 by omega] at cyc

end Fourteen.Junction
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen.Junction
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}

/-- The five arguments are consecutive vertices of a nonbacktracking walk. -/
def CoversFour (G : SimpleGraph V) :=
  ∀ x y z u v, G.Adj x y → G.Adj y z → G.Adj z u → G.Adj u v →
    x ≠ z → y ≠ u → z ≠ v → ∃ c, Good G c ∧
      c 0=x ∧ c 1=y ∧ c 2=z ∧ c 3=u ∧ c 4=v

lemma three_spoke (_ga : Good G a) (_gb : Good G b) (h0 : a 0=b 0) (h1 : a 1=b 1)
    (h2 : a 2=b 2) (h3 : a 3=b 3) (hne : a 4 ≠ b 4) (hne' : a 13 ≠ b 13) :
    Spoke a b 3 := by
  refine ⟨by decide,?_,hne,hne'⟩
  intro i hi
  fin_cases i <;> try contradiction
  · exact h0
  · exact h1
  · exact h2
  · exact h3

variable [Fintype V] [DecidableRel G.Adj]

lemma fork_three (hd : ∀ x, G.degree x=3) (gc : Good G c) (cov : CoversFour G) :
    ∃ a b, Good G a ∧ Good G b ∧ Spoke a b 3 := by
  obtain ⟨x,hx,h3,h5⟩ := fourth hd (gc.step 3).symm (gc.step 4) (gc.inj.ne (by decide))
  obtain ⟨y,hy,h2,h0⟩ := fourth hd (gc.step 1) (gc.step 0).symm (gc.inj.ne (by decide))
  obtain ⟨a,ga,e1,e2,e3,e4,e5⟩ := cov _ _ _ _ _ (gc.step 1) (gc.step 2) (gc.step 3) hx
    (gc.inj.ne (by decide)) (gc.inj.ne (by decide)) h3
  obtain ⟨b,gb,f0,f1,f2,f3,f4⟩ := cov _ _ _ _ _ hy.symm (gc.step 1) (gc.step 2) (gc.step 3)
    h2.symm (gc.inj.ne (by decide)) (gc.inj.ne (by decide))
  by_cases hn : a 13=c 0
  · by_cases hn' : b 5=c 5
    · exact ⟨a,_,ga,gb.shift,three_spoke ga gb.shift (e1.trans f1.symm)
      (e2.trans f2.symm) (e3.trans f3.symm) (e4.trans f4.symm)
      (fun e => h5 (hn'.symm.trans (e.symm.trans e5))) (fun e => h0 (hn.symm.trans (e.trans f0)))⟩
    · exact ⟨_,_,gb.shift,gc.shift,three_spoke gb.shift gc.shift f1 f2 f3 f4 hn'
        (fun e => h0 (e.symm.trans f0))⟩
  exact ⟨a,_,ga,gc.shift,three_spoke ga gc.shift e1 e2 e3 e4
    (fun e => h5 (e.symm.trans e5)) hn⟩

lemma complete_wedge (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (ga : Good G a) (gb : Good G b) (s : Spoke a b 3) (cov : CoversFour G) :
    cycleGraph 32 ⊑ G := by
  obtain ⟨x,hx,hb0,hb12⟩ := fourth hd (gb.step 13) (gb.step 12).symm (gb.inj.ne (by decide))
  obtain ⟨y,hy,ha0,ha12⟩ := fourth hd (ga.step 13) (ga.step 12).symm (ga.inj.ne (by decide))
  have h0 : a 0=b 0 := s.common 0 (by decide)
  have h1 : a 1=b 1 := s.common 1 (by decide)
  have e : G.Adj (b 13) (a 0) := by rw [h0];exact gb.step 13
  have ne : x ≠ a 0 := by rw [h0];exact hb0.symm
  obtain ⟨d,gd,e0,e1,e2,e3,e4⟩ := cov _ _ _ _ _ hx.symm e (ga.step 13).symm hy
    ne s.outset.symm ha0
  have u : Spoke a (flip (flip b)) 3 := by
    rwa [show flip (flip b)=b by funext i; simp [flip]]
  let c := atIndex d 2
  have v : Spoke (flip b) (flip c) 1 := by
    refine ⟨by decide,?_,fun he => hb12 (he.trans e0),?_⟩
    · intro i hi
      fin_cases i <;> try contradiction
      · exact h0.symm.trans e2.symm
      · exact e1.symm
    · exact fun he => ga.inj.ne (by decide : (1 : Fin 14) ≠ 13) (h1.trans (he.trans e3))
  have w : Spoke c (flip a) 1 := by
    refine ⟨by decide,?_,fun he => ha12 (he.symm.trans e4),?_⟩
    · intro i hi
      fin_cases i <;> try contradiction
      · exact e2
      · exact e3
    · exact fun he => gb.inj.ne (by decide : (13 : Fin 14) ≠ 1) (e1.symm.trans (he.trans h1))
  exact perimeter hg ga gb.flip (gd.atIndex 2) u v w (by decide)

theorem covered_four_cycle32 (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (gc : Good G c) (cov : CoversFour G) : cycleGraph 32 ⊑ G := by
  obtain ⟨_,_,ga,gb,s⟩ := fork_three hd gc cov
  exact complete_wedge hd hg ga gb s cov

end Fourteen.Junction
end
/-
# Independent local actions at the ends of a matching edge

By @janusnode. A nonmatching run is a consecutive group of edges
between two matching edges on a 14-cycle. A run of at least six
would allow changing a cycle while preserving eight edges. Shorter
runs are classified by their cyclic positions. In each case a mixed
14-cycle with two consecutive nonmatching edges gives a junction
with common paths of lengths 1,1,3 or 1,2,2, hence a 32-cycle.
-/

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen.Ports
variable {V : Type} {G : SimpleGraph V} {M : V → V}
structure Action (G : SimpleGraph V) (M : V → V) [Fintype V] [DecidableRel G.Adj] : Prop where
  hd : ∀ x, G.degree x=3
  hg : Girth G
  ma : ∀ x, G.Adj x (M x)
  inv : ∀ x, M (M x) = x
  equiv : ∀ g : G ≃g G, ∀ x, M (g x)=g (M x)
  nt : ∀ x u y v, G.Adj x u → u ≠ M x → G.Adj y v → v ≠ M y →
    ∃ g : G ≃g G, g x = y ∧ g u = v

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

end Fourteen.Ports
end

section
open SimpleGraph Function
open Fin.NatCast

namespace Fourteen.Ports
abbrev Word := Fin 14 → Bool

/-- A matching edge followed by a run of p nonmatching edges. -/
def runAt (w : Word) (p : ℕ) (i : Fin 14) : Bool :=
  w i && w (i+↑(p+1)) &&
    (List.range p).all (fun t => !(w (i+↑(t+1))))

def has (w : Word) (p : ℕ) : Bool :=
  (List.finRange 14).any (runAt w p)

def sparse (w : Word) : Bool :=
  (List.finRange 14).all fun i => !w i || !(w (i+1))

def bounded (w : Word) : Bool :=
  (List.finRange 14).all fun i =>
    !w i || (List.range 6).any fun t => w (i+↑(t+1))

def pair21 (w : Word) : Bool :=
  (List.finRange 14).any fun i => runAt w 2 i && runAt w 1 (i+3)

def patterns (w : Word) : Bool :=
  has w 4 || (has w 3 && (has w 1 || has w 2)) ||
  (has w 5 && (has w 1 || has w 2 || has w 3)) || pair21 w

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma cases14 : ∀ a b c d e f g h i j : Bool,
    let w : Word := ![true,false,false,a,b,c,d,e,f,g,h,i,j,false]
    sparse w → bounded w → patterns w := by decide +kernel

lemma classify (w : Word) (h0 : w 0=true) (h1 : w 1=false) (h2 : w 2=false)
    (h13 : w 13=false) (hs : sparse w) (hb : bounded w) :
    has w 4 ∨ (has w 3 ∧ (has w 1 ∨ has w 2)) ∨
      (has w 5 ∧ (has w 1 ∨ has w 2 ∨ has w 3)) ∨ pair21 w := by
  have he : w = ![true,false,false,w 3,w 4,w 5,w 6,w 7,w 8,w 9,w 10,w 11,w 12,false] := by
    funext k
    fin_cases k <;> first | assumption | rfl
  have hh : patterns w := by
    rw [he] at hs hb ⊢
    exact cases14 _ _ _ _ _ _ _ _ _ _ hs hb
  simpa [patterns, or_assoc] using hh

end Fourteen.Ports
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen.Ports
variable {V : Type} {G : SimpleGraph V} {M : V → V} {a b c : Ring V} {p q : ℕ}

def NonM (M : V → V) (c : Ring V) (i : Fin 14) := c (i+1) ≠ M (c i)

noncomputable def word (M : V → V) (c : Ring V) (i : Fin 14) : Bool := by
  classical
  exact decide (c (i+1) = M (c i))

lemma wt {i : Fin 14} : word M c i = true ↔ c (i+1)=M (c i) := by simp [word]
lemma wf {i : Fin 14} : word M c i = false ↔ NonM M c i := by simp [word,NonM]

structure Prefix (M : V → V) (c : Ring V) (p : ℕ) : Prop where
  len : 1 ≤ p ∧ p ≤ 5
  skip : ∀ i : Fin 14, i.val < p → NonM M c i
  last : c ((p : Fin 14)+1)=M (c p)

def Has (G : SimpleGraph V) (M : V → V) (p : ℕ) :=
  ∃ c, Good G c ∧ c 13=M (c 0) ∧ Prefix M c p

lemma Prefix.head (h : Prefix M a p) : a 1 ≠ M (a 0) :=
  h.skip 0 h.len.1

variable [Fintype V] [DecidableRel G.Adj]
lemma Action.step (S : Action G M) (ga : Good G a) (gb : Good G b)
    (h0 : a 0=b 0) (h1 : a 1=b 1) (nf : b 1 ≠ M (b 0)) (h : a 2=M (a 1) ↔ b 2=M (b 1)) : a 2=b 2 := by
  by_cases he : a 2 = M (a 1)
  · exact he.trans ((congrArg M h1).trans (h.mp he).symm)
  have hn : b 2 ≠ M (b 1) := fun hh => he (h.mpr hh)
  have e : G.Adj (a 1) (b 2) := by rw [h1];exact gb.step 1
  have hq : a 0 ≠ M (a 1) := by rw [h0,h1];exact S.flip_non nf
  exact S.other (ga.step 0).symm hq e (by rwa [zero_add,h1]) (ga.step 1) he
    (by rw [h0];exact gb.inj.ne (by decide)) (ga.inj.ne (by decide))

lemma Action.transport (S : Action G M) (g : G ≃g G) (c : Ring V) (i : Fin 14) :
    g (c (i+1))=M (g (c i)) ↔ c (i+1)=M (c i) := by rw [S.equiv,g.injective.eq_iff]

lemma Action.fixed (S : Action G M) (gc : Good G c) (g : G ≃g G)
    (h0 : g (c 0) = c 0) (h1 : g (c 1) = c 1)
    (n : ℕ) (h : ∀ i : Fin 14, i.val+1<n → NonM M c i) (hn : n ≤ 7) :
    g (c n) = c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hu : n<2
    · interval_cases n
      · exact h0
      · exact h1
    have e₀ := ih (n-2) (by omega) (fun _ hi => h _ (by omega)) (by omega)
    have e₁ := ih (n-1) (by omega) (fun _ hi => h _ (by omega)) (by omega)
    let i : Fin 14 := ↑(n-2 : ℕ)
    have k1 : 1+i=↑(n-1 : ℕ) := by
      unfold i;rw [add_comm,← Nat.cast_succ, show (n-2).succ=n-1 by omega]
    have k2 : 2+i=(n : Fin 14) := by
      unfold i
      rw [add_comm, ← (show ((2 : ℕ) : Fin 14) = 2 by rfl), ← Nat.cast_add,show n-2+2=n by omega]
    have hn' : (atIndex c i) 1 ≠ M (atIndex c i 0) := by
      unfold atIndex
      rw [zero_add,add_comm 1]
      exact h i (by rw [show i.val=n-2 from Nat.mod_eq_of_lt (by omega)];omega)
    have hh := S.step ((gc.atIndex i).map g) (gc.atIndex i)
      (by simpa [atIndex,i]) (by simpa [atIndex,k1]) hn'
      (S.transport g (atIndex c i) 1)
    simpa [atIndex,k2] using hh

lemma Action.bounded (S : Action G M) (I : Independent G M) (gc : Good G c) :
    bounded (word M c) := by
  rw [Ports.bounded,List.all_eq_true]
  intro j _
  by_cases e : word M c j = true
  · simp only [e,Bool.not_true,Bool.false_or,List.any_eq_true,List.mem_range]
    by_contra! hh
    let a := atIndex c (j+1)
    have ga : Good G a := gc.atIndex _
    have hm : a 13=M (a 0) := by
      change c (13+(j+1)) = M (c (0+(j+1)))
      rw [zero_add,(by decide : ∀ j : Fin 14, 13+(j+1)=j) j]
      exact S.flip_match (wt.mp e)
    have hn (i : Fin 14) (hi : i.val<6) : NonM M a i := by
      have h := hh i.val hi
      have h' : word M c (i+(j+1))=false := by
        simpa [add_comm,add_left_comm,add_assoc] using h
      simpa [NonM,a,atIndex,add_right_comm] using wf.mp h'
    have had : G.Adj (M (a 0)) (a 12) := by rw [← hm];exact (ga.step 12).symm
    obtain ⟨w,hw,h0,h12⟩ := fourth S.hd (S.ma _).symm had (ga.inj.ne (by decide))
    obtain ⟨g,g0,g1,g12⟩ := I _ _ _ _ _ _ (ga.step 0) (hn 0 (by decide)) had
      (ga.inj.ne (by decide)) (ga.step 0) (hn 0 (by decide)) hw h0.symm
    have g13 : g (a 13) = a 13 := by rw [hm,← S.equiv,g0]
    have g7 := S.fixed ga g g0 g1 7 (fun i hi => hn i (by omega)) le_rfl
    have nb : g (a 12) ≠ a 12 := by rw [g12];exact h12.symm
    exact ((ga.map g).atIndex 13).flip.apart (ga.atIndex 13).flip S.hg g13 nb
      6 6 (by decide) (by decide) (by decide) g7
  simp [e]

end Fourteen.Ports
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen.Ports
open Junction
variable {V : Type} {G : SimpleGraph V} {M : V → V}
  {a b c : Ring V} {p q d e : ℕ}

def Available (G : SimpleGraph V) (M : V → V) (c : Ring V) (d : ℕ) :=
  ∃ a, Good G a ∧ Spoke c a d ∧ a 13 = M (c 0)

def OpenPort (G : SimpleGraph V) (M : V → V) (c : Ring V) (d : ℕ) :=
  ∀ z, G.Adj (M (c 0)) z → z ≠ c 0 →
    ∃ a, Good G a ∧ Spoke c a d ∧ a 13 = M (c 0) ∧ a 12=z

lemma Prefix.map [Fintype V] [DecidableRel G.Adj] (h : Prefix M a p) (S : Action G M)
    (g : G ≃g G) : Prefix M (g ∘ a) p := by
  refine ⟨h.len,fun i hi e => h.skip _ hi ((S.transport g _ _).mp e), ?_⟩
  exact (S.transport g _ _).mpr h.last

lemma Prefix.stop (h : Prefix M a p) (k : ℕ) (e : k=p) :
    a ((k : Fin 14)+1)=M (a k) := by rw [e];exact h.last

lemma Prefix.differ (ha : Prefix M a p) (hb : Prefix M b q)
    (hn : p ≠ q) (k : ℕ) (h : min p q=k) (e : a k=b k) :
    a ((k : Fin 14)+1) ≠ b ((k : Fin 14)+1) := by
  obtain ⟨_,_⟩ := ha.len
  obtain ⟨_,_⟩ := hb.len
  have hk : (k : Fin 14).val = k := Nat.mod_eq_of_lt (by omega)
  intro eq
  by_cases ep : k=p
  · exact hb.skip k (by omega) (eq.symm.trans ((ha.stop k ep).trans (congrArg M e)))
  exact ha.skip k (by omega) (eq.trans ((hb.stop k (by omega)).trans (congrArg M e.symm)))

variable [Fintype V] [DecidableRel G.Adj]
lemma Action.junction (S : Action G M) (gc : Good G c)
    (u : Available G M c d) (v : OpenPort G M (flip c) e)
    (hs : d+e=4) : cycleGraph 32 ⊑ G := by
  obtain ⟨a,ga,s,ma⟩ := u
  have h0 : a 0=c 0 := (s.common 0 (by simp)).symm
  have h12 : G.Adj (M (c 0)) (a 12) := by rw [← ma];exact (ga.step 12).symm
  obtain ⟨z,hz,hz0,hz12⟩ := fourth S.hd (S.ma _).symm h12
    (by rw [← h0];exact ga.inj.ne (by decide))
  obtain ⟨b,gb,t,mb,b12⟩ := v z hz hz0.symm
  have t0 : b 0 = c 0 := (t.common 0 (by simp)).symm
  have f : Spoke (flip a) (flip b) 1 := by
    refine ⟨by decide,?_,fun he => hz12 (he.trans b12),?_⟩
    · intro i hi
      fin_cases i <;> try contradiction
      · exact h0.trans t0.symm
      · exact ma.trans mb.symm
    · exact fun he => gc.inj.ne (by decide : (1 : Fin 14) ≠ 13)
        ((s.common 1 s.len.1).trans (he.trans (t.common 1 t.len.1).symm))
  have s' : Spoke c (flip (flip a)) d := by
    rwa [show flip (flip a)=a by funext i;simp [flip]]
  have t' : Spoke b (flip c) e :=
    ⟨t.len,fun i hi => (t.common i hi).symm,t.diverge.symm,t.outset.symm⟩
  exact Junction.perimeter S.hg gc ga.flip gb s' f t' (by omega)

lemma Action.common_prefix (S : Action G M) (ga : Good G a) (gb : Good G b)
    (ha : Prefix M a p) (hb : Prefix M b q) (h0 : a 0=b 0) (h1 : a 1=b 1)
    (h13 : a 13 ≠ b 13) (hne : p ≠ q) (hl : min p q ≤ 3) :
    Spoke a b (min p q) := by
  have hp := ha.len
  have hq := hb.len
  have e2 (h : 2 ≤ min p q) : a 2=b 2 := by
    apply S.step ga gb h0 h1 hb.head
    exact iff_of_false (ha.skip 1 (show 1 < p by omega)) (hb.skip 1 (show 1 < q by omega))
  have e3 (h : 3 ≤ min p q) : a 3=b 3 := by
    apply S.step ga.shift gb.shift h1 (e2 (by omega)) (hb.skip 1 (show 1 < q by omega))
    exact iff_of_false (ha.skip 2 (show 2 < p by omega)) (hb.skip 2 (show 2 < q by omega))
  have E : ∀ i : Fin 14, i.val ≤ min p q → a i=b i := by
    intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact e2 hi
    · exact e3 hi
  refine ⟨by omega,E,?_,h13⟩
  rw [Nat.cast_add,Nat.cast_one]
  exact ha.differ hb hne _ rfl (E _ (Nat.mod_le _ _))

lemma Action.openPort (S : Action G M) (I : Independent G M) (gc : Good G c)
    (h13 : c 13 ≠ M (c 0)) (u : Prefix M c p) (hr : Has G M q)
    (hn : p ≠ q) (hl : min p q ≤ 3) : OpenPort G M c (min p q) := by
  obtain ⟨a,ga,ma,r⟩ := hr
  intro z hz zn
  obtain ⟨g,e,f,t⟩ := I (a 0) (a 1) (a 12) (c 0) (c 1) z
    (ga.step 0) r.head (by rw [← ma];exact (ga.step 12).symm)
    (ga.inj.ne (by decide)) (gc.step 0) u.head hz zn
  have hm : g (a 13) = M (c 0) := by rw [ma,← S.equiv,e]
  exact ⟨_,ga.map g,S.common_prefix gc (ga.map g) u (r.map S g) e.symm f.symm
    (fun h => h13 (h.trans hm)) hn hl,hm,t⟩

lemma Action.available (S : Action G M) (gc : Good G c)
    (h13 : c 13 ≠ M (c 0)) (u : Prefix M c p) (hr : Has G M q)
    (hn : p ≠ q) (hl : min p q ≤ 3) : Available G M c (min p q) := by
  obtain ⟨a,ga,ma,r⟩ := hr
  obtain ⟨g,e,f⟩ := S.nt (a 0) (a 1) (c 0) (c 1)
    (ga.step 0) r.head (gc.step 0) u.head
  have hm : g (a 13) = M (c 0) := by rw [ma,← S.equiv,e]
  exact ⟨_,ga.map g,S.common_prefix gc (ga.map g) u (r.map S g) e.symm f.symm
    (fun h => h13 (h.trans hm)) hn hl,hm⟩

end Fourteen.Ports
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen.Ports
open Junction
variable {V : Type} {G : SimpleGraph V} {M : V → V}
  {a b c : Ring V} {p q d e : ℕ}

variable [Fintype V] [DecidableRel G.Adj]

lemma Action.tie_one (S : Action G M) (I : Independent G M) (gc : Good G c)
    (h13 : c 13 ≠ M (c 0)) (u : Prefix M c 1) (hr : Has G M 1) :
    Available G M c 2 := by
  obtain ⟨a,ga,ma,r⟩ := hr
  have m : c 2=M (c 1) := u.last
  have n : a 2=M (a 1) := r.last
  obtain ⟨z,hz,h1,h3⟩ := fourth S.hd (gc.step 1).symm (gc.step 2) (gc.inj.ne (by decide))
  obtain ⟨g,e,f,t⟩ := I (a 1) (a 0) (a 3) (c 1) (c 0) z
    (ga.step 0).symm (S.flip_non r.head) (by rw [← n];exact ga.step 2)
    (ga.inj.ne (by decide)) (gc.step 0).symm (S.flip_non u.head) (by rw [← m];exact hz) h1.symm
  have hm : g (a 13) = M (c 0) := by rw [ma,← S.equiv,f]
  have h2 : c 2=g (a 2) := by rw [n,← S.equiv,e,m]
  refine ⟨_,ga.map g,⟨by decide,?_,fun he => h3 (he.trans t),fun he => h13 (he.trans hm)⟩,hm⟩
  intro i hi
  fin_cases i <;> try contradiction
  · exact f.symm
  · exact e.symm
  · exact h2

lemma Action.tie_two (S : Action G M) (I : Independent G M) (gc : Good G c)
    (h13 : c 13 ≠ M (c 0)) (u : Prefix M c 2) (hr : Has G M 2) :
    Available G M c 3 := by
  obtain ⟨a,ga,ma,r⟩ := hr
  have m : c 3=M (c 2) := u.last
  have n : a 3=M (a 2) := r.last
  obtain ⟨z,hz,h2,h4⟩ := fourth S.hd (gc.step 2).symm (gc.step 3) (gc.inj.ne (by decide))
  obtain ⟨g,e,f,t⟩ := I (a 2) (a 1) (a 4) (c 2) (c 1) z
    (ga.step 1).symm (S.flip_non (r.skip 1 (by decide))) (by rw [← n];exact ga.step 3)
    (ga.inj.ne (by decide)) (gc.step 1).symm (S.flip_non (u.skip 1 (by decide))) (by rw [← m];exact hz) h2.symm
  have h0 : c 0=g (a 0) := S.step (gc.atIndex 2).flip ((ga.atIndex 2).flip.map g)
    e.symm f.symm (fun he => S.flip_non (r.skip 1 (by decide)) ((S.transport g (flip (atIndex a 2)) 0).mp he))
    (iff_of_false (S.flip_non u.head)
      (fun he => S.flip_non r.head ((S.transport g (flip (atIndex a 2)) 1).mp he)))
  have hm : g (a 13) = M (c 0) := by rw [ma,← S.equiv,h0]
  have h3 : c 3=g (a 3) := by rw [n,← S.equiv,e,m]
  exact ⟨_,ga.map g,three_spoke gc (ga.map g) h0 f.symm e.symm h3 (fun he => h4 (he.trans t))
    (fun he => h13 (he.trans hm)),hm⟩

/-- Reverse the two sides around a matching edge in a 2,1 pair of runs. -/
lemma Action.pair_tie (S : Action G M) (I : Independent G M) (gc : Good G c)
    (h13 : c 13 ≠ M (c 0)) (u : Prefix M c 1) (_v : Prefix M (flip c) 1)
    (next : c 4=M (c 3)) : Available G M c 3 := by
  have m : c 2=M (c 1) := u.last
  obtain ⟨g,e,f,t⟩ := I (c 2) (c 3) (c 0) (c 1) (c 0) (c 3)
    (gc.step 2) (by rw [← S.flip_match m];exact gc.inj.ne (by decide))
    (by rw [← S.flip_match m];exact (gc.step 0).symm)
    (gc.inj.ne (by decide)) (gc.step 0).symm (S.flip_non u.head)
    (by rw [← m];exact gc.step 2) (gc.inj.ne (by decide))
  have h2 : c 2=g (c 1) := by rw [S.flip_match m,← S.equiv,e,← m]
  have h4 : c 4 ≠ g (c 13) := by
    intro h
    exact h13 (g.injective (by rw [← h,next,← S.equiv,t]))
  have hm : g (c 4) = M (c 0) := by rw [next,← S.equiv,f]
  exact ⟨_,(gc.atIndex 3).flip.map g,three_spoke gc ((gc.atIndex 3).flip.map g)
    f.symm e.symm h2 t.symm h4 (fun he => h13 (he.trans hm)),hm⟩

end Fourteen.Ports
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen.Ports
open Junction
variable {V : Type} {G : SimpleGraph V} {M : V → V}
  {a b c : Ring V} {p q d e : ℕ}

lemma from_word {i : Fin 14} (h : runAt (word M c) p i) :
    c (i+1) = M (c i) ∧
    c (i+↑(p+1)+1) = M (c (i+↑(p+1))) ∧
    ∀ k : ℕ, k < p → NonM M c (i+↑(k+1)) := by
  simpa only [runAt,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.not_eq_true',
    wt,wf,and_assoc] using h

variable [Fintype V] [DecidableRel G.Adj]
lemma Action.extract (S : Action G M) (gc : Good G c) (hp : 1 ≤ p ∧ p ≤ 5)
    (h : has (word M c) p) : Has G M p := by
  rw [has,List.any_eq_true] at h
  obtain ⟨i,_,hi⟩ := h
  obtain ⟨m,n,u⟩ := from_word hi
  refine ⟨_,gc.rot (i+1),?_,hp,?_,?_⟩
  · unfold rot
    rw [add_zero,add_assoc, show (1:Fin 14)+13=0 by decide,add_zero]
    exact S.flip_match m
  · intro k hk
    simpa [NonM,rot,add_assoc,add_comm,add_left_comm] using u k.val hk
  · simpa [rot,add_assoc,add_comm,add_left_comm] using n

lemma Action.site (S : Action G M) (h : Has G M (p+q)) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ c, Good G c ∧ Prefix M c p ∧ Prefix M (flip c) q := by
  obtain ⟨a,ga,m,u⟩ := h
  have hl := u.len
  refine ⟨_,ga.rot q,⟨by omega,?_,?_⟩,⟨by omega,?_,?_⟩⟩
  · intro i hi
    have he : ((q : Fin 14)+i).val < p+q := by
      rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (show q < 14 by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    simpa [NonM,rot,add_assoc] using u.skip _ he
  · simpa [rot,add_assoc,add_comm,add_left_comm] using u.last
  · intro i hi
    let k := q-i.val-1
    have he : ((k : Fin 14)).val < p+q := by
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (by unfold k;omega)]
      unfold k
      omega
    have e : (k : Fin 14)+1+i=(q : Fin 14) := by
      have hh : k+1+i.val=q := by unfold k;omega
      simpa using congrArg (fun n : ℕ => (n : Fin 14)) hh
    unfold NonM flip rot
    rw [← e,show (k : Fin 14)+1+i+ -(i+1)=k by abel,
      show (k : Fin 14)+1+i+ -i=(k : Fin 14)+1 by abel]
    exact S.flip_non (u.skip _ he)
  · unfold flip rot
    rw [show (q : Fin 14)+ -((q : Fin 14)+1)=13 by
      rw [show (13:Fin 14) = -1 by decide];abel, add_neg_cancel]
    exact m

lemma Action.pair21 (S : Action G M) (I : Independent G M) (gc : Good G c)
    (h : Ports.pair21 (word M c)) : cycleGraph 32 ⊑ G := by
  rw [Ports.pair21,List.any_eq_true] at h
  obtain ⟨i,_,hi⟩ := h
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp hi
  have hr := S.extract gc (show 1 ≤ 2 ∧ 2 ≤ 5 by decide)
    (by rw [has,List.any_eq_true];exact ⟨i,by simp,a⟩)
  obtain ⟨m,n,u⟩ := from_word a
  obtain ⟨_,f,_⟩ := from_word b
  let x := rot c (i+2)
  have g : Good G x := gc.rot _
  have q1 : x 13 ≠ M (x 0) := by
    change c (i+2+13) ≠ M (c (i+2+0))
    rw [add_zero,add_assoc,show (2:Fin 14)+13=1 by decide]
    exact S.flip_non (by simpa [NonM,add_assoc] using u 0 (by decide))
  have p1 : x 1 ≠ M (x 0) := by
    simpa [x,rot,NonM] using u 1 (by decide)
  have h2 : x 2=M (x 1) := by
    unfold x rot
    rw [add_assoc,add_assoc]
    rw [add_assoc] at n
    exact n
  have h12 : x 12=M (x 13) := by
    unfold x rot
    rw [add_assoc,add_assoc,show (2:Fin 14)+12=0 by decide,add_zero,
      show (2:Fin 14)+13=1 by decide]
    exact S.flip_match m
  have h4 : x 4=M (x 3) := by
    unfold x rot
    rw [add_assoc,add_assoc]
    rw [add_assoc i 3,add_assoc] at f
    exact f
  have px : Prefix M x 1 := ⟨by decide,fun j hj => by
    rw [show j=0 by omega];exact p1,h2⟩
  have qx : Prefix M (flip x) 1 := ⟨by decide,fun j hj => by
    rw [show j=0 by omega];exact q1,h12⟩
  exact S.junction g (S.pair_tie I g q1 px qx h4)
    (S.openPort I g.flip p1 qx hr (by decide) (by decide)) (by decide)

end Fourteen.Ports
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen.Ports
variable {V : Type} {G : SimpleGraph V} {M : V → V}
  {a b c : Ring V} [Fintype V] [DecidableRel G.Adj]

lemma Action.sparse (S : Action G M) (gc : Good G c) : sparse (word M c) := by
  rw [Ports.sparse,List.all_eq_true]
  intro i _
  by_cases h : c (i+1)=M (c i)
  · have ne : c (i+1+1) ≠ M (c (i+1)) := by
      rw [← S.flip_match h]
      exact gc.inj.ne ((by decide : ∀ i : Fin 14, i+1+1 ≠ i) i)
    simp [word,ne]
  simp [word,h]

lemma Action.bad_start (S : Action G M) (I : Independent G M) (gc : Good G c)
    (hm : c 1 = M (c 0)) (h1 : c 2 ≠ M (c 1)) (h2 : c 3 ≠ M (c 2)) :
    cycleGraph 32 ⊑ G := by
  have h13 : c 0 ≠ M (c 13) := S.flip_non (by rw [← hm];exact gc.inj.ne (by decide))
  have K := classify (word M c) (wt.mpr hm) (wf.mpr h1) (wf.mpr h2) (wf.mpr h13)
    (S.sparse gc) (S.bounded I gc)
  rcases K with h4|⟨h3,h1'|h2'⟩|⟨h5,h1'|h2'|h3⟩|h
  · have u := S.extract gc (by decide : 1 ≤ 4 ∧ 4 ≤ 5) h4
    obtain ⟨d,g,f,b⟩ := S.site (p:=1) (q:=3) u (by decide) (by decide)
    exact S.junction g (S.available g b.head f u (by decide) (by decide))
      (S.openPort I g.flip f.head b u (by decide) (by decide)) (by decide)
  · have u := S.extract gc (by decide : 1 ≤ 3 ∧ 3 ≤ 5) h3
    have v := S.extract gc (by decide : 1 ≤ 1 ∧ 1 ≤ 5) h1'
    obtain ⟨d,g,f,b⟩ := S.site (p:=1) (q:=2) u (by decide) (by decide)
    exact S.junction g (S.tie_one I g b.head f v)
      (S.openPort I g.flip f.head b u (by decide) (by decide)) (by decide)
  · have u := S.extract gc (by decide : 1 ≤ 3 ∧ 3 ≤ 5) h3
    have v := S.extract gc (by decide : 1 ≤ 2 ∧ 2 ≤ 5) h2'
    obtain ⟨d,g,f,b⟩ := S.site (p:=2) (q:=1) u (by decide) (by decide)
    exact S.junction g (S.tie_two I g b.head f v)
      (S.openPort I g.flip f.head b u (by decide) (by decide)) (by decide)
  · have u := S.extract gc (by decide : 1 ≤ 5 ∧ 5 ≤ 5) h5
    have v := S.extract gc (by decide : 1 ≤ 1 ∧ 1 ≤ 5) h1'
    obtain ⟨d,g,f,b⟩ := S.site (p:=2) (q:=3) u (by decide) (by decide)
    exact S.junction g (S.available g b.head f v (by decide) (by decide))
      (S.openPort I g.flip f.head b u (by decide) (by decide)) (by decide)
  · have u := S.extract gc (by decide : 1 ≤ 5 ∧ 5 ≤ 5) h5
    have v := S.extract gc (by decide : 1 ≤ 2 ∧ 2 ≤ 5) h2'
    obtain ⟨d,g,f,b⟩ := S.site (p:=3) (q:=2) u (by decide) (by decide)
    exact S.junction g (S.available g b.head f v (by decide) (by decide))
      (S.openPort I g.flip f.head b u (by decide) (by decide)) (by decide)
  · have u := S.extract gc (by decide : 1 ≤ 5 ∧ 5 ≤ 5) h5
    have v := S.extract gc (by decide : 1 ≤ 3 ∧ 3 ≤ 5) h3
    obtain ⟨d,g,f,b⟩ := S.site (p:=4) (q:=1) u (by decide) (by decide)
    exact S.junction g (S.available g b.head f v (by decide) (by decide))
      (S.openPort I g.flip f.head b u (by decide) (by decide)) (by decide)
  · exact S.pair21 I gc h

/-- With independent local actions on the two sides of a matching edge,
a face meeting two consecutive nonmatching edges stays entirely off
the matching, unless a 32-cycle already exists. -/
theorem Action.independent_pure (S : Action G M) (I : Independent G M)
    (h32 : ¬cycleGraph 32 ⊑ G) (gc : Good G c)
    (h1 : c 1 ≠ M (c 0)) (h13 : c 13 ≠ M (c 0)) :
    ∀ i, c (i+1) ≠ M (c i) := by
  have prev (i : Fin 14) (p : NonM M c (i+1)) (q : NonM M c (i+2)) : NonM M c i := by
    intro hm
    apply h32
    apply S.bad_start I (gc.rot i)
    · simpa [rot] using hm
    · exact (by simpa [NonM,rot,add_assoc] using p)
    · exact (by simpa [NonM,rot,add_assoc] using q)
  have all (n : ℕ) : NonM M c (-(n : Fin 14)) ∧ NonM M c (-(n : Fin 14)-1) := by
    induction n with
    | zero => exact ⟨h1,S.flip_non h13⟩
    | succ n ih =>
      rw [Nat.cast_succ,neg_add,← sub_eq_add_neg]
      refine ⟨ih.2,prev _ (by simpa using ih.2) ?_⟩
      rw [show (-(n : Fin 14)-1-1)+2= -(n : Fin 14) by abel]
      exact ih.1
  intro i
  simpa [NonM] using (all (-i).val).1

end Fourteen.Ports
end
section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen
variable {V : Type} {G : SimpleGraph V}

lemma Path.no_repeat16 (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (h16 : ¬cycleGraph 16 ⊑ G) {n : ℕ} {p : ℕ → V} (hp : Path G p n)
    (h14 : ∀ i, p i ≠ p (i+14)) (hn : 0 < n) (h : n < 17) : p 0 ≠ p n := by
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
        ih _ (by omega) hq (fun k => by simpa only [← Nat.add_assoc] using h14 (i.val+k)) (by omega) (by omega)
    have hh : ¬cycleGraph n ⊑ G := by
      rcases (show n < 14 ∨ n = 14 ∨ n = 15 ∨ n = 16 by omega) with hh|rfl|rfl|rfl
      · exact hg n h3 hh
      · exact (h14 0 he).elim
      · exact odd 7 (by decide)
      · exact h16
    apply hh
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

lemma unique32 (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h16 : ¬cycleGraph 16 ⊑ G) (f : Fin 32 → V)
    (hs : ∀ i, G.Adj (f i) (f (i+1))) (ht : ∀ i, f i ≠ f (i+2))
    (h14 : ∀ i, f i ≠ f (i+14)) : Injective f := by
  have hl : ∀ i j : Fin 32, i ≠ j → (j-i).val < 17 ∨ (i-j).val < 17 := by decide
  have aux (i j : Fin 32) (hne : i ≠ j) (h : (j-i).val < 17) : f i ≠ f j := by
    have hp : Path G (fun k => f (i + (k : Fin 32))) (j-i).val := by
      constructor
      · intro k _
        simpa [add_assoc] using hs (i+k)
      · intro k _
        simpa [add_assoc] using ht (i+k)
    have hpos : 0 < (j-i).val := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr hne.symm)
    simpa [add_comm i] using hp.no_repeat16 hg odd h16
      (fun k => by simpa [add_assoc] using h14 (i+k)) hpos h
  intro i j he
  by_contra hn
  rcases hl i j hn with h|h
  · exact aux i j hn h he
  · exact aux j i (Ne.symm hn) h he.symm

end Fourteen
end
section
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Fourteen.Ports
variable {V : Type} {G : SimpleGraph V} {M : V → V} [Fintype V] [DecidableRel G.Adj]

def Clear (M : V → V) (c : Ring V) := ∀ i, c (i+1) ≠ M (c i)

omit [Fintype V] [DecidableRel G.Adj] in
lemma toCopy {c : Ring V} (h : Good G c) :
    ∃ C : (cycleGraph 14).Copy G, ∀ i, C i = c i := by
  refine ⟨{toHom := {toFun := c,map_rel' := ?_},injective' := h.inj},fun _ => rfl⟩
  intro i j he
  rcases (by decide : ∀ i j : Fin 14, (cycleGraph 14).Adj i j →
      i=j+1 ∨ j=i+1) i j he with rfl|rfl
  · exact (h.step _).symm
  · exact h.step _

lemma Action.stay (S : Action G M) {c : Ring V} (gc : Good G c) (hc : Clear M c)
    {x y : V} (hx : x ∈ Set.range c) (h : G.Adj x y) (hn : y ≠ M x) : y ∈ Set.range c := by
  obtain ⟨i,rfl⟩ := hx
  have ne : c (i-1) ≠ M (c i) := S.flip_non (by simpa using hc (i-1))
  have hprev : G.Adj (c i) (c (i-1)) := by simpa using (gc.step (i-1)).symm
  rcases three S.hd (S.ma _) (gc.step i) hprev h (hc i).symm ne.symm
    (gc.inj.ne ((by decide : ∀ i : Fin 14, i+1 ≠ i-1) _)) with he|he|he
  · exact (hn he).elim
  · exact ⟨_,he.symm⟩
  · exact ⟨_,he.symm⟩

lemma Action.consistent (S : Action G M) {a b : Ring V} (ga : Good G a) (gb : Good G b)
    (ha : Clear M a) (hb : Clear M b) (x : V) (hx : x ∈ Set.range a)
    (hy : x ∈ Set.range b) : Set.range a ⊆ Set.range b := by
  obtain ⟨i,rfl⟩ := hx
  have go (n : ℕ) : a (i+(n : Fin 14)) ∈ Set.range b := by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact S.stay gb hb ih (ga.step _) (ha _)
  rintro _ ⟨j,rfl⟩
  simpa using go (j-i).val

theorem Action.factor (S : Action G M) (_ht : ∀ x y, ∃ g : G ≃g G, g x=y)
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty)
    (pure : ∀ c, Good G c → c 1 ≠ M (c 0) → c 13 ≠ M (c 0) → ∀ i, c (i+1) ≠ M (c i)) :
    ∃ F : Set ((cycleGraph 14).Copy G), (∀ y, ∃ D ∈ F, D 0 = y) ∧
      ∀ A ∈ F, ∀ B ∈ F, ∀ y, y ∈ Set.range A → y ∈ Set.range B → Set.range A = Set.range B := by
  refine ⟨{C | Good G C ∧ Clear M C},fun x => ?_,?_⟩
  · obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((G.neighborFinset x).erase (M x)).card by
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (S.ma _)),
        G.card_neighborFinset_eq_degree,S.hd];decide)
    obtain ⟨hu',hu⟩ := mem_erase.mp hu
    have e := (G.mem_neighborFinset _ _).mp hu
    obtain ⟨v,f,hv,uv⟩ := fourth S.hd (S.ma x) e hu'.symm
    obtain ⟨c,hc⟩ := full x u v e f uv
    obtain ⟨gc,a,b,d⟩ := mt.mp hc
    have cc := pure c gc (by rwa [a,b]) (by rw [a,d];exact hv.symm)
    obtain ⟨C,E⟩ := toCopy gc
    have eq : (C : Ring V)=c := funext E
    exact ⟨C,by change Good G C ∧ Clear M C;rw [eq];exact ⟨gc,cc⟩,(E 0).trans a⟩
  · rintro A ⟨ga,ha⟩ B ⟨gb,hb⟩ x hx hy
    exact Set.Subset.antisymm (S.consistent ga gb ha hb x hx hy)
      (S.consistent gb ga hb ha x hy hx)

end Fourteen.Ports
end

section
/-
# Invariant directed edge labels from a trivial local action

Transport a labeling at one vertex by arbitrary automorphisms. The
stabilizer assumption makes the labels independent of the choice of
transport. Reversal gives an involution on the three labels.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Fourteen.Ports
variable {V : Type} {G : SimpleGraph V}

def InverseType (f : Fin 3 → V → V) :=
  (∀ x i, f i (f i x) = x) ∨
    ((∀ x, f 0 (f 0 x) = x) ∧ (∀ x, f 1 (f 2 x) = x) ∧ ∀ x, f 2 (f 1 x) = x)

def Labelled (G : SimpleGraph V) :=
  ∃ f : Fin 3 → V → V,
    (∀ x, Injective (fun i => f i x)) ∧
    (∀ x i, G.Adj x (f i x)) ∧
    (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ i z, g (f i z) = f i (g z)) ∧
    InverseType f

lemma reorder (s : Fin 3 → Fin 3) (h : Involutive s) :
    (∀ i, s i=i) ∨ ∃ p : Fin 3 → Fin 3, Injective p ∧
      s (p 0) = p 0 ∧ s (p 1) = p 2 ∧ s (p 2) = p 1 := by
  by_cases hh : ∀ i, s i=i
  · exact Or.inl hh
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  have third : ∀ i j : Fin 3, j ≠ i → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k,hki,hkj⟩ := third i (s i) hi
  have hk : s k=k := by
    have tr : ∀ k i j t : Fin 3, k ≠ i → k ≠ j → j ≠ i →
        t ≠ i → t ≠ j → t=k := by decide
    exact tr k i (s i) (s k) hki hkj hi (fun he => hkj (by rw [← he,h k]))
      (h.injective.ne hki)
  have inj : ∀ a b c : Fin 3, a ≠ b → a ≠ c → c ≠ b → Injective ![a,b,c] := by decide
  exact Or.inr ⟨![k,i,s i],inj k i (s i) hki hkj hi,hk,rfl,h i⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma enumerate (hd : ∀ x, G.degree x=3) (x : V) :
    ∃ f : Fin 3 → V, Injective f ∧ ∀ y, G.Adj x y ↔ ∃ i, f i = y := by
  let e : (G.neighborFinset x) ≃ Fin 3 := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe,G.card_neighborFinset_eq_degree,hd])
  refine ⟨fun i => (e.symm i).val,fun i j h => e.symm.injective (Subtype.ext h),?_⟩
  intro y
  rw [← G.mem_neighborFinset]
  constructor
  · intro h
    exact ⟨e ⟨y,h⟩,by simp⟩
  · rintro ⟨i,rfl⟩
    exact (e.symm i).property

def Fixed (G : SimpleGraph V) :=
  ∀ x y, G.Adj x y → ∀ g : G ≃g G, g x=x → g y=y

def ArcTrans (G : SimpleGraph V) :=
  ∀ x u y v, G.Adj x u → G.Adj y v → ∃ g : G ≃g G, g x=y ∧ g u=v

theorem labelled (hd : ∀ x, G.degree x=3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x=y) (x : V) (hfix : Fixed G) : Labelled G := by
  obtain ⟨l,hl,hne⟩ := enumerate hd x
  choose g hg using ht x
  let f := fun i z => g z (l i)
  have hf (z : V) : Injective (fun i => f i z) := (g z).injective.comp hl
  have adj (z w : V) : G.Adj z w ↔ ∃ i, f i z = w := by
    have hr : G.Adj x ((g z).symm w) ↔ G.Adj z w := by
      rw [← (g z).map_rel_iff]
      simp [hg]
    rw [← hr,hne]
    constructor
    · rintro ⟨i,he⟩
      exact ⟨i,by simp [f,he]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,by simp [f]⟩
  have ha (z : V) (i : Fin 3) : G.Adj z (f i z) := (adj _ _).mpr ⟨i,rfl⟩
  have comm (a : G ≃g G) (i : Fin 3) (z : V) : a (f i z) = f i (a z) := by
    let b := ((g z).trans a).trans (g (a z)).symm
    have hb : b x=x := by
      change (g (a z)).symm (a (g z x))=x
      rw [hg]
      exact (g (a z)).injective (by simp [hg])
    have he := hfix x (l i) ((hne _).mpr ⟨i,rfl⟩) b hb
    change (g (a z)).symm (a (g z (l i))) = l i at he
    simpa [f] using congrArg (g (a z)) he
  have inv (i : Fin 3) : ∃ j, ∀ z, f j (f i z) = z := by
    obtain ⟨j,hj⟩ := (adj (f i x) x).mp (ha x i).symm
    refine ⟨j,?_⟩
    intro z
    have he := congrArg (g z) hj
    rw [comm,comm,hg] at he
    exact he
  choose s hs using inv
  have hss : Involutive s := by
    intro i
    apply hf x
    have he := hs (s i) (f i x)
    rw [hs i x] at he
    exact he
  have equivariant (p : Fin 3 → Fin 3) (z w : V) :
      ∃ a : G ≃g G, a z=w ∧ ∀ i t, a (f (p i) t)=f (p i) (a t) := by
    obtain ⟨a,ha'⟩ := ht z w
    exact ⟨a,ha',fun i => comm a (p i)⟩
  rcases reorder s hss with hid|⟨p,hp,h0,h1,h2⟩
  · refine ⟨f,hf,ha,equivariant id,Or.inl ?_⟩
    intro z i
    simpa only [hid] using hs i z
  · refine ⟨fun i => f (p i),fun z => (hf z).comp hp,fun z i => ha z (p i),equivariant p,
      Or.inr ⟨?_,?_,?_⟩⟩
    · intro z
      simpa only [h0] using hs (p 0) z
    · intro z
      simpa only [h2] using hs (p 2) z
    · intro z
      simpa only [h1] using hs (p 1) z

end Fourteen.Ports
end

section
open SimpleGraph Function
open Fin.NatCast

namespace Fourteen.Ports
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- The three local actions, by their orbit sizes on the neighbors. -/
theorem cases (hd : ∀ x, G.degree x=3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x=y) (hg : Girth G) (x0 : V) :
    Labelled G ∨ (∃ M, Action G M) ∨ ArcTrans G := by
  by_cases hf : Fixed G
  · exact .inl (labelled hd ht x0 hf)
  right
  unfold Fixed at hf
  push Not at hf
  obtain ⟨x,u,adj,f,fx,fu⟩ := hf
  have adj' : G.Adj x (f u) := by rwa [← fx,f.map_rel_iff]
  obtain ⟨m,am,um,vm⟩ := fourth hd adj adj' fu.symm
  choose g eg using ht x
  let M := fun y => g y m
  let R := fun y v => ∃ h : G ≃g G, h x=y ∧ h u=v
  have alt (y v) (a : G.Adj y v) : R y v ∨ M y=v := by
    have z : G.Adj x ((g y).symm v) := by rw [← (g y).map_rel_iff];simpa [eg]
    rcases three hd adj adj' am z fu.symm um vm with e|e|e
    · exact .inl ⟨g y,eg y,by rw [← e];simp⟩
    · exact .inl ⟨f.trans (g y), by simp [fx,eg],by
        change g y (f u) = v
        rw [← e];simp⟩
    · exact .inr (by unfold M;rw [← e];simp)
  have act (y v) (r : R y v) (h : G ≃g G) : R (h y) (h v) := by
    obtain ⟨j,rfl,rfl⟩ := r
    exact ⟨j.trans h,rfl,rfl⟩
  have compose (y v z w) (r : R y v) (t : R z w) : ∃ h : G ≃g G, h y=z ∧ h v=w := by
    obtain ⟨i,rfl,rfl⟩ := r
    obtain ⟨j,rfl,rfl⟩ := t
    exact ⟨i.symm.trans j,by simp,by simp⟩
  by_cases rm : R x m
  · right
    have total (y v) (a : G.Adj y v) : R y v := by
      rcases alt y v a with h|rfl
      · exact h
      · have h := act _ _ rm (g y)
        rwa [eg] at h
    exact fun y v z w a b => compose _ _ _ _ (total _ _ a) (total _ _ b)
  left
  have ma (y : V) : G.Adj y (M y) := by
    have e := (g y).map_rel_iff.mpr am
    rwa [eg] at e
  have no (y : V) : ¬ R y (M y) := by
    intro h
    apply rm
    have e := act _ _ h (g y).symm
    have z : (g y).symm y=x := by apply (g y).injective;simp [eg]
    simpa [M,z] using e
  have eq (h : G ≃g G) (y : V) : M (h y)=h (M y) := by
    apply (alt _ _ (h.map_rel_iff.mpr (ma y))).resolve_left
    intro q
    exact no y (by simpa using act _ _ q h.symm)
  have many (y v z w) (a : G.Adj y v) (hn : v ≠ M y) (b : G.Adj z w) (kn : w ≠ M z) :
      ∃ h : G ≃g G, h y=z ∧ h v=w :=
    compose _ _ _ _ ((alt _ _ a).resolve_right hn.symm) ((alt _ _ b).resolve_right kn.symm)
  have surj : Surjective M := by
    intro y
    obtain ⟨h,he⟩ := ht (M x) y
    exact ⟨h x,(eq h x).trans he⟩
  have inj : Injective M := Finite.injective_iff_surjective.mpr surj
  refine ⟨M,hd,hg,ma,?_,eq,many⟩
  intro y
  by_contra h
  obtain ⟨w,hw,nw,yw⟩ := fourth hd (ma (M y)) (ma y).symm h
  obtain ⟨g,gm,gy⟩ := many _ _ _ _ (ma y).symm (Ne.symm h) hw nw.symm
  exact yw (inj (by rw [← gy,eq,gm]))

end Fourteen.Ports
end
/-
# An arc-transitive graph of girth fourteen

By @janusnode. Assume some two-edge path lies in two 14-cycles.
Transitivity on edges with orientation gives equal counts on every
two-edge path, since a turn at a cubic vertex is specified by the
neighbor it omits.

At each edge, count faces according to the choices of neighboring
edges on each side. The resulting two-by-two table has equal row
and column sums, so opposite entries agree. Call a three-edge
path maximal if its count is largest among all tables.

If an extension on either side of a maximal path is unavailable,
an inclusion of finite sets with equal size makes it an equality.
This forces a deterministic continuation for every three-edge path,
by transitivity on turns.

Otherwise choose two faces through a maximal path diverging at both
ends. A third face can be made to close a junction with shared lengths
3,1,1. The key count argument is Arc.center. This gives a 32-cycle.
-/

section
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical

namespace Fourteen.Ports
variable {V : Type} {G : SimpleGraph V} {x y z u v w t r : V} {a b c : Ring V}
variable [Fintype V]

/-- A face on the three-edge path u,x,y,v is oriented so that x,y
occupy positions zero and one. -/
noncomputable def bundle (G : SimpleGraph V) (x y u v : V) :=
  (turn G x y u).filter (fun c => c 2=v)
noncomputable def count3 (G : SimpleGraph V) (x y u v : V) := (bundle G x y u v).card
def Maximal (G : SimpleGraph V) (x y u v : V) :=
  ∀ i j k l, count3 G i j k l ≤ count3 G x y u v

lemma memB : c ∈ bundle G x y u v ↔ c ∈ turn G x y u ∧ c 2=v := by simp [bundle]

lemma count_reverse (G : SimpleGraph V) (x y u v : V) :
    count3 G x y u v = count3 G y x v u := by
  have aux (x y u v) : count3 G x y u v ≤ count3 G y x v u := by
    apply card_le_card_of_injOn rev
    · intro c hc
      obtain ⟨hc,k⟩ := memB.mp hc
      obtain ⟨gc,e,f,h⟩ := mt.mp hc
      exact memB.mpr ⟨mt.mpr ⟨gc.rev,f,e,k⟩,h⟩
    · intro a _ b _ he
      funext i
      simpa [rev] using congrFun he (1-i)
  exact le_antisymm (aux _ _ _ _) (aux _ _ _ _)

lemma Maximal.rev (h : Maximal G x y u v) : Maximal G y x v u := by
  intro i j k l
  rw [← count_reverse G x y u v]
  exact h _ _ _ _

lemma map_count (g : G ≃g G) (x y u v : V) : count3 G x y u v ≤ count3 G (g x) (g y) (g u) (g v) := by
  apply card_le_card_of_injOn (fun c => g ∘ c)
  · intro c hc
    obtain ⟨hc,k⟩ := memB.mp hc
    obtain ⟨gc,e,f,h⟩ := mt.mp hc
    exact memB.mpr ⟨mt.mpr ⟨gc.map g,congrArg g e,congrArg g f,congrArg g h⟩,congrArg g k⟩
  · intro a _ b _ he
    exact funext fun i => g.injective (congrFun he i)

lemma Maximal.map (h : Maximal G x y u v) (g : G ≃g G) :
    Maximal G (g x) (g y) (g u) (g v) :=
  fun i j k l => (h i j k l).trans (map_count g _ _ _ _)

variable [DecidableRel G.Adj]
structure Arc (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop where
  hd : ∀ x, G.degree x=3
  hg : Girth G
  arc : ArcTrans G
  h32 : ¬cycleGraph 32 ⊑ G
  full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty
  rep : ∃ x u v, 1 < (turn G x u v).card

lemma Arc.on_edge (S : Arc G) (h : G.Adj x y) :
    ∃ a, Good G a ∧ a 0=x ∧ a 1=y ∧ Maximal G x y (a 13) (a 2) := by
  obtain ⟨d,e,f,hr⟩ := S.rep
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hr)
  obtain ⟨gc,c0,c1,c13⟩ := mt.mp hc
  let m : V × V × V × V → ℕ := fun p => count3 G p.1 p.2.1 p.2.2.1 p.2.2.2
  have hp : 0 < m (d,e,f,c 2) :=
    card_pos.mpr ⟨c,memB.mpr ⟨mt.mpr ⟨gc,c0,c1,c13⟩,rfl⟩⟩
  obtain ⟨⟨i,j,k,l⟩,_,hmax⟩ := exists_max_image univ m ⟨(d,e,f,c 2),mem_univ _⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (bundle G i j k l).card from hp.trans_le
    (hmax _ (mem_univ _)))
  obtain ⟨ha,a2⟩ := memB.mp ha
  obtain ⟨ga,a0,a1,a13⟩ := mt.mp ha
  have hb : Maximal G (a 0) (a 1) (a 13) (a 2) := by
    rw [a0,a1,a13,a2]
    exact fun i j k l => hmax (i,j,k,l) (mem_univ _)
  obtain ⟨g,rfl,rfl⟩ := S.arc _ _ _ _ (ga.step 0) h
  exact ⟨_,ga.map g,rfl,rfl,hb.map g⟩

lemma Arc.sum (S : Arc G) (e : G.Adj x y) (f : G.Adj y v) (g : G.Adj y w)
    (nu : v ≠ x) (nw : w ≠ x) (ne : v ≠ w) (u : V) :
    count3 G x y u v + count3 G x y u w = (turn G x y u).card := by
  have eq : turn G x y u = bundle G x y u v ∪ bundle G x y u w := by
    ext a
    rw [mem_union,memB,memB]
    refine ⟨fun ha => ?_,by tauto⟩
    obtain ⟨ga,e0,e1,_⟩ := mt.mp ha
    have adj : G.Adj y (a 2) := by rw [← e1];exact ga.step 1
    have hn : a 2 ≠ x := by rw [← e0];exact ga.inj.ne (by decide)
    exact ((three S.hd e.symm f g adj nu.symm nw.symm ne).resolve_left hn).imp
      (fun h => ⟨ha,h⟩) (fun h => ⟨ha,h⟩)
  rw [eq,card_union_of_disjoint]
  · rfl
  exact disjoint_left.mpr (fun _ hc hd => ne ((memB.mp hc).2.symm.trans (memB.mp hd).2))

lemma Arc.equalTurns (S : Arc G) (e : G.Adj x y) (f : G.Adj x u) (g : G.Adj x w)
    (nu : u ≠ y) (nw : w ≠ y) (ne : u ≠ w) :
    (turn G x y u).card=(turn G x y w).card := by
  have h : Missing.Star G x y u w := ⟨e,f,g,nu.symm,nw.symm,ne⟩
  obtain ⟨a,ax,au⟩ := S.arc _ _ _ _ f g
  have side : (side G x u).card=(side G x w).card := by
    rw [← Missing.side_map a x u,ax,au]
  have t := h.tr.total S.hd
  have r := h.sw.tr.total S.hd
  omega

lemma Arc.opposite (S : Arc G) (e : G.Adj x y) (f : G.Adj x u) (g : G.Adj x w)
    (nu : u ≠ y) (nw : w ≠ y) (ne : u ≠ w)
    (f' : G.Adj y v) (g' : G.Adj y z) (nv : v ≠ x) (nz : z ≠ x) (ne' : v ≠ z) :
    count3 G x y u v = count3 G x y w z := by
  have hh := S.sum e f' g' nv nz ne' u
  have kk := S.sum e f' g' nv nz ne' w
  rw [S.equalTurns e f g nu nw ne] at hh
  have hl := S.sum e.symm f g nu nw ne v
  have hk := S.sum e.symm f g nu nw ne z
  rw [S.equalTurns e.symm f' g' nv nz ne'] at hl
  rw [count_reverse G y x v u,count_reverse G y x v w] at hl
  rw [count_reverse G y x z u,count_reverse G y x z w] at hk
  omega

lemma Arc.extreme (S : Arc G) (e : G.Adj x y) (f : G.Adj x u) (nu : u ≠ y) :
    ∃ v, G.Adj y v ∧ v ≠ x ∧ Maximal G x y u v := by
  obtain ⟨a,ga,rfl,rfl,h⟩ := S.on_edge e
  by_cases hu : u=a 13
  · subst u
    exact ⟨_,ga.step 1,ga.inj.ne (by decide),h⟩
  obtain ⟨v,hv,hx,hv'⟩ := fourth S.hd (ga.step 0).symm (ga.step 1) (ga.inj.ne (by decide))
  refine ⟨v,hv,hx.symm,fun i j k l => ?_⟩
  rw [S.opposite e f (ga.step 13).symm nu (ga.inj.ne (by decide)) hu
    hv (ga.step 1) hx.symm (ga.inj.ne (by decide)) hv'.symm]
  exact h _ _ _ _

lemma Arc.either (S : Arc G) (e : G.Adj x y) (f : G.Adj x u) (nu : u ≠ y)
    (g : G.Adj y v) (g' : G.Adj y w) (nv : v ≠ x) (nw : w ≠ x) (ne : v ≠ w) :
    Maximal G x y u v ∨ Maximal G x y u w := by
  obtain ⟨a,ha,hn,h⟩ := S.extreme e f nu
  rcases (three S.hd e.symm g g' ha nv.symm nw.symm ne).resolve_left hn with rfl|rfl
  · exact .inl h
  · exact .inr h

end Fourteen.Ports
end

section
open SimpleGraph Function Finset
open Fin.NatCast

namespace Fourteen.Ports
variable {V : Type} {G : SimpleGraph V} {x y z u v w t r : V} {a b c : Ring V}

def Unique3 (G : SimpleGraph V) := ∀ a b, Good G a → Good G b →
  a 0=b 0 → a 1=b 1 → a 2=b 2 → a 3=b 3 → a=b

variable [Fintype V]
def Aligned (G : SimpleGraph V) (x y u : V) :=
  ∀ a ∈ turn G x y u, ∀ b ∈ turn G x y u, a 2=b 2 ↔ a 12=b 12

lemma port_flip (h : a ∈ turn G x y u) : flip a ∈ turn G x u y := by
  obtain ⟨g,e,f,r⟩ := mt.mp h
  exact mt.mpr ⟨g.flip,e,r,f⟩

lemma port_map (g : G ≃g G) (h : a ∈ turn G x y u) :
    g ∘ a ∈ turn G (g x) (g y) (g u) := by
  obtain ⟨gc,e,f,r⟩ := mt.mp h
  exact mt.mpr ⟨gc.map g,congrArg g e,congrArg g f,congrArg g r⟩

lemma Aligned.flip (h : Aligned G x y u) : Aligned G x u y := by
  intro a ha b hb
  exact (h _ (port_flip ha) _ (port_flip hb)).symm

lemma Aligned.map (h : Aligned G x y u) (g : G ≃g G) : Aligned G (g x) (g y) (g u) := by
  intro a ha b hb
  have ua : g.symm ∘ a ∈ turn G x y u := by simpa using port_map g.symm ha
  have ub : g.symm ∘ b ∈ turn G x y u := by simpa using port_map g.symm hb
  simpa using h _ ua _ ub

lemma port_props (h : a ∈ turn G x y u) :
    G.Adj x y ∧ G.Adj x u ∧ y ≠ u ∧ G.Adj y (a 2) ∧ a 2 ≠ x ∧ G.Adj u (a 12) ∧ a 12 ≠ x := by
  obtain ⟨gc,rfl,rfl,rfl⟩ := mt.mp h
  exact ⟨gc.step 0,(gc.step 13).symm,gc.inj.ne (by decide),gc.step 1,gc.inj.ne (by decide),
    (gc.step 12).symm,gc.inj.ne (by decide)⟩

variable [DecidableRel G.Adj]

lemma Arc.move (S : Arc G) (e : G.Adj x y) (f : G.Adj x u) (n : y ≠ u)
    (h : G.Adj z v) (k : G.Adj z w) (m : v ≠ w) :
    ∃ g : G ≃g G, g x=z ∧ ((g y=v ∧ g u=w) ∨ (g y=w ∧ g u=v)) := by
  obtain ⟨a,ha,hya,hua⟩ := fourth S.hd e f n
  obtain ⟨b,hb,hvb,hwb⟩ := fourth S.hd h k m
  obtain ⟨g,rfl,rfl⟩ := S.arc _ _ _ _ ha hb
  have l := (three S.hd hb h k (g.map_rel_iff.mpr e) hvb.symm hwb.symm m).resolve_left
    (g.injective.ne hya)
  have r := (three S.hd hb h k (g.map_rel_iff.mpr f) hvb.symm hwb.symm m).resolve_left
    (g.injective.ne hua)
  refine ⟨g,rfl,?_⟩
  rcases l with l|l <;> rcases r with r|r
  · exact (n (g.injective (l.trans r.symm))).elim
  · exact .inl ⟨l,r⟩
  · exact .inr ⟨l,r⟩
  · exact (n (g.injective (l.trans r.symm))).elim

lemma Arc.of_aligned (S : Arc G) (e : G.Adj x y) (f : G.Adj x u) (n : y ≠ u)
    (h : Aligned G x y u) : Unique3 G := by
  have every (z v w : V) (a : G.Adj z v) (b : G.Adj z w) (m : v ≠ w) : Aligned G z v w := by
    obtain ⟨g,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := S.move e f n a b m
    · exact h.map g
    · exact (h.map g).flip
  intro a b ga gb e₀ e₁ e₂ e₃
  have step (A B : Ring V) (gA : Good G A) (gB : Good G B) (h0 : A 0=B 0)
      (h1 : A 1=B 1) (h2 : A 2=B 2) (h3 : A 3=B 3) : A 4=B 4 := by
    apply (every (B 2) (B 3) (B 1) (gB.step 2) (gB.step 1).symm (gB.inj.ne (by decide))
      (atIndex A 2) (mt.mpr ⟨gA.atIndex 2,h2,h3,h1⟩)
      (atIndex B 2) (mt.mpr ⟨gB.atIndex 2,rfl,rfl,rfl⟩)).mpr h0
  have eq (k : ℕ) : a k=b k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> assumption
      let t := k-4
      have pre (j : ℕ) (hj : j < 4) : rot a t j = rot b t j := by
        simp only [rot,← Nat.cast_add]
        exact ih _ (by unfold t;omega)
      have aux := step _ _ (ga.rot t) (gb.rot t) (pre 0 (by decide))
        (pre 1 (by decide)) (pre 2 (by decide)) (pre 3 (by decide))
      have eq4 : (t : Fin 14)+4 = k := by
        simpa using congrArg (fun i : ℕ => (i : Fin 14)) (show t+4=k by unfold t;omega)
      simpa only [rot,eq4] using aux
  funext i
  simpa using eq i.val

lemma Arc.double (S : Arc G) (e : G.Adj x y) (f : G.Adj x u) (n : y ≠ u) :
    1 < (turn G x y u).card := by
  obtain ⟨z,v,w,h⟩ := S.rep
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.zero_lt_of_lt h)
  obtain ⟨l,m,ne,_⟩ := port_props ha
  obtain ⟨g,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := S.move l m ne e f n
  · exact h.trans_le (card_le_card_of_injOn (fun a => g ∘ a)
      (fun _ ha => port_map g ha) (fun _ _ _ _ he => funext fun i => g.injective (congrFun he i)))
  · rw [Missing.symmetricTurn]
    exact h.trans_le (card_le_card_of_injOn (fun a => g ∘ a)
      (fun _ ha => port_map g ha) (fun _ _ _ _ he => funext fun i => g.injective (congrFun he i)))

end Fourteen.Ports
end

section
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical

namespace Fourteen.Ports
variable {V : Type} {G : SimpleGraph V} {x y z u v w t r : V} {a b c : Ring V}
  [Fintype V] [DecidableRel G.Adj]

lemma Arc.only_two (S : Arc G) (e : G.Adj x y)
    (h : G.Adj y u) (k : G.Adj y v) (l : G.Adj y w) (hu : u ≠ x)
    (hv : v ≠ x) (hw : w ≠ x) (he : u=v ↔ w=v) : u=w := by
  by_contra hn
  exact (three S.hd e.symm h l k hu.symm hw.symm hn).elim hv (fun h =>
    h.elim (fun g => hn (g.symm.trans (he.mp g.symm).symm))
      (fun g => hn ((he.mpr g.symm).trans g)))

lemma Arc.determined (S : Arc G) (e : G.Adj x y) (f : G.Adj x u)
    (g : G.Adj y v) (k : G.Adj u w) (nv : v ≠ x) (nw : w ≠ x)
    (h : ∀ a ∈ turn G x y u, a 2=v ↔ a 12=w) : Aligned G x y u := by
  intro a ha b hb
  obtain ⟨_,_,_,aa,an,ab,am⟩ := port_props ha
  obtain ⟨_,_,_,ba,bn,bb,bm⟩ := port_props hb
  constructor
  · intro he
    apply S.only_two f ab k bb am nw bm
    rw [← h a ha,← h b hb,he]
  · intro he
    apply S.only_two e aa g ba an nv bn
    rw [h a ha,h b hb,he]

lemma Arc.realize (S : Arc G) (hN : ¬ Unique3 G)
    (e : G.Adj x y) (f : G.Adj x u) (n : y ≠ u)
    (g : G.Adj y v) (k : G.Adj u w) (nv : v ≠ x) (nw : w ≠ x)
    (hm : Maximal G x y u v) :
    ∃ a ∈ turn G x y u, a 2=v ∧ a 12=w := by
  by_contra! hn
  obtain ⟨z,hz,zx,zw⟩ := fourth S.hd f.symm k nw.symm
  have sub : (bundle G x y u v).image flip ⊆ bundle G x u y z := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨h,q⟩ := memB.mp hb
    obtain ⟨_,_,_,_,_,adj,ne⟩ := port_props h
    have hh : b 12=z :=
      ((three S.hd f.symm k hz adj nw.symm zx zw).resolve_left ne).resolve_left (hn b h q)
    exact memB.mpr ⟨port_flip h,hh⟩
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective]
    · exact hm _ _ _ _
    · intro a b he
      funext i
      simpa [flip] using congrFun he (-i))
  apply hN
  apply S.of_aligned e f n
  apply S.determined e f g hz nv zx.symm
  intro a ha
  constructor
  · intro q
    have ht : flip a ∈ bundle G x u y z := eq ▸ mem_image_of_mem flip (memB.mpr ⟨ha,q⟩)
    exact (memB.mp ht).2
  · intro q
    have ht : flip a ∈ bundle G x u y z := memB.mpr ⟨port_flip ha,q⟩
    rw [← eq] at ht
    obtain ⟨b,hb,hb'⟩ := mem_image.mp ht
    exact (show b 2=a 2 from congrFun hb' 12).symm.trans (memB.mp hb).2

lemma Arc.complete (S : Arc G) (hN : ¬ Unique3 G)
    (e : G.Adj x y) (f : G.Adj x u) (n : y ≠ u)
    (g : G.Adj y v) (k : G.Adj u w) (nv : v ≠ x) (nw : w ≠ x)
    (hm : Maximal G x y u v ∨ Maximal G x u y w) :
    ∃ a ∈ turn G x y u, a 2=v ∧ a 12=w := by
  rcases hm with t|t
  · exact S.realize hN e f n g k nv nw t
  obtain ⟨a,ha,p,q⟩ := S.realize hN f e n.symm k g nw nv t
  exact ⟨flip a,port_flip ha,q,p⟩

def LowPair (G : SimpleGraph V) (x y u : V) :=
  ∃ a ∈ turn G x y u, ¬ Maximal G x y u (a 2) ∧ ¬ Maximal G x u y (a 12)

omit [DecidableRel G.Adj] in
lemma LowPair.move (p : LowPair G x y u) (g : G ≃g G) : LowPair G (g x) (g y) (g u) := by
  obtain ⟨a,h,f,k⟩ := p
  exact ⟨_,port_map g h,fun he => f (by simpa using he.map g.symm),
    fun he => k (by simpa using he.map g.symm)⟩

omit [DecidableRel G.Adj] in
lemma LowPair.flip (p : LowPair G x y u) : LowPair G x u y := by
  obtain ⟨a,h,f,k⟩ := p
  exact ⟨_,port_flip h,k,f⟩

lemma Arc.same_low (S : Arc G) (e : G.Adj x y) (f : G.Adj x u) (n : y ≠ u)
    (g : G.Adj y v) (k : G.Adj y w) (nv : v ≠ x) (nw : w ≠ x)
    (h1 : ¬ Maximal G x y u v) (h2 : ¬ Maximal G x y u w) : v=w := by
  by_contra hn
  exact (S.either e f n.symm g k nv nw hn).elim h1 h2

lemma Arc.low_complete (S : Arc G) (hN : ¬ Unique3 G)
    (e : G.Adj x y) (f : G.Adj x u) (n : y ≠ u)
    (g : G.Adj y v) (k : G.Adj u w) (nv : v ≠ x) (nw : w ≠ x)
    (p : LowPair G z t r) :
    ∃ a ∈ turn G x y u, a 2=v ∧ a 12=w := by
  have pp : LowPair G x y u := by
    obtain ⟨a,ha,_⟩ := (show LowPair G z t r from p)
    obtain ⟨l,m,j,_⟩ := port_props ha
    obtain ⟨gg,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := S.move l m j e f n
    · exact p.move gg
    · exact (p.move gg).flip
  obtain ⟨a,ha,l,o⟩ := pp
  obtain ⟨_,_,_,ad,ne,ad',ne'⟩ := port_props ha
  by_cases hh : Maximal G x y u v ∨ Maximal G x u y w
  · exact S.complete hN e f n g k nv nw hh
  push Not at hh
  exact ⟨a,ha,S.same_low e f n ad g ne nv l hh.1,
    S.same_low f e n.symm ad' k ne' nw o hh.2⟩

end Fourteen.Ports
end

section
open SimpleGraph Function Finset
open Fin.NatCast

namespace Fourteen.Ports
open Junction
variable {V : Type} {G : SimpleGraph V} {x y z u v w t r : V} {a b c : Ring V}
  [Fintype V] [DecidableRel G.Adj]

lemma Arc.turn_le (S : Arc G) (e : G.Adj x y) (f : G.Adj x u) (n : y ≠ u)
    (h : G.Adj z v) (k : G.Adj z w) (m : v ≠ w) :
    (turn G x y u).card ≤ (turn G z v w).card := by
  obtain ⟨g,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := S.move e f n h k m
  · exact card_le_card_of_injOn (fun a => g ∘ a)
      (fun _ ha => port_map g ha) (fun _ _ _ _ he => funext fun i => g.injective (congrFun he i))
  · rw [Missing.symmetricTurn (g x) (g u) (g y)]
    exact card_le_card_of_injOn (fun a => g ∘ a)
      (fun _ ha => port_map g ha) (fun _ _ _ _ he => funext fun i => g.injective (congrFun he i))

/-- Two maxima in a single row imply that every valid entry in every
table is a maximum, since every row sum is the same. -/
lemma Arc.both (S : Arc G) (e : G.Adj x y) (f : G.Adj x u) (n : y ≠ u)
    (p : G.Adj y v) (q : G.Adj y w) (nv : v ≠ x) (nw : w ≠ x) (ne : v ≠ w)
    (mv : Maximal G x y u v) (mw : Maximal G x y u w)
    {X Y U V' : V} (a : G.Adj X Y) (b : G.Adj X U) (k : Y ≠ U)
    (d : G.Adj Y V') (l : V' ≠ X) : Maximal G X Y U V' := by
  obtain ⟨z,hz,zx,zv⟩ := fourth S.hd a.symm d l.symm
  have le := S.turn_le e f n a b k
  rw [← S.sum e p q nv nw ne,← S.sum a d hz l zx.symm zv] at le
  intro i j t r
  have h := mv i j t r
  have h' := mw X Y U z
  omega

lemma Arc.center (S : Arc G) (hN : ¬ Unique3 G)
    (e : G.Adj x y) (f : G.Adj x u) (g : G.Adj x w) (n : y ≠ u) (m : y ≠ w) (j : u ≠ w)
    (p : G.Adj y v) (nv : v ≠ x)
    (ha : a ∈ turn G x y u) (hb : b ∈ turn G x y w) (a2 : a 2=v) (b2 : b 2=v)
    (ht : G.Adj u t) (hr : G.Adj w r) (tn : t ≠ x) (rn : r ≠ x)
    (te : a 12 ≠ t) (re : b 12 ≠ r) :
    ∃ c ∈ turn G x u w, c 2=t ∧ c 12=r := by
  by_cases h : Maximal G x u w t ∨ Maximal G x w u r
  · exact S.complete hN f g j ht hr tn rn h
  push Not at h
  obtain ⟨_,_,_,_,_,aa,an⟩ := port_props ha
  obtain ⟨_,_,_,_,_,ba,bn⟩ := port_props hb
  have lowA : ¬ Maximal G x u y (a 12) := by
    intro hh
    apply h.1
    intro i h₀ k l
    rw [S.opposite f g e j.symm n (Ne.symm m) ht aa tn an te.symm]
    exact hh _ _ _ _
  have lowB : ¬ Maximal G x w y (b 12) := by
    intro hh
    apply h.2
    intro i h₀ k l
    rw [S.opposite g f e j m n.symm hr ba rn bn re.symm]
    exact hh _ _ _ _
  by_cases ma : Maximal G x y u v
  · by_cases mb : Maximal G x y w v
    · exact (h.1 (S.both e.symm p nv.symm f g n.symm m.symm j ma.rev mb.rev
        f g j ht tn)).elim
    · exact S.low_complete hN f g j ht hr tn rn (show LowPair G x y w from
        ⟨b,hb,by rwa [b2],lowB⟩)
  · exact S.low_complete hN f g j ht hr tn rn (show LowPair G x y u from
      ⟨a,ha,by rwa [a2],lowA⟩)

lemma Arc.wedge (S : Arc G) (hN : ¬ Unique3 G) (ga : Good G a)
    (gb : Good G b) (s : Spoke a b 3) : False := by
  obtain ⟨x,hx,hb0,hb12⟩ := fourth S.hd (gb.step 13) (gb.step 12).symm (gb.inj.ne (by decide))
  obtain ⟨y,hy,ha0,ha12⟩ := fourth S.hd (ga.step 13) (ga.step 12).symm (ga.inj.ne (by decide))
  have h0 : a 0=b 0 := s.common 0 (by decide)
  have h1 : a 1=b 1 := s.common 1 (by decide)
  have h2 : a 2=b 2 := s.common 2 (by decide)
  have e : G.Adj (a 0) (b 13) := by rw [h0];exact (gb.step 13).symm
  have ne : a 1 ≠ b 13 := by rw [h1];exact gb.inj.ne (by decide)
  obtain ⟨c,hc,c2,c12⟩ := S.center hN (ga.step 0) (ga.step 13).symm e
    (ga.inj.ne (by decide)) ne s.outset (ga.step 1) (ga.inj.ne (by decide))
    (mt.mpr ⟨ga,rfl,rfl,rfl⟩) (mt.mpr ⟨gb,h0.symm,h1.symm,rfl⟩)
    rfl h2.symm hy hx ha0.symm (by rw [h0];exact hb0.symm) ha12 hb12
  obtain ⟨gc,e0,e1,e13⟩ := mt.mp hc
  have u : Spoke a (flip (flip b)) 3 := by
    rwa [show flip (flip b)=b by funext i; simp [flip]]
  have v : Spoke (flip b) (flip c) 1 := by
    refine ⟨by decide,?_,fun he => hb12 (he.trans c12),?_⟩
    · intro i hi
      fin_cases i <;> try contradiction
      · exact h0.symm.trans e0.symm
      · exact e13.symm
    · exact fun he => ga.inj.ne (by decide : (1 : Fin 14) ≠ 13) (h1.trans (he.trans e1))
  have w : Spoke c (flip a) 1 := by
    refine ⟨by decide,?_,fun he => ha12 (he.symm.trans c2),?_⟩
    · intro i hi
      fin_cases i <;> try contradiction
      · exact e0
      · exact e1
    · exact fun he => gb.inj.ne (by decide : (13 : Fin 14) ≠ 1) (e13.symm.trans (he.trans h1))
  exact S.h32 (Junction.perimeter S.hg ga gb.flip gc u v w (by decide))

end Fourteen.Ports
end

section
open SimpleGraph Function Finset
open Fin.NatCast
namespace Fourteen.Ports
open Junction
variable {V : Type} {G : SimpleGraph V} {x y u : V}
  [Fintype V] [DecidableRel G.Adj]

/-- A most frequent three-edge path through any edge extends a face
both ways at both ends. Unless all three-edge paths already determine
their face, two such extensions diverge on both sides, forcing C32. -/
theorem Arc.unique (S : Arc G) : Unique3 G := by
  by_contra h
  obtain ⟨x,y,u,hxy⟩ := S.rep
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.zero_lt_of_lt hxy)
  obtain ⟨e,_,_⟩ := port_props hw
  obtain ⟨c,gc,rfl,rfl,t⟩ := S.on_edge e
  obtain ⟨r,hr,nr,er⟩ := fourth S.hd (gc.step 13) (gc.step 12).symm (gc.inj.ne (by decide))
  obtain ⟨s,hs,ns,es⟩ := fourth S.hd (gc.step 1).symm (gc.step 2) (gc.inj.ne (by decide))
  obtain ⟨a,ha,a2,a12⟩ := S.realize h (gc.step 0) (gc.step 13).symm (gc.inj.ne (by decide))
    (gc.step 1) hr (gc.inj.ne (by decide)) nr.symm t
  obtain ⟨ga,a0,a1,a13⟩ := mt.mp ha
  obtain ⟨b,hb,b2,b12⟩ := S.realize h (gc.step 0).symm (gc.step 1) (gc.inj.ne (by decide))
    (gc.step 13).symm hs (gc.inj.ne (by decide)) ns.symm t.rev
  obtain ⟨gb,b0,b1,b13⟩ := mt.mp hb
  by_cases a3 : a 3=c 3
  · by_cases b3 : b 3=c 12
    · exact S.wedge h (ga.atIndex 13) (gb.rev.atIndex 13)
        (three_spoke (ga.atIndex 13) (gb.rev.atIndex 13) (a13.trans b2.symm)
          (a0.trans b1.symm) (a1.trans b0.symm) (a2.trans b13.symm)
          (fun he => es (a3.symm.trans (he.trans b12)))
          (fun he => er (b3.symm.trans (he.symm.trans a12))))
    · exact S.wedge h (gb.rev.atIndex 13) (gc.atIndex 13)
        (three_spoke (gb.rev.atIndex 13) (gc.atIndex 13) b2 b1 b0 b13
          (fun he => es (he.symm.trans b12)) b3)
  exact S.wedge h (ga.atIndex 13) (gc.atIndex 13)
    (three_spoke (ga.atIndex 13) (gc.atIndex 13) a13 a0 a1 a2 a3
      (fun he => er (he.symm.trans a12)))

theorem arc_unique (hd : ∀ x, G.degree x = 3) (hg : Girth G)
    (arc : ArcTrans G) (h32 : ¬cycleGraph 32 ⊑ G)
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty)
    (rep : ∃ x u v, 1 < (turn G x u v).card) :
    ∀ x y z w, G.Adj x y → G.Adj y z → G.Adj z w → x ≠ z → y ≠ w →
      ∃! c : Ring V, Good G c ∧ c 0=x ∧ c 1=y ∧ c 2=z ∧ c 3=w := by
  have S : Arc G := ⟨hd,hg,arc,h32,full,rep⟩
  intro x y z w e f g n m
  have T := S.double f e.symm n.symm
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp T
  obtain ⟨ga,a0,a1,a13⟩ := mt.mp ha
  obtain ⟨gb,b0,b1,b13⟩ := mt.mp hb
  have diff : a 2 ≠ b 2 := by
    intro he
    have eq := S.unique _ _ (ga.atIndex 13) (gb.atIndex 13)
      (a13.trans b13.symm) (a0.trans b0.symm) (a1.trans b1.symm) he
    apply ne
    funext i
    simpa [atIndex] using congrFun eq (i-13)
  have existsC : ∃ c : Ring V, Good G c ∧ c 0=x ∧ c 1=y ∧ c 2=z ∧ c 3=w := by
    have hA : G.Adj z (a 2) := by rw [← a1];exact ga.step 1
    have hB : G.Adj z (b 2) := by rw [← b1];exact gb.step 1
    rcases (three hd f.symm hA hB g
        (by rw [← a0];exact ga.inj.ne (by decide))
        (by rw [← b0];exact gb.inj.ne (by decide)) diff).resolve_left m.symm with h|h
    · exact ⟨_,ga.atIndex 13,a13,a0,a1,h.symm⟩
    · exact ⟨_,gb.atIndex 13,b13,b0,b1,h.symm⟩
  obtain ⟨c,gc,h0,h1,h2,h3⟩ := existsC
  refine ⟨c,⟨gc,h0,h1,h2,h3⟩,?_⟩
  rintro d ⟨gd,e0,e1,e2,e3⟩
  exact S.unique _ _ gd gc (e0.trans h0.symm) (e1.trans h1.symm)
    (e2.trans h2.symm) (e3.trans h3.symm)

end Fourteen.Ports
end
/- Erdős 64, the case of unique extension of three-edge paths.
By @janusnode. Uses the tetradecagon adaptation of @longvvy's dodecagon
geometry. The credits for the underlying library appear below.

Take the central polygon, attach one polygon on the edge 0-1 and four
on 1-2-3, 4-5-6, 8-9-10 and 11-12-13. Only the first two attached
polygons have a shared central endpoint. They have one exterior edge
in common, since a second would give a 32-cycle. Two disjoint intervals
cannot have intersecting exterior arms at these positions. A contact
would close each of two walks of combined length at most 36. The
shortest-cycle constraint and the unique three-edge continuation force
both lengths to be at least 18. The remaining one possible point would
be isolated, which cubicity forbids. The resulting perimeter has length
14+12+4*10-2 = 64. -/
section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen.Crown
variable {V : Type} {G : SimpleGraph V}
variable {a b c : Ring V}

/-- Existence and uniqueness for faces extending a specified oriented three-edge path. -/
def Full (G : SimpleGraph V) := ∀ x y z u, G.Adj x y → G.Adj y z → G.Adj z u →
  x ≠ z → y ≠ u → ∃ c, Good G c ∧ c 0 = x ∧ c 1 = y ∧ c 2 = z ∧ c 3 = u

def Unique (G : SimpleGraph V) := ∀ a b, Good G a → Good G b →
  a 0 = b 0 → a 1 = b 1 → a 2 = b 2 → a 3 = b 3 → a = b

structure Local (G : SimpleGraph V) : Prop where
  hg : Girth G
  odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G
  uniq : Unique G
  h16 : ¬ cycleGraph 16 ⊑ G

/-- A closed nonbacktracking path of length from 14 through 17 cannot
agree with a face on its first three edges and differ on its closing edge. -/
private theorem closed (S : Local G) (ha : Good G a) {n : ℕ} {f : ℕ → V}
    (hp : Path G f n) (he : f n=f 0) (hl : 14 ≤ n) (hu : n ≤ 17)
    (h0 : f 0=a 0) (h1 : f 1=a 1) (h2 : f 2=a 2) (h3 : f 3=a 3) (hd : f (n-1)≠a 13)
    (hn : f (n-1)≠f 1) : False := by
  have : NeZero n := ⟨by omega⟩
  let c := fun i : Fin n => f i.val
  have red (k : ℕ) (hk : k ≤ n) : f (k%n) = f k := by
    rcases hk.eq_or_lt with rfl|h
    · rw [Nat.mod_self,he]
    · rw [Nat.mod_eq_of_lt h]
  have hs (i : Fin n) : G.Adj (c i) (c (i+1)) := by
    dsimp only [c]
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<n by omega),red _ (by omega)]
    exact hp.step _ i.isLt
  have ht (i : Fin n) : c i ≠ c (i+2) := by
    dsimp only [c]
    rw [Fin.val_add,show (2:Fin n).val=2 from Nat.mod_eq_of_lt (by omega : 2<n)]
    by_cases hi : i.val+2 ≤ n
    · rw [red _ hi]
      exact hp.nb _ (by omega)
    rw [show i.val+2 = 1+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 1<n),
      show i.val=n-1 by omega]
    exact hn
  have hi := shortRing S.hg c hs ht (by interval_cases n <;> decide)
  rcases (show n=14 ∨ n=15 ∨ n=16 ∨ n=17 by omega) with rfl|rfl|rfl|rfl
  · have hc : Good G c := ⟨hi,hs⟩
    have heq : c = a := S.uniq c a hc ha h0 h1 h2 h3
    exact hd (congrFun heq 13)
  · exact S.odd 7 (by decide) (makeCycle _ hi hs)
  · exact S.h16 (makeCycle _ hi hs)
  · exact S.odd 8 (by decide) (makeCycle _ hi hs)

private theorem distinct (S : Local G) (ha : Good G a) {q : ℕ → V} {n m : ℕ}
    (hq : Path G q n) (h0 : q 0=a 0) (h1 : q 1≠a 1) (h13 : q 1≠a 13)
    (hm : 3 ≤ m) (hn : 1 ≤ n) (hl : m+n ≤ 17)
    (hd : a ((m-1 : ℕ) : Fin 14) ≠ q (n-1)) : a (m : Fin 14) ≠ q n := by
  intro he
  have hp := ha.path m
  have hor : a (↑(0 : ℕ) : Fin 14) = q 0 := by simpa using h0.symm
  have hdir : a (↑(1 : ℕ) : Fin 14) ≠ q 1 := by simpa using h1.symm
  have hbig : 14 ≤ m+n := by
    by_contra! h
    exact Path.fork S.hg hp hq hor hdir (by omega) hn h he
  let f := fun k => if k ≤ m then a (k : Fin 14) else q (m+n-k)
  have left (k : ℕ) (hk : k ≤ m) : f k=a (k : Fin 14) := if_pos hk
  have right (k : ℕ) (hk : m≤k) : f k=q (m+n-k) := by
    rcases hk.eq_or_lt with rfl|hlt
    · rw [left _ le_rfl,Nat.add_sub_cancel_left]
      exact he
    · exact if_neg (not_le.mpr hlt)
  have hf : Path G f (m+n) := by
    constructor
    · intro k hk
      by_cases h : k < m
      · rw [left k h.le,left _ h]
        exact hp.step _ h
      · rw [right k (by omega),right (k+1) (by omega),
          show m+n-k=m+n-(k+1)+1 by omega]
        exact (hq.step _ (by omega)).symm
    · intro k hk
      by_cases h : k+2 ≤ m
      · rw [left k (by omega),left _ h]
        exact hp.nb _ (by omega)
      by_cases h' : m≤k
      · rw [right k h',right (k+2) (by omega),
          show m+n-k=m+n-(k+2)+2 by omega]
        exact (hq.nb _ (by omega)).symm
      rw [left k (by omega),right (k+2) (by omega),show k=m-1 by omega,
        show m+n-(m-1+2)=n-1 by omega]
      exact hd
  have eh : f (m+n)=f 0 := by
    rw [right _ (by omega),left _ (by omega),Nat.sub_self]; exact hor.symm
  have elast : f (m+n-1) = q 1 := by
    rw [right _ (by omega),show m+n-(m+n-1)=1 by omega]
  apply closed S ha hf eh hbig hl
  · exact left 0 (by omega)
  · exact left 1 (by omega)
  · exact left 2 (by omega)
  · exact left 3 (by omega)
  · rw [elast]; exact h13
  · rw [elast,left 1 (by omega)]; exact h1

theorem fork17 (S : Local G) (ha : Good G a) {q : ℕ → V} {n m : ℕ}
    (hq : Path G q n) (h0 : q 0=a 0) (h1 : q 1≠a 1) (h13 : q 1≠a 13)
    (hm : 4 ≤ m) (hn : 2 ≤ n) (hl : m+n ≤ 17) : a (m : Fin 14) ≠ q n := by
  apply distinct S ha hq h0 h1 h13 (by omega) (by omega) hl
  have cut : Path G q (n-1) :=
    ⟨fun i hi => hq.step _ (by omega),fun i hi => hq.nb _ (by omega)⟩
  apply distinct S ha cut h0 h1 h13 (by omega) (by omega) (by omega)
  have prev : Path G q (n-1-1) :=
    ⟨fun i hi => hq.step _ (by omega),fun i hi => hq.nb _ (by omega)⟩
  by_cases h : n=2
  · rw [h]
    intro hh
    apply (ha.path (m-1-1)).ne S.hg (by omega) (by omega)
    simpa using (hh.trans h0).symm
  exact Path.fork S.hg (ha.path (m-1-1)) prev (by simpa using h0.symm)
    (by simpa using h1.symm) (by omega) (by omega) (by omega)


end Fourteen.Crown
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen.Crown
variable {V : Type} {G : SimpleGraph V}
variable {a b c : Ring V}
/-- An oriented exit from a central polygon c. Position j is the
neighbor of the starting point i on the part shared with c. -/
structure Exit (G : SimpleGraph V) (c : Ring V) (i j : Fin 14) (a : Ring V) : Prop where
  good : Good G a
  base : a 0 = c i
  prev : a 13 = c j
  off : a 1 ∉ Set.range c

/-- Walk first along the central polygon, then along the second exit.
The latter begins with an exterior edge. -/
lemma extend {d n : ℕ} (gc : Good G c) (gb : Good G b) (hd : 0 < d)
    (eq : c (d : Fin 14) = b 0) (off : b 1 ∉ Set.range c) :
    ∃ q, Path G q (d+n) ∧ q 0 = c 0 ∧ q 1 = c 1 ∧ q (d+n) = b (n : Fin 14) := by
  let q := fun i : ℕ => if i < d then c (i : Fin 14) else b ((i-d : ℕ) : Fin 14)
  have left (i : ℕ) (hi : i ≤ d) : q i = c (i : Fin 14) := by
    rcases hi.eq_or_lt with rfl|h
    · simp [q,eq]
    · simp [q,h]
  have right (i : ℕ) (hi : d ≤ i) : q i = b ((i-d : ℕ) : Fin 14) := by simp [q,not_lt.mpr hi]
  refine ⟨q,⟨?_,?_⟩,by simpa using left 0 (by omega),by simpa using left 1 hd,?_⟩
  · intro i hi
    by_cases lt : i < d
    · rw [left i lt.le,left (i+1) lt]
      exact (gc.path d).step _ lt
    rw [right i (by omega),right (i+1) (by omega),show i+1-d=i-d+1 by omega]
    exact (gb.path n).step _ (by omega)
  · intro i hi
    by_cases lt : i+2 ≤ d
    · rw [left i (by omega),left _ lt]
      exact (gc.path d).nb _ lt
    by_cases le : d ≤ i
    · rw [right i le,right _ (by omega),show i+2-d=i-d+2 by omega]
      exact (gb.path n).nb _ (by omega)
    rw [left i (by omega),right _ (by omega),show i+2-d=1 by omega,Nat.cast_one]
    exact fun e => off ⟨_,e⟩
  · rw [right _ (by omega),Nat.add_sub_cancel_left]

variable {i j k l : Fin 14} {m n : ℕ}
lemma along (S : Local G) (A : Exit G c i j a) (B : Exit G c k l b)
    (hm : 0 < m) (hn : 0 < n) (same : a (m : Fin 14) = b (n : Fin 14))
    (z : Ring V) (gz : Good G z) (sub : Set.range z ⊆ Set.range c)
    {d : ℕ} (pos : 0 < d) (h0 : z 0 = c i) (he : z (d : Fin 14) = c k) :
    14 ≤ m+n+d ∧ (4 ≤ m → c j ≠ z 1 → 18 ≤ m+n+d) := by
  obtain ⟨q,hq,q0,q1,qe⟩ := extend (n:=n) gz B.good pos (he.trans B.base.symm) (fun hx => B.off (sub hx))
  have q0' : q 0 = a 0 := q0.trans (h0.trans A.base.symm)
  have h1 : q 1 ≠ a 1 := fun h => A.off (sub ⟨1,q1.symm.trans h⟩)
  constructor
  · by_contra! lt
    have hx := Path.fork S.hg (A.good.path m) hq (by simpa using q0'.symm)
      (by simpa using h1.symm) hm (by omega) (by omega)
    exact hx (same.trans qe.symm)
  · intro h4 diff
    by_contra! lt
    exact fork17 S A.good hq q0' h1 (by rw [q1,A.prev];exact diff.symm)
      h4 (by omega) (by omega) (same.trans qe.symm)

lemma cw (S : Local G) (gc : Good G c) (A : Exit G c i j a) (B : Exit G c k l b)
    (hm : 0 < m) (hn : 0 < n) (same : a (m : Fin 14) = b (n : Fin 14))
    {d : ℕ} (pos : 0 < d) (e : i + (d : Fin 14) = k) :
    14 ≤ m+n+d ∧ (4 ≤ m → j ≠ i+1 → 18 ≤ m+n+d) := by
  obtain ⟨h,t⟩ := along S A B hm hn same (rot c i) (gc.rot i)
    (by rintro _ ⟨r,rfl⟩;exact ⟨_,rfl⟩) pos (by simp [rot]) (by simp [rot,e])
  exact ⟨h,fun z hj => t z (gc.inj.ne hj)⟩

lemma ccw (S : Local G) (gc : Good G c) (A : Exit G c i j a) (B : Exit G c k l b)
    (hm : 0 < m) (hn : 0 < n) (same : a (m : Fin 14) = b (n : Fin 14))
    {d : ℕ} (pos : 0 < d) (e : i - (d : Fin 14) = k) :
    14 ≤ m+n+d ∧ (4 ≤ m → j ≠ i-1 → 18 ≤ m+n+d) := by
  obtain ⟨h,t⟩ := along S A B hm hn same (flip (rot c i)) (gc.rot i).flip
    (by rintro _ ⟨r,rfl⟩;exact ⟨_,rfl⟩) pos (by simp [flip,rot])
      (by simp [flip,rot,← sub_eq_add_neg,e])
  exact ⟨h,fun z hj => t z (gc.inj.ne (by rwa [← sub_eq_add_neg]))⟩

lemma gap (S : Local G) (gc : Good G c) (A : Exit G c i j a) (B : Exit G c k l b)
    (hm : 0 < m) (hn : 0 < n) (same : a (m : Fin 14) = b (n : Fin 14))
    {d : ℕ} (pos : 0 < d) (sm : d < 14) (e : i + (d : Fin 14) = k)
    (x : j ≠ i+1) (y : l ≠ k-1) :
    18 ≤ m+n+d := by
  obtain ⟨h,h'⟩ := cw S gc A B hm hn same pos e
  by_cases big : 4 ≤ m
  · exact h' big x
  have e' : k - (d : Fin 14) = i := by rw [← e,add_sub_cancel_right]
  have high := (ccw S gc B A hn hm same.symm pos e').2
  by_cases hi : 4 ≤ n
  · have := high hi y
    omega
  have e'' : i - ((14-d : ℕ) : Fin 14) = k := by
    rw [(by decide : ∀ x : Fin 14, ((14-x.val : ℕ) : Fin 14) = -(x.val : Fin 14)) ⟨d,sm⟩,
      sub_neg_eq_add]
    exact e
  have := (ccw S gc A B hm hn same (by omega) e'').1
  omega
end Fourteen.Crown
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen.Crown
variable {V : Type} {G : SimpleGraph V}
variable {a b c : Ring V}
open Junction
variable {i j : Fin 14} {t u : ℕ}

/-- A spoke fixed by a central position and one or two shared edges. -/
structure Wing (G : SimpleGraph V) (c : Ring V) (i : Fin 14) (t : ℕ) (a : Ring V) : Prop where
  good : Good G a
  short : t ≤ 2
  meet : Spoke a (rot c i) t

lemma Wing.away (A : Wing G c i t a) (gc : Good G c) (hg : Girth G) :
    Disjoint (outside a t) (Set.range c) := by
  refine Disjoint.mono_right ?_ (A.meet.exclusive A.good (gc.rot i) hg)
  rintro _ ⟨v,rfl⟩
  exact ⟨v-i,by simp [rot]⟩

lemma Wing.exits (A : Wing G c i t a) (gc : Good G c) (hg : Girth G) :
    Exit G c (i+t) (i+t-1) (rot a t) ∧ Exit G c i (i+1) (flip a) := by
  have dis := Set.disjoint_left.mp (A.away gc hg)
  have pos := A.meet.len.1
  have bound := A.short
  constructor
  · refine ⟨A.good.rot _,?_,?_,?_⟩
    · simpa [rot] using A.meet.common t (by rw [Fin.val_natCast];exact Nat.mod_le _ _)
    · have cast : (t : Fin 14)+13 = (t : Fin 14)-1 := by interval_cases t <;> decide
      have low : ((t : Fin 14)+13).val ≤ t := by interval_cases t <;> decide
      simpa only [rot,add_sub_assoc,cast] using A.meet.common _ low
    · exact dis ⟨(t : Fin 14)+1,by interval_cases t <;> decide,rfl⟩
  · refine ⟨A.good.flip,?_,?_,?_⟩
    · simpa [flip,rot] using A.meet.common 0 (by simp)
    · exact A.meet.common 1 pos
    · exact dis ⟨13,by omega,rfl⟩

lemma Wing.hit {p : Fin 14} (_A : Wing G c i t a) (h : t < p.val) :
    rot a t ((p.val-t : ℕ) : Fin 14) = a p ∧ flip a ((14-p.val : ℕ) : Fin 14) = a p := by
  have h₁ : (t : Fin 14) + ((p.val-t : ℕ) : Fin 14) = p := by
    rw [← Nat.cast_add,Nat.add_sub_of_le h.le,Fin.cast_val_eq_self]
  have h₂ : -((14-p.val : ℕ) : Fin 14)=p := (by decide :
    ∀ k : Fin 14, -((14-k.val : ℕ) : Fin 14)=k) p
  simp only [h₁,h₂,rot,flip,and_self]

lemma profile (t u d e x y : ℕ) (ht : 1 ≤ t ∧ t ≤ 2) (_hu : 1 ≤ u ∧ u ≤ 2)
    (sm : d ≤ 4 ∨ t + u = 4) (sum : d+e+t+u=14) (size : 3 ≤ t+u)
    (x' : x+t < 14) (y' : y+u < 14)
    (lo : 18 ≤ x+y+d) (hi : 18 ≤ (14-t-x)+(14-u-y)+e)
    (one : 14 ≤ x+(14-u-y)+(d+u) ∧ (4 ≤ x → 18 ≤ x+(14-u-y)+(d+u)))
    (two : 14 ≤ y+(14-t-x)+(d+t) ∧ (4 ≤ y → 18 ≤ y+(14-t-x)+(d+t))) :
    x=7 ∧ y=7 := by
  have total : t+u=3 := by omega
  have small : d ≤ 4 := by omega
  have lx : 4 ≤ x := by omega
  have ly : 4 ≤ y := by omega
  have := one.2 lx
  have := two.2 ly
  omega

structure Slot (i j : Fin 14) (t u d e : ℕ) : Prop where
  orient : i + (t : Fin 14) + (d : Fin 14) = j
  other : j + (u : Fin 14) + (e : Fin 14) = i
  ds : 0 < d
  es : 0 < e
  small : d ≤ 4 ∨ t+u=4
  sum : d+e+t+u=14
  size : 3 ≤ t+u

lemma contact (S : Local G) (gc : Good G c) (A : Wing G c i t a) (B : Wing G c j u b)
    {d e : ℕ} (place : Slot i j t u d e)
    {p q : Fin 14} (hp : t < p.val) (hq : u < q.val) (he : a p = b q) :
    p.val-t=7 ∧ 14-q.val=7 := by
  have sum := place.sum
  have lower := place.size
  obtain ⟨X,X'⟩ := A.exits gc S.hg
  obtain ⟨Y',Y⟩ := B.exits gc S.hg
  obtain ⟨xp,xp'⟩ := A.hit hp
  obtain ⟨yq',yq⟩ := B.hit hq
  have h := place.orient
  have ne (s : Fin 14) : s-1 ≠ s+1 := (by decide : ∀ s : Fin 14, s-1 ≠ s+1) s
  have lo := gap S gc X Y (by omega) (by omega) (xp.trans (he.trans yq.symm))
    place.ds (by omega) h (ne _) (ne _).symm
  have hi := gap S gc Y' X' (by omega) (by omega) (yq'.trans (he.symm.trans xp'.symm))
    place.es (by omega) place.other (ne _) (ne _).symm
  have one := cw S gc X Y' (by omega) (by omega) (xp.trans (he.trans yq'.symm))
    (show 0 < d+u by have := place.ds;omega) (by rw [Nat.cast_add,← add_assoc,h])
  have two := ccw S gc Y X' (by omega) (by omega) (yq.trans (he.symm.trans xp'.symm))
    (show 0 < d+t by have := place.ds;omega) (by rw [← h,Nat.cast_add,← sub_sub,add_sub_cancel_right,add_sub_cancel_right])
  apply profile t u d e _ _ ⟨A.meet.len.1,A.short⟩ ⟨B.meet.len.1,B.short⟩
    place.small sum place.size (by omega) (by omega) lo
  · omega
  · rw [show 14-u-(14-q.val)=q.val-u by omega]
    exact ⟨one.1,fun h => one.2 h (ne _)⟩
  · rw [show 14-t-(p.val-t)=14-p.val by omega]
    exact ⟨two.1,fun h => two.2 h (ne _).symm⟩

lemma disjoint [Fintype V] [DecidableRel G.Adj] (hd : ∀ v, G.degree v = 3)
    (S : Local G) (gc : Good G c) (A : Wing G c i t a) (B : Wing G c j u b)
    {d e : ℕ} (place : Slot i j t u d e) : Disjoint (outside a t) (outside b u) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  obtain ⟨x,y⟩ := contact S gc A B place hp hq he.symm
  have ua := A.short
  have ub := B.short
  have ea := (A.good.step (p-1)).symm
  have eb := (B.good.step (q-1)).symm
  rw [sub_add_cancel] at ea eb
  rw [he] at eb
  have eb' := B.good.step q
  rw [he] at eb'
  have ne (s : Fin 14) : s-1 ≠ s+1 := (by decide : ∀ s : Fin 14, s-1 ≠ s+1) s
  have out (k : Fin 14) (hk : u < k.val) (h : a (p-1) = b k) : False := by
    have prev : (p-1).val=p.val-1 := (by decide :
      ∀ p : Fin 14, 0 < p.val → (p-1).val=p.val-1) p (by omega)
    have := (contact S gc A B place (by omega) hk h).1
    omega
  have k1 : u < (q-1).val := by rw [show q=7 by omega];omega
  have k2 : u < (q+1).val := by rw [show q=7 by omega];omega
  rcases three hd ea eb eb' (A.good.step p) (out _ k1) (out _ k2) (B.good.inj.ne (ne q)) with h|h|h
  · exact A.good.inj.ne (ne p) h.symm
  · have := (contact S gc A B place (p:=p+1) (by rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)]; omega) k1 h).1
    rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)] at this
    omega
  · have := (contact S gc A B place (p:=p+1) (by rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)]; omega) k2 h).1
    rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)] at this
    omega

end Fourteen.Crown
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen.Crown
variable {V : Type} {G : SimpleGraph V}
variable {a b c : Ring V}
open Junction

lemma fix {a b : Ring V} (S : Local G) (ga : Good G a) (gb : Good G b)
    (p : a 0=b 0) (q : a 1=b 1) (r : a 2=b 2) (h : a 13 ≠ b 13) : Spoke a b 2 := by
  refine ⟨by decide,?_,?_,h⟩
  · intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> assumption
  · intro e
    exact h (congrFun (S.uniq _ _ ga gb p q r e) 13)

lemma double (S : Local G) (full : Full G) (gc : Good G c) (i : Fin 14) (w : V)
    (e : G.Adj (c i) w) (hn : c (i+1) ≠ w) (hp : c (i+13) ≠ w) :
    ∃ b, Wing G c i 2 b ∧ b 13=w := by
  obtain ⟨d,gd,d0,d1,d2,d3⟩ := full w (c i) (c (i+1)) (c (i+2)) e.symm
    (gc.step i) ((gc.rot i).step 1) hn.symm (gc.inj.ne (by simp))
  have h₀ : shift d 0 = rot c i 0 := by simpa [shift,rot] using d1
  have h₁ : shift d 1 = rot c i 1 := d2
  have h₂ : shift d 2 = rot c i 2 := d3
  have diff : shift d 13 ≠ rot c i 13 := fun z => hp (z.symm.trans d0)
  exact ⟨shift d,⟨gd.shift,le_rfl,fix S gd.shift (gc.rot i) h₀ h₁ h₂ diff⟩,d0⟩

variable [Fintype V] [DecidableRel G.Adj]
lemma external (hd : ∀ v, G.degree v=3) (gc : Good G c) (i : Fin 14) :
    ∃ w, G.Adj (c i) w ∧ c (i+1) ≠ w ∧ c (i+13) ≠ w := by
  have h := gc.step (i+13)
  rw [add_assoc,show (13 : Fin 14)+1=0 by decide,add_zero] at h
  exact fourth hd (gc.step i) h.symm (gc.inj.ne (by simp))

lemma choose (hd : ∀ v, G.degree v=3) (S : Local G) (full : Full G)
    (gc : Good G c) (i : Fin 14) : ∃ b, Wing G c i 2 b := by
  obtain ⟨w,e,h₁,h₂⟩ := external hd gc i
  obtain ⟨b,hb,_⟩ := double S full gc i w e h₁ h₂
  exact ⟨b,hb⟩

lemma pair (hd : ∀ v, G.degree v=3) (S : Local G) (full : Full G) (gc : Good G c)
    (h32 : ¬ cycleGraph 32 ⊑ G) : ∃ a b, Wing G c 0 1 a ∧ Wing G c 1 2 b ∧
      a 2=b 13 ∧ Disjoint (outside a 1) (outside b 2 \ {b 13}) := by
  obtain ⟨x,hx,h1,h13⟩ := external hd gc 0
  obtain ⟨y,hy,h2,h0⟩ := external hd gc 1
  obtain ⟨d,gd,d0,d1,d2,d3⟩ := full x (c 0) (c 1) y hx.symm (gc.step 0) hy h1.symm h0
  let a := shift d
  have ga : Good G a := gd.shift
  have a0 : a 0 = c 0 := d1
  have a1 : a 1 = c 1 := d2
  have a2 : a 2 = y := d3
  have a13 : a 13 = x := d0
  have ha : Wing G c 0 1 a := by
    refine ⟨ga,by decide,⟨by decide,?_,fun z => h2 (z.symm.trans a2),fun z => h13 (z.symm.trans a13)⟩⟩
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact a0
    · exact a1
  obtain ⟨b,hb,by'⟩ := double S full gc 1 y hy h2 h0
  have gb := hb.good
  have b0 : b 0 = c 1 := hb.meet.common 0 (by decide)
  have b1 : b 1 = c 2 := hb.meet.common 1 (by decide)
  have b2 : b 2 = c 3 := hb.meet.common 2 (by decide)
  have ab : a 2=b 13 := a2.trans by'.symm
  have outset : flip b 13 ≠ rot a 1 13 :=
    fun z => gc.inj.ne (by decide : (2:Fin 14) ≠ 0) (b1.symm.trans (z.trans a0))
  have cut : b 12 ≠ a 3 := by
    intro sam
    apply h32
    have wa : Spoke (rot c 1) (flip (flip b)) 2 := by
      have same : flip (flip b) = b := by ext i; simp [flip]
      rw [same]
      exact fix S (gc.rot 1) gb b0.symm b1.symm b2.symm (fun z => h0 (z.trans by'))
    have wb : Spoke (flip b) (flip (flip (rot a 1))) 2 := by
      have same : flip (flip (rot a 1)) = rot a 1 := by ext i; simp [flip]
      rw [same]
      exact fix S gb.flip (ga.rot 1) (b0.trans a1.symm) ab.symm sam outset
    have wc : Spoke (flip (rot a 1)) (flip (rot c 1)) 1 := by
      refine ⟨by decide,?_,fun z => h13 (z.symm.trans a13),fun z => h2 (z.symm.trans a2)⟩
      intro i hi
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · exact a1
      · exact a0
    exact Junction.perimeter S.hg (gc.rot 1) gb.flip (ga.rot 1).flip wa wb wc (by decide)
  refine ⟨a,b,ha,hb,ab,?_⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,hi,rfl⟩ ⟨⟨j,hj,eq⟩,ne⟩
  have select := gb.flip.separate (ga.rot 1) S.hg (show flip b 0=rot a 1 0 from b0.trans a1.symm)
    ab.symm cut outset (-j) (i-1) (by simpa [flip,rot] using eq)
  rcases select with h|h
  · have := (by decide : ∀ j : Fin 14, -j=0 → j=0) j h; omega
  · have eqq : j=13 := (by decide : ∀ j : Fin 14, -j=1 → j=13) j h
    exact ne (show a i=b 13 from eq.symm.trans (congrArg b eqq))

end Fourteen.Crown
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Fourteen.Crown
variable {V : Type} {G : SimpleGraph V}
variable {a b c : Ring V}

open Junction
abbrev Mark := Fin 6 × Fin 14
def ring : Fin 64 → Mark := ![
  (0,0), (1,13), (1,12), (1,11), (1,10), (1,9), (1,8), (1,7),
  (1,6), (1,5), (1,4), (1,3), (1,2), (2,12), (2,11), (2,10),
  (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3), (0,3),
  (0,4), (3,13), (3,12), (3,11), (3,10), (3,9), (3,8), (3,7),
  (3,6), (3,5), (3,4), (3,3), (0,6), (0,7), (0,8), (4,13),
  (4,12), (4,11), (4,10), (4,9), (4,8), (4,7), (4,6), (4,5),
  (4,4), (4,3), (0,10), (0,11), (5,13), (5,12), (5,11), (5,10),
  (5,9), (5,8), (5,7), (5,6), (5,5), (5,4), (5,3), (0,13)]

def valid (p : Mark) : Prop :=
  p.1=0 ∨ (p.1=1 ∧ 1<p.2.val) ∨ (2<p.2.val ∧ (p.1≠2 ∨ p.2.val<13))

def move (p q : Mark) : Prop :=
  (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2)) ∨
  (p=(0,0) ∧ q=(1,13)) ∨
  (p=(1,2) ∧ q=(2,12)) ∨
  (p=(2,3) ∧ q=(0,3)) ∨
  (p=(0,4) ∧ q=(3,13)) ∨
  (p=(3,3) ∧ q=(0,6)) ∨
  (p=(0,8) ∧ q=(4,13)) ∨
  (p=(4,3) ∧ q=(0,10)) ∨
  (p=(0,11) ∧ q=(5,13)) ∨
  (p=(5,3) ∧ q=(0,13))

set_option maxHeartbeats 2000000 in
theorem checked : ∀ i, valid (ring i) ∧ move (ring i) (ring (i+1)) ∧
    ∀ j, ring i = ring j → i=j := by
  unfold valid move
  decide +kernel

structure Picture (G : SimpleGraph V) (r : Fin 6 → Ring V) : Prop where
  good : ∀ i, Good G (r i)
  right : r 1 2 = r 2 13
  start : r 1 0 = r 0 0
  in3 : r 2 2 = r 0 3
  out4 : r 3 0 = r 0 4
  in6 : r 3 2 = r 0 6
  out8 : r 4 0 = r 0 8
  in10 : r 4 2 = r 0 10
  out11 : r 5 0 = r 0 11
  in13 : r 5 2 = r 0 13

def point (r : Fin 6 → Ring V) (p : Mark) := r p.1 p.2

theorem Picture.step {r : Fin 6 → Ring V} (R : Picture G r) (p q : Mark) (h : move p q) :
    G.Adj (point r p) (point r q) := by
  rcases h with ⟨h,h'|h'⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · unfold point; rw [← h,← h']; exact (R.good _).step _
  · unfold point; rw [h,← h']; exact ((R.good _).step _).symm
  · change G.Adj (r 0 0) (r 1 13)
    rw [← R.start];exact ((R.good 1).step 13).symm
  · change G.Adj (r 1 2) (r 2 12)
    rw [R.right];exact ((R.good 2).step 12).symm
  · change G.Adj (r 2 3) (r 0 3)
    rw [← R.in3];exact ((R.good 2).step 2).symm
  · change G.Adj (r 0 4) (r 3 13)
    rw [← R.out4];exact ((R.good 3).step 13).symm
  · change G.Adj (r 3 3) (r 0 6)
    rw [← R.in6];exact ((R.good 3).step 2).symm
  · change G.Adj (r 0 8) (r 4 13)
    rw [← R.out8];exact ((R.good 4).step 13).symm
  · change G.Adj (r 4 3) (r 0 10)
    rw [← R.in10];exact ((R.good 4).step 2).symm
  · change G.Adj (r 0 11) (r 5 13)
    rw [← R.out11];exact ((R.good 5).step 13).symm
  · change G.Adj (r 5 3) (r 0 13)
    rw [← R.in13];exact ((R.good 5).step 2).symm

def zone (r : Fin 6 → Ring V) (i : Fin 6) : Set V :=
  if i=0 then Set.range (r 0) else if i=1 then outside (r 1) 1
  else if i=2 then outside (r 2) 2 \ {r 2 13} else outside (r i) 2

theorem Picture.inside {r : Fin 6 → Ring V} (R : Picture G r) {p : Mark} (h : valid p) :
    point r p ∈ zone r p.1 := by
  unfold zone point
  split
  · rename_i e; rw [e];exact ⟨_,rfl⟩
  split
  · rename_i e
    rw [e]
    unfold valid at h
    exact ⟨_,by omega,rfl⟩
  split
  · rename_i e
    unfold valid at h
    rw [e]
    exact ⟨⟨_,by omega,rfl⟩,(R.good _).inj.ne (by omega)⟩
  · unfold valid at h
    exact ⟨_,by omega,rfl⟩

theorem circuit (r : Fin 6 → Ring V) (R : Picture G r)
    (sep : ∀ i j, i<j → Disjoint (zone r i) (zone r j)) :
    cycleGraph 64 ⊑ G := by
  apply makeCycle (fun i => point r (ring i))
  · intro i j eq
    have x := R.inside (checked i).1
    have y := R.inside (checked j).1
    change point r (ring i) = point r (ring j) at eq
    rcases lt_trichotomy (ring i).1 (ring j).1 with h|h|h
    · exact (Set.disjoint_left.mp (sep _ _ h) x (eq.symm ▸ y)).elim
    · apply (checked i).2.2 j
      apply Prod.ext h
      unfold point at eq
      rw [h] at eq
      exact (R.good _).inj eq
    · exact (Set.disjoint_left.mp (sep _ _ h) y (eq ▸ x)).elim
  · exact fun i => R.step _ _ (checked i).2.1

variable [Fintype V] [DecidableRel G.Adj]

set_option maxHeartbeats 1600000 in
theorem crown (hd : ∀ x, G.degree x = 3) (S : Local G) (full : Full G)
    (gc : Good G c) (h32 : ¬ cycleGraph 32 ⊑ G) : cycleGraph 64 ⊑ G := by
  obtain ⟨a,b,ha,hb,ab,ds⟩ := pair hd S full gc h32
  obtain ⟨d,hd'⟩ := choose hd S full gc 4
  obtain ⟨e,he⟩ := choose hd S full gc 8
  obtain ⟨f,hf⟩ := choose hd S full gc 11
  let r : Fin 6 → Ring V := ![c,a,b,d,e,f]
  have pic : Picture G r := by
    refine ⟨?_,ab,ha.meet.common 0 (by decide),hb.meet.common 2 (by decide),
      hd'.meet.common 0 (by decide),hd'.meet.common 2 (by decide),he.meet.common 0 (by decide),
      he.meet.common 2 (by decide),hf.meet.common 0 (by decide),hf.meet.common 2 (by decide)⟩
    intro i
    fin_cases i
    · exact gc
    · exact ha.good
    · exact hb.good
    · exact hd'.good
    · exact he.good
    · exact hf.good
  apply circuit r pic
  intro i j lt
  fin_cases i <;> fin_cases j <;> try (exfalso; revert lt; decide)
  · exact (ha.away gc S.hg).symm
  · exact Disjoint.mono_right Set.sdiff_subset (hb.away gc S.hg).symm
  · exact (hd'.away gc S.hg).symm
  · exact (he.away gc S.hg).symm
  · exact (hf.away gc S.hg).symm
  · exact ds
  · exact (disjoint hd S gc ha hd' (d:=3) (e:=8) (by constructor <;> decide))
  · exact (disjoint hd S gc he ha (d:=4) (e:=7) (by constructor <;> decide)).symm
  · exact (disjoint hd S gc hf ha (d:=1) (e:=10) (by constructor <;> decide)).symm
  · exact Disjoint.mono_left Set.sdiff_subset (disjoint hd S gc hb hd' (d:=1) (e:=9) (by constructor <;> decide))
  · exact Disjoint.mono_left Set.sdiff_subset (disjoint hd S gc hb he (d:=5) (e:=5) (by constructor <;> decide))
  · exact Disjoint.mono_left Set.sdiff_subset (disjoint hd S gc hb hf (d:=8) (e:=2) (by constructor <;> decide))
  · exact (disjoint hd S gc hd' he (d:=2) (e:=8) (by constructor <;> decide))
  · exact (disjoint hd S gc hd' hf (d:=5) (e:=5) (by constructor <;> decide))
  · exact (disjoint hd S gc he hf (d:=1) (e:=9) (by constructor <;> decide))

end Fourteen.Crown
end

section
open SimpleGraph
namespace Fourteen.Crown
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- A cubic graph of girth fourteen without odd cycles has a cycle of
length 16, 32 or 64 if every three-edge path extends to exactly one face.
This statement does not require transitivity. -/
theorem short_or_crown (hd : ∀ v, G.degree v=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    {c : Ring V} (gc : Good G c)
    (extend : ∀ x y z w, G.Adj x y → G.Adj y z → G.Adj z w → x ≠ z → y ≠ w →
      ∃! a : Ring V, Good G a ∧ a 0=x ∧ a 1=y ∧ a 2=z ∧ a 3=w) :
    cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G := by
  by_cases h16 : cycleGraph 16 ⊑ G
  · exact Or.inl h16
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact Or.inr (Or.inl h32)
  have full : Full G := fun x y z w e f h p q => (extend x y z w e f h p q).exists
  have single : Unique G := by
    intro a b ha hb h₀ h₁ h₂ h₃
    apply (extend (b 0) (b 1) (b 2) (b 3) (hb.step 0) (hb.step 1) (hb.step 2)
      (hb.inj.ne (by decide)) (hb.inj.ne (by decide))).unique
    · exact ⟨ha,h₀,h₁,h₂,h₃⟩
    · exact ⟨hb,rfl,rfl,rfl,rfl⟩
  exact .inr (.inr (crown hd ⟨hg,odd,single,h16⟩ full gc h32))
end Fourteen.Crown
end
section
/- Adapted from the girth-twelve propagation theorem by @janusnode, round 11. -/
open SimpleGraph Finset
open Fin.NatCast
namespace Fourteen.Closure
variable {V : Type} {G : SimpleGraph V}

lemma goodCopy (C : (cycleGraph 14).Copy G) : Good G C :=
  ⟨C.injective,fun i => C.toHom.map_rel'
    ((by decide : ∀ i : Fin 14, (cycleGraph 14).Adj i (i+1)) i)⟩

/-- The edges incident to a vertex on a 14-cycle are used in both
directions. Here the directions are based at the given vertex. -/
lemma along [Fintype V] (C : (cycleGraph 14).Copy G) (i : Fin 14) :
    (side G (C i) (C (i + 1))).Nonempty ∧
    (side G (C i) (C (i + 13))).Nonempty := by
  let a := fun j : Fin 14 => C (j + i)
  have ha : Good G a := by
    refine ⟨C.injective.comp (add_left_injective i), fun j => ?_⟩
    simpa only [a, add_right_comm j 1 i] using (goodCopy C).step (j + i)
  constructor
  · exact ⟨a, ms.mpr ⟨ha, by simp [a], by simp [a, add_comm]⟩⟩
  · refine ⟨Fourteen.flip a, ms.mpr ⟨ha.flip, ?_, ?_⟩⟩
    · simp [Fourteen.flip, a]
    · change C (13 + i) = C (i + 13)
      rw [add_comm]

variable [Fintype V] [DecidableRel G.Adj]

/-- At a vertex with an unused edge, any used edge must stay on
the specified 14-cycle. -/
lemma stay (hd : ∀ v, G.degree v = 3)
    (miss : ∀ x, ∃ y, G.Adj x y ∧ ¬ (side G x y).Nonempty)
    (C : (cycleGraph 14).Copy G) {x z : V} (hx : x ∈ Set.range C)
    (hz : G.Adj x z) (used : (side G x z).Nonempty) : z ∈ Set.range C := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨y,hy,hny⟩ := miss (C i)
  obtain ⟨hp,hm⟩ := along C i
  have ep := (goodCopy C).step i
  have em : G.Adj (C i) (C (i+13)) := by
    have e := (goodCopy C).step (i+13)
    rw [show i+13+1 = i from (by decide : ∀ j : Fin 14, j+13+1=j) i] at e
    exact e.symm
  have hdiff : C (i+1) ≠ C (i+13) :=
    C.injective.ne ((by decide : ∀ j : Fin 14, j+1 ≠ j+13) i)
  have hpy : C (i+1) ≠ y := fun e => hny (e ▸ hp)
  have hmy : C (i+13) ≠ y := fun e => hny (e ▸ hm)
  rcases three hd ep em hy hz hdiff hpy hmy with h|h|h
  · exact ⟨_,h.symm⟩
  · exact ⟨_,h.symm⟩
  · exact (hny (h ▸ used)).elim

/-- Once a 14-cycle touches a second one, it cannot leave it. -/
lemma propagate (hd : ∀ v, G.degree v = 3)
    (miss : ∀ x, ∃ y, G.Adj x y ∧ ¬ (side G x y).Nonempty)
    (C D : (cycleGraph 14).Copy G) (v : V)
    (hv : v ∈ Set.range C) (hw : v ∈ Set.range D) :
    Set.range C ⊆ Set.range D := by
  obtain ⟨i,rfl⟩ := hv
  have travel (n : ℕ) : C (i + (n : Fin 14)) ∈ Set.range D := by
    induction n with
    | zero => simpa using hw
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact stay hd miss D ih ((goodCopy C).step _) (along C _).1
  rintro _ ⟨j,rfl⟩
  simpa using travel (j-i).val

/-- A missed directed edge propagates by symmetry, forcing a partition
by 14-cycle supports. This step needs neither a girth nor a parity bound. -/
lemma unique_of_missed (hd : ∀ v, G.degree v = 3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (h : ¬ ∀ x y, G.Adj x y → (side G x y).Nonempty) : ∀ (C D : (cycleGraph 14).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D := by
  obtain ⟨x,hx⟩ := not_forall.mp h
  obtain ⟨y,hy⟩ := not_forall.mp hx
  obtain ⟨he,hno⟩ := Classical.not_imp.mp hy
  have miss (z : V) : ∃ w, G.Adj z w ∧ ¬ (side G z w).Nonempty := by
    obtain ⟨g,rfl⟩ := ht x z
    refine ⟨g y, g.map_rel_iff.mpr he, fun hh => hno ?_⟩
    have le := Missing.side_le_of_map (x := g x) (y := g y) g.symm
    simpa using card_pos.mp ((card_pos.mpr hh).trans_le le)
  intro C D v hv hw
  exact Set.Subset.antisymm (propagate hd miss C D v hv hw) (propagate hd miss D C v hw hv)


/-- It remains to treat full coverage with at least one repeated turn. -/
theorem close (hd : ∀ x, G.degree x=3) (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hg : Girth G) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (C : (cycleGraph 14).Copy G)
    (simple : (∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty) →
      ∀ x u v, (turn G x u v).card ≤ 1) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty
  · exact Fourteen.dyadic hd hg odd full (simple full) C
  by_cases used : ∀ x y, G.Adj x y → (side G x y).Nonempty
  · exact Fourteen.missing_turn_dyadic hd ht hg odd used full
  have cover (v : V) : ∃ D : (cycleGraph 14).Copy G, D 0 = v := by
    obtain ⟨g,hg⟩ := ht (C 0) v
    exact ⟨g.toCopy.comp C,hg⟩
  refine PolygonFactor.tiled (C 0) (fun v => (hd v).ge) ⟨Set.univ,?_,?_⟩ hg odd
  · intro v
    obtain ⟨D,hD⟩ := cover v
    exact ⟨D,Set.mem_univ _,hD⟩
  · exact fun A _ B _ => unique_of_missed hd ht used A B

end Fourteen.Closure

end
section
/-
# A finite test for fourteen-letter relators

There are three directed labels, with either three self-inverse labels
or one self-inverse label and a mutually inverse pair. The functions here
only manipulate finite lists. Their graph interpretation is proved separately.
-/

namespace Fourteen.Labels
abbrev Letter := Fin 3
abbrev Word := List Letter

def back (d : Bool) (i : Letter) : Letter :=
  if d then (if i=0 then 0 else if i=1 then 2 else 1) else i

def next (d : Bool) (i : Letter) (b : Bool) : Letter :=
  let j := back d i
  if b then (if j = 2 then 1 else 2) else (if j = 0 then 1 else 0)

/-- After the first letter, each nonbacktracking step needs only one bit. -/
def spell (d : Bool) : Letter → ℕ → ℕ → Word
  | i,0,_ => [i]
  | i,n+1,k => i :: spell d (next d i (decide (k%2=1))) n (k/2)

def inverse (d : Bool) (w : Word) := w.reverse.map (back d)

def free (d : Bool) : Word → Word
  | [] => []
  | i::w => match free d w with
    | [] => [i]
    | j::t => if back d i = j then t else i::j::t

def norm (d : Bool) (w : Word) : Word :=
  let u := free d w
  free d (u.rotate (u.length/2))

/-- A positive opcode chooses a rotation of either orientation of the
current relator, followed by a rotation of either orientation of the seed. -/
def variant (d : Bool) (w : Word) (z : ℕ) : Word :=
  (if z < 14 then w else inverse d w).rotate (z%14)

def step (d : Bool) (seed current : Word) (z : ℕ) : Word :=
  if z = 0 then current else
    let q := z-1
    let v := if q%2 = 0 then current else inverse d current
    norm d (v.rotate (q/56) ++ variant d seed (q/2%28))

def straight (d : Bool) : Word → Bool
  | [] | [_] => true
  | i::j::t => decide (back d i ≠ j) && straight d (j::t)

def cyclic (d : Bool) (w : Word) := straight d (w ++ w.take 1)

def bad (d : Bool) (w : Word) : Bool :=
  if w.length = 16 then cyclic d w
  else decide (0 < w.length ∧ w.length < 14) && straight d w

def thin (w : Word) : Word :=
  List.flatten (List.replicate 7 [w.headD 0,w.getLastD 0])


def result (d : Bool) (w : Word) (z : ℕ) : Word :=
  let a := step d w w (z%4096)
  let b := step d w a ((z >>> 12)%4096)
  step d w b ((z >>> 24)%4096)

/-- A cut of length fourteen cannot itself be a relation if this
calculation produces a nonempty short word or a cyclic sixteen. -/
def reject (d : Bool) (w cut : Word) (z : ℕ) : Bool :=
  if z = 0 then bad d (norm d cut)
  else
    let q := z-1
    bad d (norm d (inverse d (cut.rotate (q/28)) ++ variant d w (q%28)))

def tests (d : Bool) (w x : Word) (z : ℕ) : Bool :=
  bad d x || (decide (x.length = 32) && cyclic d x &&
    decide (∀ i : Fin 32, reject d w (((x++x).drop i.val).take 14)
      ((z >>> (9*i.val))%512) = true))

def perm (d : Bool) (r : Fin 6) (i : Letter) : Letter :=
  if d then (if r = 0 then i else back true i) else
    match r.val with
    | 0 => i
    | 1 => back true i
    | 2 => if i=0 then 1 else if i=1 then 0 else 2
    | 3 => if i=0 then 1 else if i=1 then 2 else 0
    | 4 => if i=0 then 2 else if i=1 then 0 else 1
    | _ => if i=0 then 2 else if i=1 then 1 else 0

def kind (i : ℕ) := decide (132 ≤ i)

def relator (i r : ℕ) := spell (kind i) 0 13 (r%8192)

def checkRep (i r : ℕ) : Bool :=
  let w := relator i r
  tests (kind i) w (result (kind i) w (r >>> 13)) (r >>> 49)

def ren (d : Bool) (z : ℕ) := perm d ⟨z/28%6,by omega⟩

def checkMove (d : Bool) (w : Word) (r : ℕ) (z : ℕ) : Bool :=
  (!cyclic d w) || decide (w = thin w) ||
    (decide (z%512 < 492) && decide (kind (z%512) = d) &&
      decide (variant d w (z/512%28) = (relator (z%512) r).map (ren d (z/512))))

end Fourteen.Labels
end

section
/-
# Interpreting the certificate

A label word now acts on vertices. All certificate operations preserve
the property of acting as the identity on every vertex.
-/
namespace Fourteen.Labels

variable {V : Type} {d : Bool} {f : Letter → V → V} {w : Word}

def Inverts (d : Bool) (f : Letter → V → V) := ∀ i x, f (back d i) (f i x) = x

def follow (f : Letter → V → V) : Word → V → V
  | [], x => x
  | i::v, x => follow f v (f i x)

def Closed (f : Letter → V → V) (w : Word) := ∀ x, follow f w x = x

lemma follow_append (f : Letter → V → V) (u v : Word) (x : V) :
    follow f (u++v) x = follow f v (follow f u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons i t ih => exact ih (f i x)

lemma follow_inverse (hi : Inverts d f) (w : Word) (x : V) :
    follow f (inverse d w) (follow f w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons i t ih =>
    rw [show inverse d (i::t) = inverse d t ++ [back d i] by simp [inverse],
      follow_append,show follow f (i::t) x = follow f t (f i x) from rfl,ih]
    exact hi i x

lemma Closed.inverse (hi : Inverts d f) (h : Closed f w) :
    Closed f (Labels.inverse d w) := by
  intro x
  simpa only [h x] using follow_inverse hi w x

lemma Closed.append {u v : Word} (hu : Closed f u) (hv : Closed f v) :
    Closed f (u++v) := by
  intro x
  rw [follow_append,hu x,hv x]

lemma Closed.rotate (hi : Inverts d f) (h : Closed f w) (k : ℕ) :
    Closed f (w.rotate k) := by
  suffices hswap : ∀ a b : Word, Closed f (a++b) → Closed f (b++a) by
    rw [List.rotate_eq_drop_append_take_mod]
    apply hswap
    rwa [List.take_append_drop]
  intro a b hab x
  have hj : Function.Injective (follow f b) :=
    Function.LeftInverse.injective (follow_inverse hi b)
  apply hj
  rw [follow_append]
  simpa only [follow_append] using hab (follow f b x)

lemma follow_free (hi : Inverts d f) (w : Word) (x : V) :
    follow f (free d w) x = follow f w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i t ih =>
    rw [follow,← ih,free]
    cases free d t with
    | nil => rfl
    | cons j s =>
      by_cases hj : back d i = j
      · subst j
        simp only [if_true,follow,hi i x]
      · simp only [if_neg hj,follow]

lemma Closed.free (hi : Inverts d f) (h : Closed f w) :
    Closed f (Labels.free d w) := by
  intro x
  rw [follow_free hi,h x]

lemma Closed.norm (hi : Inverts d f) (h : Closed f w) :
    Closed f (Labels.norm d w) :=
  (((h.free hi).rotate hi _).free hi)

lemma Closed.variant (hi : Inverts d f) (h : Closed f w) (k : ℕ) :
    Closed f (Labels.variant d w k) := by
  apply Closed.rotate hi
  split
  · exact h
  · exact h.inverse hi

lemma Closed.step {u : Word} (hi : Inverts d f) (h : Closed f w)
    (hu : Closed f u) (k : ℕ) : Closed f (Labels.step d w u k) := by
  unfold Labels.step
  split
  · exact hu
  · apply Closed.norm hi
    refine Closed.append (Closed.rotate hi ?_ _) (h.variant hi _)
    split
    · exact hu
    · exact hu.inverse hi

lemma Closed.result (hi : Inverts d f) (h : Closed f w) (z : ℕ) :
    Closed f (Labels.result d w z) :=
  h.step hi (h.step hi (h.step hi h _) _) _

lemma follow_rename (f : Letter → V → V) (π : Letter → Letter) (v : Word) (x : V) :
    follow (fun i => f (π i)) v x = follow f (v.map π) x := by
  induction v generalizing x with
  | nil => rfl
  | cons i t ih => exact ih (f (π i) x)

lemma perm_inj : ∀ (d : Bool) (r : Fin 6) (i j : Letter), perm d r i = perm d r j → i = j :=
  by decide

lemma perm_back : ∀ (d : Bool) (r : Fin 6) (i : Letter),
    perm d r (back d i) = back d (perm d r i) := by decide

lemma next_choices : ∀ (d : Bool) (i j : Letter), back d i ≠ j →
    next d i false = j ∨ next d i true = j := by decide

lemma spelled (a : Letter) (w : Word) (h : straight d (a::w) = true) :
    ∃ k : ℕ, k < 2^w.length ∧ spell d a w.length k = a::w := by
  induction w generalizing a with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons i t ih =>
    rw [straight,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨k,hk,hspell⟩ := ih i h.2
    simp only [List.length_cons,pow_succ]
    rcases next_choices _ _ _ h.1 with hl|hl
    · refine ⟨2*k,by omega,?_⟩
      rw [spell,show 2*k%2=0 by omega,show 2*k/2=k by omega,
        show decide (0=1) = false by decide,hl,hspell]
    · refine ⟨2*k+1,by omega,?_⟩
      rw [spell,show (2*k+1)%2=1 by omega,show (2*k+1)/2=k by omega,
        show decide (1=1) = true by decide,hl,hspell]

end Fourteen.Labels
end

section
/-
# Forbidden relations

Straight relations shorter than the girth are impossible. A cyclically
straight relation of length sixteen gives a simple cycle, since the
shorter of the two arcs between a repeated vertex has length at most eight.
-/
namespace Fourteen.Labels
open SimpleGraph Function

variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V} {w : Word}

lemma straight_pair (h : straight d w = true) (i : ℕ) (hi : i+1 < w.length) :
    back d w[i] ≠ w[i+1] := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b u =>
      rw [straight,Bool.and_eq_true,decide_eq_true_eq] at h
      cases i with
      | zero => exact h.1
      | succ j =>
        exact ih h.2 j (by simpa using hi)

def seq (f : Letter → V → V) (w : Word) (x : V) (i : ℕ) :=
  follow f (w.take i) x

lemma seq_succ (f : Letter → V → V) (x : V) (i : ℕ) (h : i < w.length) :
    seq f w x (i+1) = f w[i] (seq f w x i) := by
  simp only [seq,List.take_succ_eq_append_getElem h,follow_append,follow]

lemma path_of_straight (hf : ∀ x, Injective (fun i => f i x))
    (adj : ∀ x i, G.Adj x (f i x)) (hi : Inverts d f)
    (x : V) (h : straight d w = true) : Path G (seq f w x) w.length := by
  constructor
  · intro i him
    rw [seq_succ f x i him]
    exact adj _ _
  · intro i him he
    apply straight_pair h i him
    apply hf (seq f w x (i+1))
    change f _ _ = f _ _
    rw [← seq_succ f x (i+1) him,seq_succ f x i (by omega),hi]
    exact he

lemma cycle_of_sixteen {p : ℕ → V} (hg : Girth G) (hp : Path G p 17)
    (h0 : p 16 = p 0) (h1 : p 17 = p 1) : cycleGraph 16 ⊑ G := by
  let c : Fin 16 → V := fun i => p i.val
  have reduce (k : ℕ) (hk : k < 18) : p (k%16) = p k := by
    by_cases h : k < 16
    · rw [Nat.mod_eq_of_lt h]
    rcases (show k=16 ∨ k=17 by omega) with rfl|rfl
    · exact h0.symm
    · exact h1.symm
  have hs (i : Fin 16) : G.Adj (c i) (c (i+1)) := by
    dsimp only [c]
    rw [Fin.val_add,show (1 : Fin 16).val = 1 by rfl,reduce _ (by omega)]
    exact hp.step i.val (by omega)
  have hn (i : Fin 16) : c i ≠ c (i+2) := by
    dsimp only [c]
    rw [Fin.val_add,show (2 : Fin 16).val = 2 by rfl,reduce _ (by omega)]
    exact hp.nb i.val (by omega)
  exact makeCycle c (shortRing hg c hs hn (by decide)) hs

lemma no_bad (hf : ∀ x, Injective (fun i => f i x))
    (adj : ∀ x i, G.Adj x (f i x)) (hi : Inverts d f)
    (hg : Girth G) (h16 : ¬ cycleGraph 16 ⊑ G) (x : V)
    (hw : Closed f w) : bad d w ≠ true := by
  intro h
  unfold bad at h
  split at h
  next hlen =>
    have hp := path_of_straight hf adj hi x h
    have h17 : (w ++ w.take 1).length = 17 := by simp [hlen]
    rw [h17] at hp
    apply h16
    apply cycle_of_sixteen hg hp
    · simp only [seq,← hlen,List.take_left,List.take_zero,follow]
      exact hw x
    · simp only [seq,← h17,List.take_length,follow_append,hw x,
        List.take_append_of_le_length (show 1 ≤ w.length by omega)]
  next =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    have hp := path_of_straight hf adj hi x h.2
    apply hp.ne hg h.1.1 h.1.2
    simp only [seq,List.take_zero,List.take_length,follow,hw x]

structure Uniform (G : SimpleGraph V) (d : Bool) (f : Letter → V → V) : Prop where
  inj : ∀ x, Injective (fun i => f i x)
  adj : ∀ x i, G.Adj x (f i x)
  trans : ∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ i z, g (f i z) = f i (g z)
  inv : Inverts d f

lemma Uniform.rename (U : Uniform G d f) (z : ℕ) :
    Uniform G d (fun i => f (ren d z i)) := by
  constructor
  · intro x i j e
    exact perm_inj d _ i j (U.inj x e)
  · exact fun x i => U.adj _ _
  · intro x y
    obtain ⟨g,he,hm⟩ := U.trans x y
    exact ⟨g,he,fun i v => hm (ren d z i) v⟩
  · intro i x
    simp only [ren,perm_back]
    exact U.inv _ _

lemma Uniform.transport (U : Uniform G d f) (x : V) (h : follow f w x = x) : Closed f w := by
  intro y
  obtain ⟨g,rfl,hg⟩ := U.trans x y
  have comm (u : Word) (z : V) : g (follow f u z) = follow f u (g z) := by
    induction u generalizing z with
    | nil => rfl
    | cons i t ih => simp only [follow,ih,hg]
  rw [← comm,h]

lemma Uniform.not_rejected (U : Uniform G d f) (hg : Girth G)
    (h16 : ¬ cycleGraph 16 ⊑ G) (x : V) (hw : Closed f w) {t : Word}
    (ht : Closed f t) (z : ℕ) : reject d w t z ≠ true := by
  unfold reject
  split
  · exact no_bad U.inj U.adj U.inv hg h16 x (ht.norm U.inv)
  · refine no_bad U.inj U.adj U.inv hg h16 x (Closed.norm U.inv ?_)
    exact ((ht.rotate U.inv _).inverse U.inv).append (hw.variant U.inv _)

end Fourteen.Labels
end

section
/-
# Recognizing a simple cycle of length 32

Given a cyclically straight relation of length 32, the only additional
obstruction is a return after fourteen letters. Such a return would be a
relation at every vertex by invariance under the transitive action.
-/

namespace Fourteen.Labels
open SimpleGraph Function
variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V} {w v : Word}

lemma periodic (h : Closed f v) (hl : v.length=32) (x : V) (k : ℕ) (hk : k < 64) :
    seq f (v++v) x k = seq f (v++v.take 1) x (k%32) := by
  unfold seq
  rw [List.take_append_of_le_length (show k%32 ≤ v.length by omega)]
  by_cases hh : k < 32
  · rw [Nat.mod_eq_of_lt hh,List.take_append_of_le_length (show k ≤ v.length by omega)]
  have hv : (v++v).take k = v ++ v.take (k-32) := by
    have eq := List.take_length_add_append (l₁:=v) (l₂:=v) (k-32)
    rwa [hl,show 32+(k-32)=k by omega] at eq
  rw [hv,follow_append,h x,show k%32=k-32 by omega]

lemma Uniform.cycle32 (U : Uniform G d f) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G) (x : V) (hw : Closed f w) (hv : Closed f v)
    (hl : v.length=32) (hc : cyclic d v = true)
    (rejects : ∀ i : Fin 32, ∃ z, reject d w (((v++v).drop i.val).take 14) z = true) :
    cycleGraph 32 ⊑ G := by
  let p := seq f (v++v.take 1) x
  have hp : Path G p 33 := by
    have h33 : (v++v.take 1).length = 33 := by simp [hl]
    rw [← h33]
    exact path_of_straight U.inj U.adj U.inv x hc
  have h0 : p 32 = p 0 := by
    simp only [p,seq,← hl,List.take_left,List.take_zero,follow]
    exact hv x
  have h1 : p 33 = p 1 := by
    have h33 : (v++v.take 1).length = 33 := by simp [hl]
    simp only [p,seq,← h33,List.take_length,follow_append,hv x,
      List.take_append_of_le_length (show 1 ≤ v.length by omega)]
  let c : Fin 32 → V := fun i => p i.val
  have reduce (k : ℕ) (hk : k < 34) : p (k%32) = p k := by
    by_cases h : k < 32
    · rw [Nat.mod_eq_of_lt h]
    rcases (show k=32 ∨ k=33 by omega) with rfl|rfl
    · exact h0.symm
    · exact h1.symm
  have hs (i : Fin 32) : G.Adj (c i) (c (i+1)) := by
    dsimp only [c]
    rw [Fin.val_add,show (1 : Fin 32).val = 1 by rfl,reduce _ (by omega)]
    exact hp.step i.val (by omega)
  have hn (i : Fin 32) : c i ≠ c (i+2) := by
    dsimp only [c]
    rw [Fin.val_add,show (2 : Fin 32).val = 2 by rfl,reduce _ (by omega)]
    exact hp.nb i.val (by omega)
  refine makeCycle c (unique32 hg odd h16 c hs hn ?_) hs
  intro i he
  obtain ⟨z,hz⟩ := rejects i
  refine U.not_rejected hg h16 x hw (U.transport (seq f (v++v) x i.val) ?_) z hz
  change follow f _ (follow f ((v++v).take i.val) x) = _
  rw [← follow_append,← List.take_add]
  change seq f (v++v) x (i.val+14) = seq f (v++v) x i.val
  rw [periodic hv hl x _ (by omega),periodic hv hl x i.val (by omega),Nat.mod_eq_of_lt i.isLt]
  dsimp only [c,p] at he
  rw [Fin.val_add,show (14:Fin 32).val=14 by rfl] at he
  exact he.symm

theorem Uniform.not_tests (U : Uniform G d f) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G) (h32 : ¬ cycleGraph 32 ⊑ G) (x : V)
    (hw : Closed f w) (hv : Closed f v) (z : ℕ) : tests d w v z ≠ true := by
  intro h
  rw [tests,Bool.or_eq_true] at h
  rcases h with h|h
  · exact no_bad U.inj U.adj U.inv hg h16 x hv h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact h32 (U.cycle32 hg odd h16 x hw hv h.1.1 h.1.2 (fun i => ⟨_,h.2 i⟩))

end Fourteen.Labels
end

section
/-
# Orbit representatives and witnesses

The low 13 bits of each record encode a canonical walk. Next come
three 12-bit composition instructions, then 32 nine-bit witnesses
ruling out a return after fourteen steps. The kernel checks the
entire table independently of the search that supplied its entries.

A nonperiodic word can be read starting at a position where two-step
periodicity fails, then holds. After renaming, this forces one of four
prefixes. Ten more binary choices complete such a word.
-/
namespace Fourteen.Labels
private def records : List ℕ := [
    0x35a40000000000000000000000000000000000000000000000000000000000000000000000000000000013c2000000000000000198014a00002fdb60000000685008b0800c0000602e160a8502a00000000000940b7e00005f2ec624d34a1542006d8000000000cc0000000000000000000000000002c13610000000036605b300000000000000000000000000000000000000000000000000000000000000000000000000000000013e802f8000000000664f4429000006c8000000000002612088417ebe0c8602e160a8c4000000000012816d40000000000000000000000000000000000000000000000000000000000000000000000000000008c0d620000000000000000000000000000000000000000000000000000000000000000000000000000000002760000000000000000000000000000000000000000000000000000000000000000000000000000000001390000000000000000000000000000000000000000000000000000000000000000000000000000000001af0000000000000000000000000000000000000000000000000000000000000000000000000000000000d6800000000000000000000000000000000000000000000000000000000000000000000000000000000063000,
    0x5f2f400f508538381b0d0006aa80030c00c16ebe62b31a6da70a190005c2c0018b0580bf0000d1031ba0000000000000000000000000000000000000000000000000000000000000000000000000000000007cd0000000000000000000000000000000000000000000000000000000000000000000000000000000003fa80005eb66281c0d868320054311860060b7400002a1c118a8620000018000000031003017e0000c206364000000000000000000000000000000000000000000000000000000000000000000000000000000000f920000000000000000000000000000000000000000000000000000000000000000000000000000000007f10000000000000000000000000000000000000000000000000000000000000000000000000000000003e880000000000000000000000000000000000000000000000000000000000000000000000000000000053040000000000000000000000000000000000000000000000000000000000000000000000000000000035ac000000000000000000000000000000000000000000000000000000000000000000000000000000000dc6000000000000000000000000000000000000000000000000000000000000000000000000000000000d6d0000000000000000000000000000000000000000000000000000000000000000000000000000000006bc80,
    0x552a56d198a0000000100f0000000003041619138d48651001fa050200c04010000000ab00005302589000000000000000000000000000000000000000000000000000000000000000000000000000000007dd8800000000000000000000000000000000000000000000000000000000000000000000000000000000ae440000000000000000000000000000000000000000000000000000000000000000000000000000000057c2000000000000000000000000000000000000000000000000000000000000000000000000000000009ba1000000be824801c00000a088005b00000000b000006a4328800000000000000000000c20000003181ac08000000000000001a8014e0000000001c0d8006c525431022c20006800180b8586400000000000a40c7f80bb5d00000000c8d4a2a76180182000e06c0036000018800614382c150a04c242e0000178000042063dc05dae9acf20006c34190000188c300305ba1c000000000003100000000502600170017abc00005b031960000000000000000000000000000000000000000000000000000000000000000000000000000000007f30188110803c00000d2e570b762000000000054624d432897c0000000000f0e06c34b9000000000cc09e18000000000000000000000000000000000000000000000000000000000000000000000000000000001ff40,
    0x5cae16f13978582a141813144be00000000f1591cc67f4d80000000000000000000176ba0000550358302d16600aa8180a211e80000ae005ec1e1c0d8686c9b5bb11860000838000c0580000b65a80000881ade816ab4598000e06028445ab057ab800b90787070543fa6d6ec4700000000000000000548000000540d7b40b459801840602844200f00000000007870361a1b26d6ec4618000000000000000000016a00002206b5a000000000000000000000000000000000000000000000000000000000000000000000000000000001b8d000000000000000000000000000000000000000000000000000000000000000000000000000000007dda8000b3005540c05108f4ec0000000000f0e06c34364dadd88c36100400000002c14a9000000000440d7940bc5dae9840002824100711ab800b107870361a1b0016e00618000000000000000000017a00004206b4a000000000000000000000000000000000000000000000000000000000000000000000000000002100bf902f176ba3b0000a211e9d924ae00518001c0d8686c005b80000c20000000140980000005e80001081adc8158ab550180a000007c00ae56ab15600000646a514500000c16e81c0c000000000005700000000c0afa40b3592c59a03010000014182ad548400054281317a897c00000001c000602c1400000000000001e043520,
    0x1398800000000000000000000000000000000000000000000000000000000000000000000000000001a805f44000000000000000000000000000000000000000000000000000000000000000000000000000000009622000000000000000000000000000000000000000000000000000000000000000000000000000000001761000000000000000000000000000000000000000000000000000000000000000000000000000000004d90800000000000000000000000000000000000000000000000000000000000000000000000000000e816f0400000000000000000000000000000000000000000000000000000000000000000000000000000000b6820b55a2cc100703014222d582bc00000003c38382a1fd36b70033c0000000000000002a40000002a06b5e05e2ec014500014423d3b2495c003b83c38000d0d800b76230c00000005400000000000bd000021035a702b95aac64392011c038180a001ea4c00ae000009265408000175048000e060281162005780005781add8000000000000000000000000000000000000000000000000000000000000000000000000000000034ecc000000000000000000000000000000000000000000000000000000000000000000000000000000002f460,
    0x239282dd881108000381b0000170b7000000010078ac8e804e2e16e0000000200f0000174b90000001b81ade400000000000000000000000000000000000000000000000000000000000000000000000000000d402e72000000000000000000000000000000000000000000000000000000000000000000000000000002e017d9000000000000000000000000000000000000000000000000000000000000000000000000000000000bac8001881100000381b0000170b762002be10078ac8e804e2e16ed300044200f0000174b90000001b81ada4000000000000000000000000000000000000000000000000000000000000000000000000000000009e520ae56ab00c05000000092572b400003e0602e0d001154800002d4120000018000458ac15e00000e04fc9000000000000000000000000000000000000000000000000000000000000000000000000000000000ba48000000000000000000000000000000000000000000000000000000000000000000000000000001805c24000000000000000000000000000000000000000000000000000000000000000000000000000000004fe20000000000000000000000000000000000000000000000000000000000000000000000000000000017710,
    0x5bb1022100000000005cae16e0000000200f0011d00005c2dc0000000401e1c000000000000037035958000000000000000000000000000000000000000000000000000000000000000000000000000000005f2c0000000000000000000001c0d8dc00b800310381b0d0d800a86204c24110803c56bb5d2e40003f40d6660000000000000000000000000000000000000000000000000000000000000000000000000000000017d3000000000000000000000000000000000000000000000000000000000000000000000000000000000b9182dd88110803c381b0000000b7000000010000ac8e804e0016e000000020000000174b95c00001b81adf4000000000000000000000000000000000000000000000000000000000000000000000000000000c02e7a000000000000000000000000000000000000000000000000000000000000000000000000000000001fdd000000000000000000000000000000000000000000000000000000000000000000000000000000000f9682b95a08000180a04002c0000056802e607000887c7700000010d000200e000000000b057800004803f34000c4088001e1c0d80000005bb10017c0800056474027000b76980022100000000ba5cae00000dc0d69a000000000000000000000000000000000000000000000000000000000000000000000000000000001f0d0,
    0x87ec40002a140000022105eaf176ba0000000000c8d4a28a533080000000002612088417abc0000000f813c62000005601408000007922ad00001540000060685044a9582c00000000000001408b10000000001c09ed10bd5e2edae0002080780a132b5587a0002c140912a616800000003017000542800000017c000046023c880680000610200d6a3b3a0000000880602e160a80000005faf97a0107034000b052a56cb5000011027a44000000000000000000000000000000000000000000000000000000000000000000000000000000017dc200000000000000000000000000000000000000000000000000000000000000000000000000000000bfa1000000000000000000000000000000000000000000000000000000000000000000000000000000005f10860b01b8f80000262000787036370000000c461b7df71799d3ed61c0d86832181a00186c200010f035e78000000000000000000000000000000000000000000000000000000000000000000000000000000014f1c16ec40061c36001b14916a761b0800160a800262f512f800bc5d84800100780036ba5c8000000cc08e760000000000000000000000000000000000000000000000000000000000000000000000000000000017db0,
    0x2901b8e4000000000000000000000000000000000000000000000000000000000000000000000000000000045db2000b459954e28d5480c0401000011e00000000047319fd3600000000000068300000548000002f40a659000558000c050200c3eb8572b558ab11870003729a3150c4004b00006028100000000015a00000605fcc8572b4010f000180000000015eae65038000c058284cb65aad166090401c0c05022c4000000000504fa642b80c05020000401570015800002a70a190000000890030580dc04820000002811620000000003812dd2156aa0582800000008d66b258ac15f690d0646a514529984c10000000040180802ae56ab000000427e29000000000000000000000000000000000000000000000000000000000000000000000000000000013f64800000000000000000000000000000000000000000000000000000000000000000000000000000002392400000000000000000000000000000000000000000000000000000000000000000000000000000000bf1200000000000000000000000000000000000000000000000000000000000000000000000000000a42f6f1000000000000000000000000000000000000000000000000000000000000000000000000000000005f388,
    0xfb2c2b95a00af81c00001f1dd2600000003419000000032003058000000200e0602811620057800002833da6184c10806400171980000006000022000006068505300000000000000000000184b76230c0000bc0b62300000000000000000000000000000000000000000000000000000000000000000000000000000000371e800000000000000000000000000000000000000000000000000000000000000000000000000000008bb7400188c30200c04000e80000ab552a4000b00000847b4b800017e0900000000e06d74b95c00001a804dda000000000000000000000000000000000000000000000000000000000000000000000000000000004e2d000000000000000000000000000000000000000000000000000000000000000000000000000000009b6686000000000b054624d51afd7c00000602e0000139480000000000000000000019b0d84c100002b029e3400000000000000000000000000000000000000000000000000000000000000000000000000000d80dd8a00000000000000000000000000000000000000000000000000000000000000000000000000000000af8500058800000b0010cf8005a000000e00000160a132d800b459ac81a0c0580012255aad00000003602b428,
    0x2e420000e0e0a800002dd8917006082c000a04c5ea25f00178150a000241116af578bb021099023936000000000000000000000000000000000000000000000000000000000000000000000000000000003c9300000000000000000000000000000000000000000000000000000000000000000000000000000c40a7898000000000000000000000000000000000000000000000000000000000000000000000000000000183da4572b4000c0002812081210000b258ac198191a9440000000007a000401c00000000000af00003f0d59922a8000000000017102810061f1da455aac55b1c0000000000137028100600008395aac55800061815f49000000000000001300130000000000160e0006e53512f83200000000000040385400000000000640c6448c1600003436291b914a66143a55460a04c004b0000178bb8acc4381b0d06430346230d8405a12a063dc4002dc3800000000034620000000000002c15189350ca25f2f4000000000000f15800000000001d023962000000000000000000000000000000000000000000000000000000000000000000000000000000007c9100000000000000000000000000000000000000000000000000000000000000000000000000000000c788800002c158ab552a4000000800008f55aa8017c2398cfe9b00d701a0c0002812000000c0000016e0536d8,
    0x156b6018083c3a39a3d56aa6305c2c150a05400bf002f57808038180a04018395e00000003023d80000000000000000000000000000000000000000000000000000000000000000000000000000013898f40000000000000000000000000000000000000000000000000000000000000000000000000000000000ea0000000000000000000000000000000000000000000000000000000000000000000000000000000001f100000000000000000000000000000000000000000000000000000000000000000000000000000000035f00000000000000000000000000000000000000000000000000000000000000000000000000000000018d8000000000000000000000000000000000000000000000000000000000000000000000000000000000c7400000000000000000000000000000000000000000000000000000000000000000000000000000000047200000000000000000000000000000000000000000000000000000000000000000000000000000000035e00000000000000000000000000000000000000000000000000000000000000000000000000000000001d0000000000000000000000000000000000000000000000000000000000000000000000000000000000c7000000000000000000000000000000000000000000000000000000000000000000000000000000000063000,
    0x3ac0000000000000000000000000000000000000000000000000000000000000000000000000000007812e6000000000000000000000000000000000000000000000000000000000000000000000000000000000d630000000000000000000000000000000000000000000000000000000000000000000000000000000006be8000000000000000000000000000000000000000000000000000000000000000000000000000000000bb4000000000000000000000000000000000000000000000000000000000000000000000000000000001aea0156aa03000080001034180b5600000b50c860685044a9582c06e00000000000000000000000000409e500bd5e2edae040187c76740000000000c05c2c15000c180bf5f2f430170b0542800002fc0000004604fc80000000000000000000000000000000000000000000000000000000000000000000000000000000035a4000000000000000000000000000000000000000000000000000000000000000000000000000000001ae20000000000000000000000000000000000000000000000000000000000000000000000000000000009e100bb5d2e4020200808020054aa952aa0b054281317a897cbd5e2ec2c150a04c00115f2f57800003e03ff00,
    0x13003ba000000000000000000000000000000000000000000000000000000000000000000000000000000685eed00000000000000000000000000000000000000000000000000000000000000000000000000000000147a80be062f088030100000730000000000582800001225d6600000003200000582a00003017e00004a017640000000000000000000000000000000000000000000000000000000000000000000000000000000013d20000000000000000000000000000000000000000000000000000000000000000000000000000015898f10000000000000000000000000000000000000000000000000000000000000000000000000000000000e88000000000000000000000000000000000000000000000000000000000000000000000000000000005304000000000000000000000000000000000000000000000000000000000000000000000000000000001ffc000000000000000000000000000000000000000000000000000000000000000000000000000000001ade000000000000000000000000000000000000000000000000000000000000000000000000000000000d770000000000000000000000000000000000000000000000000000000000000000000000000000000001fd80,
    0xbd10000000000000000000000000000000000000000000000000000000000000000000000000000000015c8800000000000000000000000000000000000000000000000000000000000000000000000000000000af8400000000000000000000000000000000000000000000000000000000000000000000000000000120cb420000000000000000000000000000000000000000000000000000000000000000000000000000009065c100000000000000026002600000000002c1c000dca6a25f06586000d80032180b8cc000000000015818c08000000000000000000000000000000000000000000000000000000000000000000000000000000007ff80b65abfc0139aa8180a000000124ae56ab156c771bfe3737a9dbc0600000381a29002a952000182007dc0572b400000000c3e00062b558ab3e0000004100f124ae56ab00009040000c000000000af000007003f6000158ab638000000001d8000000000000e06800002754ad96ab4000000c000000d60af5700000180ceb0000000000000000000000000000000000000000000000000000000000000000000000000000000009f18000588000003000040000072ad54a93f0582a310021800be005e41a0c058280000000000000001e03ff40,
    0x582bd5c0b02810003c3aa455aac00038000c05800080300001660b050241007032cd64b1000009015a50000000000000000000000000000000000000000000000000000000000000000000000000000000005e28162b0578f0b003010043a000000154a962800004f0021c000000030000a00000000059ac8000114087e40b1582bd1c06028007a76002b8017b07870361a1b000000061b080000050240000002cd6400001606b720620018400000083c000000000000002c14090409000b35900160110003c38000d2e400b700003100bd90000000000000000000000000000000000000000000000000000000000000000000000000000000015cc8000ac55b1c0c0500000009257002000f0e06c34001aadc0000000000e060281006b057ab800000c0d7a400000000000000000000000000000000000000000000000000000000000000000000000000000000075200000000000000000000000000000000000000000000000000000000000000000000000000000090d5c9000000000000000000000000000000000000000000000000000000000000000000000000000000006ac4815a00004e00c0500000000000000000f0e06c34001aadd88c3610200e060281006b057ab800000c0d7c4000000000000000000000000000000000000000000000000000000000000000000000000000000000f620,
    0x572b558c8724023807030140000000015c0000124ca0000001aa090001c0c05022c400af0000af035bd02b400ab00000041e001cc00ab55000000004820480059ac800b0040000c050000d60af57000001805ee815600030140800010795cad562ad5400000686c524580000c26f0180a0000000000056ab00000040ae740000000000000000000000000000000000000000000000000000000000000000000000000000000183da0602fd7cda0803c00004027170b7698002a14098bd44be00000001b000643017000000000000029021ad000000000000000000000000000000000000000000000000000000000000000000000000000001687be68160af5704c00000000000910000304160005026000200d7abc5d82c14090401c0cb300000000024096340ad56000000602800007600000000007870361a000d56ec461b081007030140803582bd5c00000606bea0000000000000000000000000000000000000000000000000000000000000000000000000000000007b502c560af00000001e1d1cd1eab55000000a048200e235980000b00602c000900000000000000005805ea815c090401c0000022c560af5700000000003452453f2696c000000000070301408b10000000001c056540c1000000a04000f0ea9156ab00000068301600132d800b4002c8381b0d00030346230d8400005602bca0,
    0x568015752018083c3a39a3d56aa6300000150a0c000bf002f57808000180a0001ac15e00000003023db02b400004c8180a001e9d924ae0030c00000006800355bb1186c20401c0c050200d60af5700000181af58000ba00000000000010409357ab95a000000000390000000a9000002a14098485c005e80000016c05f2c000000000000000000000000000000000000000000000000000000000000000000000000000000002f1605dae972d5000043a393923954a9000002a14098bd44180baf176160a850261208af97a0000001f01ff30000000000000000000000000000000000000000000000000000000000000000000000000000000069d9815aac55b1c0c05000f4ec9257002f60f0000034001aadc00c30e0000e060281006b05780000000c0d74c000002ad8e06028007a76492b800c307800001a000d56ec461b081007030140803582bd5c00000606bc60000000000000000000000000000000000000000000000000000000000000000000000000000000003a30000000000000000000000000000000000000000000000000000000000000000000000000000000014e18154a95b412400703014423d49abc00000003c5647319fd3600000000000000000000562ac00014c0d60c0b258ac19800008000072472a952c5000582a141828d7ebe002f01a0c058281200000016600001a043fa0,
    0x56ab156c703014003d002495c008103c38000d0006ab7000000000038180a0401ac15e00000003035df000000002d00c041e1d1cd1e0000000160a048200000002c962b00000000060281162b000000002805f78000000000000000000000000000000000000000000000000000000000000000000000000000000000ebc000000000000000000000000000000000000000000000000000000000000000000000000000004e02f1e000000000000000000000000000000000000000000000000000000000000000000000000000000000bf702b95aac64392011c038180a001ea4d5eae0000000002d80000000000000060281162005780005781adb80000055dc80c05000f4000000000000f0e00034001aadd88c3610200e060281006b057ab800000c0d75c000000000000000000000000000000000000000000000000000000000000000000000000000000004fce05a2cc1208038000000002c15eae005b01e1c1c150fe0000310000007034180b000016cb5000013035a7000158abb90180a001e80000ae005b01e1c0006800355b80186c20001c0c050200d60af0000000181ae38166b258b340600000e8000055aa8000000000100711acc00b1000381a0c0582800005aad000003c02fec000000000000000000000000000000000000000000000000000000000000000000000000000000000f760,
    0xfc4800000000000000000000000000000000000000000000000000000000000000000000000000001385efc4000000000000000000000000000000000000000000000000000000000000000000000000000001c00ee2000000000000000102411002b95aac5d02c0026210012eb3593380803000001c0d562ad5400003201fb10000000000000000000000000000000000000000000000000000000000000000000000000000000051e88000000000000000000000000000000000000000000000000000000000000000000000000000000003c44000000000000000000000000000000000000000000000000000000000000000000000000000004c0b6c20000000000000000000000000000000000000000000000000000000000000000000000000000036027a1000000000000000000000000000000000000000000000000000000000000000000000000000001702de08000000000000000000000000000000000000000000000000000000000000000000000000000000001d04000000000000000000000000000000000000000000000000000000000000000000000000000000007ffc000000000000000000000000000000000000000000000000000000000000000000000000000000028b7e0,
    0x23b68000000000000000000000000000000000000000000000000000000000000000000000000000000013eb4000000000000000000000000000000000000000000000000000000000000000000000000000000009f1a0005c351e169c28640017000000000602fc0037299bd172ba3d8c281300044202c000017400018e053a50602fd7cda0180800000000156aa6302400000008800000000000000d0003017000000000000029007bc83118600002cc10eb0301400000000000ad562ad8ed97a8342600000001e1c0000000b80000008a801ee4000000000000000000000000000000000000000000000000000000000000000000000000000000003fb20000000000000000000000000000000000000000000000000000000000000000000000000000000007590002b592000200c3e3b48ab400ab638000000100f124ae56ab00009040000c00000000000000007003f482c000001601408201e1d5221b0d064000a04800000f0e06c34190580000000000000b258800004807da4000000000000000000000000000000000000000000000000000000000000000000000000000000003f52000000000004000003c91002b008aa1e02400245600000b158330040100000180b552a56c00002a00f490,
    0x10bed82b55800aa8180a21001d8000056b241a0c0582812255aad166b20401c0c050000d60af5700000180afac00000000000000000000000000000000000000000000000000000000000000000000000000000000af660000000000000000000000000000000000000000000000000000000000000000000000000000000183d30572b59200020003e3b48ab40000000180a00100f124ae56ab000090001c0c00000000000000007003f18000000000000000000000000000000000000000000000000000000000000000000000000000000015e8c160b669000bc004b002b80d0600000000000168b359338e00d5402c1409040385400592c40005ac04706000000000000000000000000000000000000000000000000000000000000000000000000000000003ffd0000000120068303000000c96ab46005c2c1500000000000000320b0502400000000000b10000091b1be82a56cb50200c04010e8015800002a58a1a0c800a2005330800000200c04010703558ab5500000c813ef40000000000000000000000000000000000000000000000000000000000000000000000000000000097ba0ae56ab1900b050980000002cd64ce0b8580000098bc00005eaf01208000000004588000000000a283ed0,
    0x61800000301078747347aac00000602c140900001680059001601007870001a1b2e16ec400002f00db842ad54000281006020f2455a0055aa98c090000080794aac400000301408030100000ad56000000803ec200000000000000000000000000000000000000000000000000000000000000000000000000000000bfa1000000000000000000000000000000000000000000000000000000000000000000000000000000005f90800000000000000000000000000000000000000000000000000000000000000000000000000000002f88400000000000000000000000000000000000000000000000000000000000000000000000000000000fffc000000000000000000000000000000000000000000000000000000000000000000000000000000009fde0b00301400030000000ad562ad54a9000002a310021800005eddc160a000000000000000000001603ff705680156c703014423d3b2495c00000381a0c058284cb65aad16608000180a0001ac15eae000003017eb8000000000000000000000000000000000000000000000000000000000000000000000000000000014f1c000c1605b80400000e4e48e552a58a000b054283051afd7cbd0003c381b0d0000000000000000b4087f60ad052ac00000000164730000000000d86832181a0018600003001000030140803582bd5c000006057bb0,
    0x5b2d414090401c0022002c400af0000000171993d10a4602fc3c00000001c0d062ad54a9000017063b24000000000000000000000000000000000000000000000000000000000000000000000000000000034e92000000000000000000000000000000000000000000000000000000000000000000000000000000008e4900000000000000000000000000000000000000000000000000000000000000000000000000000000d3c48000000000000000000000000000000000000000000000000000000000000000000000000000000069c2400000009180002001c9c91caa5480000000a85060a35f8017abc05828120000000000058800004810fe2158ab55318000000100283058ac10800008381a0c142a952000001c0c05020000000572b400000430fb10000000000000000000000000000000000000000000000000000000000000000000000000000000183e885dae9ac00348014200b004420000000000005c2dd88e03200138160a8502612170017abc000173023b4400000000000000000000000000000000000000000000000000000000000000000000000000000d813d22000000000000000000000000000000000000000000000000000000000000000000000000000005c5af11000000005200008747272472a95200000002a14182ed7ebe5eaf022100780036000000000000062043f08,
    0x59ac814090401c0022002c400000000036001b14916a761b09bc0e00030160a04ad96ab4000011069964000000000000000000000000000000000000000000000000000000000000000000000000000000069f3217c00005bc0006110f8ee9357ab994000000000000000000c16006400000b05428c1602fc0000941a6990aa54ad9a403010787473478015558048200e060288562b0002b80a04000080200002b15600003200f8c8000000000000000000000000000000000000000000000000000000000000000000000000000151069fa4000000000000000000000000000000000000000000000000000000000000000000000000000000001dd2000000000000000000000000000000000000000000000000000000000000000000000000000000001f690000000000000000000000000000000000000000000000000000000000000000000000000000062027348562ac00000482048403ca5562b066000020e068300000002d96a07030140800000015cad0000010c3ea42ec00b9b6800061f1d9d120ac55b1c3800000006aa86230c00000b0542813090457cbd5e00000f817e52000000000000000000000000000000000000000000000000000000000000000000000000000000005e29000000000000008747272472a800e50b000281317a897cbd5e0002c150004c24115f2f40000003e03fe48,
    0xb0872000000152754882158400602c14090409168000000160000007000001b2e16ec400002f011e14000000000024000000000000000000160a04894829759ac8000000000001a0c8d57c006180001780bd0a0000000000000000000000000000000000000000000000000000000000000000000000000000000087f90b3592c41200038180000002c15eae6500034362922d4ec3005e81c000602c00095b2d5680000220d37c85c2dc0000018003c3a0023d56aa6302410070308800b1582bd5c1300044200f0e2ec0000000035007de4000000000000000000000000000000000000000000000000000000000000000000000000000000017cf2162000000006020f0e8e68f5580000000002812080e2d166b2000301600000200eb459ac800002c037b9000000000000000000000000000000000000000000000000000000000000000000000000000000004f9c85980162090001c0c22002c560af57328361a1b148140961800000e00030000004ad96ab40000110698e42cc00b16680c0000000011e0000000000b0502400985a2cd64b107034180b050256cb55a000007806fb2000000000000000000000000000000000000000000000000000000000000000000000000000000000ed90b35902812000000044005880000000006c00362922d4ec3613781c000602c14095b2d4000000220d3ac8,
    0x55aa800000200c041e572b40000553181e001c150fe00000000006028100600000015aac00000102f9d404d620000000100711a5964b1002be180e068a4007e4d000013f06830160a000216ab459800007843e6a15eae568026f53b780c04010e8000000552a58a5136a254ac16e8000000038000000588000002c4087e500000000000000000000000000000000000000000000000000000000000000000000000000000000577280000162cd0002048400025400b0660000000000bd440a00000000e06800160a00000000000000f0cfd942b000aa6300000242003854b1581f80001070000028552a40000000180a040000000ae56800000861f4a158ab0000000040180124ae00000000000000644e4380000000001c00000000004af572b400000c09725000030140000010055cad562ac0000000001426211ed2eb30000000000200c0401572b4000000020131280000000000000000000000000000000000000000000000000000000000000000000000000000000c1f1400000000005800000000000000059c3017000c89ca4602fd7c0000000361a0c8d56e0061800017884d8a00000000000000000000000000000000000000000000000000000000000000000000000000000343df450000000000040180970ae56ab012080383c003858ac026120004000050200c0000000000000000205f228,
    0x4ddb4000000000000000000000000000000000000000000000000000000000000000000000000000000009cda000000000000000000000000000000000000000000000000000000000000000000000000000000005f2d000004302813090b894005e2ed7400000003436292a188c361378381b0d06430346230c0000005a057168000000000000000000000000000000000000000000000000000000000000000000000000000025083f3400000150a000001d5f2f578aa54800160a04820489759ac962b00c0002c150a04d80bf00000011804d9a000000000000000000000000000000000000000000000000000000000000000000000000000000001f4d0000000000000000000000000000000000000000000000000000000000000000000000000000062107c6800002e004018083c3a482b012aa00000000a5890930b404ac8820c058281208122d166b200000d00dc342bd5cad64984016f01808021d1c80156aa54b14a26d0043c00dd0000000070000000b100000058810fea000000000000000000000000000000000000000000000000000000000000000000000000000000000ef50ad56000000000078740047aad54c60480000061100162b057ab80007030000803582bd5c00000600fba8,
    0x3bf42b558000000c001e1d0011eab55318120800018440058ac15eae0401c0c000000d60af57000001803efa156aa030000803010795cad0000154c60780070543f8000000000180a0401800000056ab00000040be7d00000000000301000000047aad54c60c0002c150a0c180bf002f41800050241000000016400001604bde8552a56c050200c041e48ab558ab0000000001390cf8000000000050200c0401072b558ab00001b00dcf42ad54a962b840c050208000000000158c8000c80000000000172030140003010055cad5600001c812c7a16a000301408000000000000000155110c860000044a9582c0b7008000e0683016aa54ad800005409fdd000000000000000000000000000000000000000000000000000000000000000000000000000006e2d7ce8600017c04018080200002b000aa54800160a13000002a59ac8fc1b0d06400170b30d84c100002b009a742dd88c300000001d1c9c91c0000460361a00060000061b0800000004420000006d74b95c000019814e3a0000000000000000000000000000000000000000000000000000000000000000000000000000000137ed0000000000000000000000000000000000000000000000000000000000000000000000000000000007768,
    0x25ccc0015ca9030140820000000000560002c000a0c098a20000000000000000000000564b158000004812c66000000000006020f0e8e60055802ea090401c0c004aac560af5702c14090401c0cb3592c400002401fd30bd5e2ec00000187c76740000000000005c2c00000c180bf5f2f430170b0542800002fc0000004604fc9800000000000000000000000000000000000000000000000000000000000000000000000000000010ba4c2c560000000c0000000011eab550000008038180a21588015eae0602c14000400000b359000005803fc6160000000000010e8e4e48e550000000000241007032cd64000002c14000001c0cb3592c400002402763000000000000000000000000000000000000000000000000000000000000000000000000000000000fd1800000000000000000000000000000000000000000000000000000000000000000000000000000000f88c000000000000000000000000000000000000000000000000000000000000000000000000000000016f8600000000000000000000000000000000000000000000000000000000000000000000000000000640b6c30000000000000000000000000000000000000000000000000000000000000000000000000000000043fe8,
    0x1c0c050200004af572b400ab5531800000000000a80a30c000000800000c0000152b600001502de6c000000000000000000000000000000000000000000000000000000000000000000000000000000005d3616ec46180000000e8e4e48e552a4000b0500010004bacd64b10004822100780036ba5cae00000cc0271b0b158000000300000007347aad5559000000e0602885620057ab8180b050001000002cd6400001600ff58562ad54000000802000000156aa54b142c15189350ca200000bc00000000000012bd5c0000000301ff2c000000000000000000000000000000000000000000000000000000000000000000000000000000014d96000000000000000000000000000000000000000000000000000000000000000000000000000000004f4b000000000000000000000000000000000000000000000000000000000000000000000000000000000fc5800000000000000000000000000000000000000000000000000000000000000000000000000000001ffcc2b156aa630241024201e52a005824c0000000005ea25f2f400bb03800000401800000000000000867de6000ab55318120812100000058ac2161700000000017afd7cbd000000000000000000572b400000434773000000000000000000000000000000000000000000000000000000000000000000000000000000001fd98,
    0x552a5ce03010043a3947aad54a9b801006020301408ac55aa95c050200c04000eab558ab00001b017b9c2b558ab2f9ec01200582812000000000000000217270029582dd0401c0c000200d60af57000056884ece000005615806020f0e80000002a98c090401c0c000000160af0000000070301408b1582bc00001401fa7000000000000000000000000000000000000000000000000000000000000000000000000000000000fe38592c4180b0502410245a000000058000001c1c1510c0000000000d00000140012ad568b300001102de1c00000000000000000000000000000000000000000000000000000000000000000000000000000000fff6000000000000000000000000000000000000000000000000000000000000000000000000000000000efb0ae0000000000187c76005685d564f000140812088b55c00562e81208000180a21002c15e00000e007bd8000000000000000000000000000000000000000000000000000000000000000000000000000000051eec000000000000000000000000000000000000000000000000000000000000000000000000000000007e76000000000000000000000000000000000000000000000000000000000000000000000000000000021e3b000000000003010007473002ad5575048000e060025562b057ab8160a048200e0659ac80000001200fed8,
    0x2b013d3c2d166b2a980000001d1cc0000004701208038180a0458ac15e0000838000c0582952b65a800008803f1e0000000000000000000000000000000000000000000000000000000000000000000000000000000307f70bf5f06706170b0540030002fd7cbd5e5ac38000000000a80000034000005c003261305800000c61b37b8572b4000000000003b002b42eab000180a045f8f124ae002b190090001c0c050880160af000007003ddc000000000000000000000000000000000000000000000000000000000000000000000000000008896f6e000000000000000000000000000000000000000000000000000000000000000000000000000005c05e37000000000000000000000000000000000000000000000000000000000000000000000000000000000feb800000000000000000000000000000000000000000000000000000000000000000000000000000002be5c000000000000000000000000000000000000000000000000000000000000000000000000000000013d2e000000000000000000000000000000000000000000000000000000000000000000000000000000002f170000000000000000000000000000000000000000000000000000000000000000000000000000000057f38,
    0xd5bfc00000000000000000000000000000000000000000000000000000000000000000000000000000006befe0000000000000000000000000000000000000000000000000000000000000000000000000000000367bf00000000000000000000000000000000000000000000000000000000000000000000000000000001b31f800000000000000000000000000000000000000000000000000000000000000000000000000000000bf7c000000000000000000000000000000000000000000000000000000000000000000000000000017801d3e0000055404120812000009558801141a0c8002e001930982c05f81c0c000200c0000572b400000435f1f000000000000000000000000000000000000000000000000000000000000000000000000000000000ff78568000152018083c3a39a3d56aa0000000000a0c000bf002f5780800000000001ac15e00000003023dbc00000000000000000000000000000000000000000000000000000000000000000000000000000000bc5e00000000000000000000000000000000000000000000000000000000000000000000000000000000a7cf0ac55aa95e09040900079002c560cc0d86800000029d8600608000e0602800000000000000000021b3678,
    0xbfd2000000000000000000000000000000000000000000000000000000000000000000000000000000005f69000000000000001b001500000000000f0e0006e534dadc2400000000000088405800000000000740c7148000000000000000000000000000000000000000000000000000000000000000000000000000000017b2400000000000000000000000000000000000000000000000000000000000000000000000000000000be9200000000000000000000000000000000000000000000000000000000000000000000000000000000fff1160af0001408030f8ec00ad562adb40000000403c492b95aac1e02c14090000046b35900000002c00fb88ac000000a040187c769156ab156c70000000201e02d5cad561ec0e0000000001f57ab95a000006007ec4000000000000000000000000000000000000000000000000000000000000000000000000000000027c622e571840c05c2c320029180bf00000000000048221060b017eba0004c2411080b000bb5d00000e814e91000000000000000000000000000000000000000000000000000000000000000000000000000000004f88800000000000000000000000000000000000000000000000000000000000000000000000000000003fff8,
    0x23db6000000000000000000000000000000000000000000000000000000000000000000000000000001814f1b00000000000000000000000000000000000000000000000000000000000000000000000000000000bf79800592c5a8040187c7600482b156080e00000001aac188c30000000000000000095b2d40000001e05fdcc5e8000000000003e3b3a24000ab1187000000000068c46180182180b8002a14000017ebe00002302ff66000000000000000000000000000000000000000000000000000000000000000000000000000000026fd3000000000000000000000000000000000000000000000000000000000000000000000000000000013769800000000000000000000000000000000000000000000000000000000000000000000000000000005fa4c00000016e010043a393923954a9098002c150a0c176bf5f2f400110803c001b000000000000031021fc6000000000000000000000000000000000000000000000000000000000000000000000000000000017f63000bb6b86c34362922c0000615ec1e1c0000000355bb1186c26080000000a04c5ebf5f2f40000840c7dc8000000000000000000000000000000000000000000000000000000000000000000000000000000017f64,
    0x59ac8000c058284c424c2d0000000034180b1390d32b55a000000006830160a132d96a00000011011f1e00000000000000000000000000000000000000000000000000000000000000000000000000000000fff70000000000000000000000000000000000000000000000000000000000000000000000000000000097bb8b5038180a000000000005680028000000036375e000000000000040100000180b552a56c00002a05bedc00000000000000000000000000000000000000000000000000000000000000000000000000000000fece00166b200010061f1d9d120ac55800000b050004a980683000b1000381a0c05800000000000008807fa700000000000000000000000000000000000000000000000000000000000000000000000000000000b7e38000000000000000000000000000000000000000000000000000000000000000000000000000000043fec042b1565c0180160000023c00aa00000001b0d0d800b700000000003818000401ac15eae00000302fdf6000000000000000000000000000000000000000000000000000000000000000000000000000000013f7b000000000000000000000000000000000000000000000000000000000000000000000000000000034fdd800000000000000000000000000000000000000000000000000000000000000000000000000000013ff6c,
    0x1ffe900000af3c2500000000007a0057800014e0e000a870462a000000000000000000000b300000022819f748000000000000000000000000000000000000000000000000000000000000000000000000000000147da400000000000000000000000000000000000000000000000000000000000000000000000000000003ff92000000000000000000000000000000000000000000000000000000000000000000000000000000033dc9000000000000000000000000000000000000000000000000000000000000000000000000000000007f6480000000000000000000000000000000000000000000000000000000000000000000000000000000973240b56ab16cb5038180a211e80000ae56b240035289b40000005601208000000000000341800007e05be9200000000000000000000000000000000000000000000000000000000000000000000000000000002de4900000000000000000000000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000000000000000000000000740a7ef8c400002dc02008747272472a95200000002a14098497ebe5e8002210078700000002e000000062043fbc,
    0xbf7900000000000000000000000000000000000000000000000000000000000000000000000000000007dfdc80000000000000000000000000000000000000000000000000000000000000000000000000000d40a7ce4ae56ab190e4804700e0602800009357ab80176289b400a56083c1208038000000002c15e00015e053a720000000000000000000000000000000000000000000000000000000000000000000000000000290f7fd930d84de000401e2b0027572b85bb4c00000a8c400a35faf97ad90003c381b0d0d970b700000018811eec8000000001ec090000000000000000af0000262002398c040f1d00000190c00000000030400034c05fb64ac000000000005cc0e06028847a9357ab95ac9000000000004e40e0602800060257ab95a00015602f9b200000000000000000000000000000000000000000000000000000000000000000000000000000002bf99000000000000000000000000000000000000000000000000000000000000000000000000000015801ecc800000000000000000000000000000af572b5920022180120f2080000190c05c2cc36130400034c0afa64b507034180b13a696cb55a2cd9eeb83830160a0000130b4002c8120007034182858ac16c02e10a067932,
    0x27e73000000000000000000000000000000000000000000000000000000000000000000000000000001801fd980000000000000000000000000000000000000000000000000000000000000000000000000000000c7ccc00000000000000000000000000000000000000000000000000000000000000000000000000000003fffa000000000000000000000000000000000000000000000000000000000000000000000000000029003fbd2b95aac000000000001c91caa0000000000005060a3000017abc04800000000000000057800002810fee96600000004e432f8012eb3678030a0c0589c867c4c2d16609758381a0c058284c00002d0044214047a7400005f4222d24801029d5c871e21a0c8d400005330982170793c361a0c860003300309824ba0b205bd9a00000000000000000000000000000000000000000000000000000000000000000000000000000000ff4d00000000000000000000000000000000000000000000000000000000000000000000000000000000fffc800000000000000000000000000000000000000000000000000000000000000000000000000000043f7e40000000000301078747300000011f050241007030880000582bc00000401c0c05592c56000000e013df2,
    0x1ffff2e8000000298200f0e0e0a8005c2dd8800000cc00000028c00000000000000000000bc0d00002b810fef968b3591f5320a0482000000000000b000000664f35a1d46000000000000000000005b03400012c0bfe7c000000000000000000000000000000000000000000000000000000000000000000000000000000007fde00000000000000000000000000000000000000000000000000000000000000000000000000000001ffcf000000000000000000000000000000000000000000000000000000000000000000000000000000001ffb8000000000000000000000000000000000000000000000000000000000000000000000000000000087f9c00000000000000000000000000000000000000000000000000000000000000000000000000000003fff6000000000000000000000000000000000000000000000000000000000000000000000000000000027f7b00000000000000000000000000000000000000000000000000000000000000000000000000000000fff9800000000000000000000000000000000000000000000000000000000000000000000000000000000fbcc000000000000000000000000000000000000000000000000000000000000000000000000000000017ee6]

def record (i : ℕ) :=
  ((records[i/12]?).getD 0 >>> (337*(i%12))) % (2^337)

private def moves : List ℕ := [
    0x5503290a9042e82115216290b94850a42b410aa084d043082125208a0851042c8210680a850c948641431521a1005548661430551229089484ca4235218290c5483e762f000000000000000000000000000000000000000000000000000000000000000000003f0329034fc0e7e0552078403d4816a40e000000000000000003d00a901000007600,
    0x0,
    0x6603c893648e8cc3a6a26c21d278b476745519291e20c9a1876551e291dd54e49838680c158c8909a484c220c1001cac4c44175513159c9d0b456665527158f12cda26305505b397548ccb2656a25a918554b6765ea119a91a9d04ca46b551fa919148ce9837550ba91d844e87e756a26100e954cc187555141f13d48b4a4583d18030e01440760e,
    0x5500ce0699060c8116a244e12a704126575518218fdd09c863c551aa190d0c928635680b291cd48e4a4716a25410b954cea474550fae1ba70db38685524a91c154d8762b5507a19050c98863a6a23a19150c968637a11a219020430863d5521a19110c9486365508a1909487886395221a1919487e86385516218f90c9a863b3d1aa90e10c907610,
    0x0,
    0x0,
    0x0,
    0x0,
    0x5503cf1428ce8cc3c5528421c278b27670a117079920c941e70551d209dc3cc27638550e3b9da8ce6aa7c221e90048b4d6443c55129ba01d0ceaa7e5526101e414b876319f062392e8cd612685529a01491c828e4fa113049a9d06612675520a39a424d6983e550a841103c5c1e3108230410c208a1e38a1139f06c1c4c8e213d078305014187604,
    0x9d01b288a746eb2235527c21c9687cca6ea111ca20dd07eec7e551bad98a8cc4983f550dc12028cd4aa7b6a29410b68cd2447255109f1ee8cceaa7d5525902028cd076229f05b397e8ccaf066552a9017d54c0766aa11211955d016ec25552296180b08a98405509d020a8cc8aa7a6a2a101528cc67678a112891aa8ccc9c7f55238319014809413,
    0x5504bc8b098aecc3d79153c8ade450f22ea1151b9520c906e50551e93158dca47646550ebb834dc34481c220490008dc186e075513bc8b4dc406e25370c1b849e4526e15550633984dcd0b26b55293d9bd54b87661a1141b97dd03eec5955201b988dcb89845550c1b910dc946e4c371e900d8dc806e3aa114a4949ecda925c3d1a0890d2452220f,
    0x55014885a4856c812932449926703f264aa115b2189d0932870551b2d95a50de9843550d3d9c68cdcf673552bc10ad54d0f67455103d9ca70d9386755253d9c28cda762e9f06b39828ce33e76552a1018954be7664a11611982042cec505522102048cc2984455092aa068ce0aa79552b1015954c47677a1169f1a68ce4aa803d21a51dc14a47614,
    0x5502c894554eab2396a1dc21cd54b07671a118b61ea0c988279551cad9e554e2763968093b9ce8cecbe796a1e9007154d65a4c5511af9edd0ccbe7a6a1e2f9f014d026315506b396d54ecb2716a20a017154ba7658a119229fdd0645c7355213620154e6983b6808a41c4fc747e396a1d1013154ca767555151f084409a0e513d08830c414347605,
    0x9d023288674713a316a1f4999d949f26685518bf9f9d078ec7c551c4e9c154e0983c6809c89fe8cf0d07a6a201009554d444665511329f5d0e48a7b6a1fb61f954dc76239f07b3971fc74fe4c6a22bf96554c2766b7f0abf895fc0eec1c55233f9408c5c983d550a22a028cee8a796a221014154c82a7655170919c94e84a736a21831c014949412,
    0x5504488ee48bccc3b5528c21c678b07673a1114ba0a0c969c80551dada068cbe7642680d3b90a8cbb0073801540035dc824432a110bca028cb7347f5526c01da8cb826329f052f17a8cb0b2586a27af18578b0bc5da10faf17dd050bc5c551f2f1828cb29841550b4ba068cc27e716a28101128cc07676a1101f12e8cb4bc5b3d16089112450760d,
    0x550048822481cb205930ccd05a6815261a9417b108e506128315b082d8498856b611550ccd0ee549f2a519a24410b2687d344d9a0f2e0897040b82155244a941703e762a9f073116258eab2756a1bb11ad54bcc465a11840999d02eec4c6a1c4b1d954e8983a55082e8ed7470ba395d1b2e8f5746eba3a5515891a188e8c4715d1aae8f014ae9411,
    0x37728536429be14d30a7105358ddb814d00a718535c29ba14d137699bb5429b46ece0a720536029bc14d20a709029429b614cf375e9bb18dd806eb70a7005350dd625ecd00000000000000000000000000000000000000000000000000000000000000000000374f84270213a6e9a084f0426cdd2810990000000000000000037458322800006e85,
    0x0,
    0xccb865e43310196a0fbc9058032fe63600fad87c9886301f500cc6065b83e8a195d248007b603d9648fd22541023891fc44a70cc9065c833041963247f87bb4166e5ecf379a9bd5cdea86f3037a59bd34de546f4737a09bd08860c6f3d37901bc88de6e6f1b2dca065d4330a5b660cc7103acb65e635f378a03c481e266f102d70033a415625a99,
    0x37cc065e83312196b0cc8065c0330063620cc9865d08708196537c6865bcc2f8635e0cca865dc330c196822b81035832fa196037c0065ccdf0619642fc5065b0c2f65ed00ccb065e0330e19690cc79048c32fc636123a311d0c858847440cc5865b48e8a094737b59bdd8dee66f6737b79042cdec8635d2ec8865c433025d2837af03574b9b45ece,
    0x0,
    0x0,
    0x0,
    0x0,
    0x2bcb856902b4a578c1bd2105b0aefe636c1bd18de7c867637a22bb515db8c302575d24cf08dd446ac499d2277102886f3844ed2b9a15d28ae80571f2fc710664ae265ed4099a84cb82662132a099984cb026601328099a04cb485f813292c9904cac265e09102b72043d421ec56d22b7b843d0ad7856e9075e83aec1d7858ba2b4f15a901528568a,
    0x37eb05f3c2fa417cb0be9906182fa263650bea1073486e861c937e88aee0c2fa63640bea85f38878a17ca22a890320bfa0455037e59bf30877061c82fc59068816c85ed125da0861c42f04bb110ad10464976421442384883288556470825d99069841fc093d37e20470823866fc122d81041cdf7e63632ec903e8087385d2906900347cb9b608b7,
    0x26870db886dbe4d0c1b6c8db409a1a36d61b660dae46d6a36c81b86134286d884d0b24568da706d3048ac22481021c6d56368e1b848dc106e0637071b540da886e0c36a51bda0deb06f5637b21bd5105206f62636d23d389548860637a61bd8106b8c30409221b800dbd46de636fd1b771039c6df836eb07a083cfc1e805d2b2d7096bd015805a9b,
    0x28df0de546f2651ba1bc810628a37863701bc48ddf486f8378628de946d4c308636f1bbd0dda06eca377722b1103406ee837601bde146d8877651b81bb80ddb0c3065ed61bae0dcc46e5c37581b93904706eaa3723238d0dc44856a37191ba88dd206e30094d1bdd146dc6f6c51b922da904286f70636e1ba30dcf86e765d2c06b7835b8b9ba5ed5,
    0x37f119f782bc067dd0af0905dcdfbe636823ed1071886aa61ca37ee906e4c2fc636724dd08ddc46b049b92286102b0476422fd07e583f2887625bc12fc61067416545ed22ccb04eac2758597e2cd6904f8b2d2637123d18954c85e659a02c99964fcc30a591208b5845a022d25b6708b5103f4b66063662c7196414b1ec58bb066983348b13a5a9a,
    0x27ee0df506fa64fda1be9105f49fb663741be79072486ca61cd1bed8aed8c30c637324e38df08878049c62293902e46f8a45261bed10764876c61cc2fc79067c16e65ed725ae12d5096ae4b5525ac9044496b02143236611b24853046ca25ad12d488d9609422cea8476087ae59ca22d510410b386637225ad92d4c96ac5d2d06a583528b9bc08c6,
    0x26f20df846fc001e122ef105a09bc6637723e790708865c47ce2df0906dcc30e637624bd125d846ae4977226c9027092f044d82dea1076087565bc224bc925d416a85ed837f299f8087c667df22ed90560bbbe636923de09554861a25b106e8906c8c2fe09302dca96edcb7585b6822d2103d4b662637507c003df81efe5d2a2d7116bd4b9b85a9c,
    0x37f599f90cbcc67e231f410654cbca637a23f510750872661cf31f38aee8c312636b24f41078487a65fde22c810388bfa4637930f48a768537861cb2fc817e90c3005ed925f319f8c87c001e022e9104c4bbc0637823c48955085be47872ee9906b08f10095737f399f844fb65fdd22de89c30bfa2636a2ec9976ac874a5d2e2fc683630b9be5ed3,
    0xab599d882aca675e0ab4055802ac862d00ab499d84868805472bb399d74c25062ce0ab519d8046a0155d227e9029c2ac662cf2b9815d1cae7a571b2fb319d7cae205e99095e84ad4257212b1095d84acc256e62af095e04ad0257012b02a5d04ac8256c54ae08698434021a256ce08690433cad6e62cd074a03a481d2654912b4d03264a9105685,
    0xb9a99c682e4e67140b9705c602e4062b50b9885c642e4617110b9519c4cc23862b10b9999c642e4a17120b961030c2e3c62b40b9819c482e4417100b9405c54c2365e920b9a19c602e4c17130b969045c2e3e62b3237e0830c854c46fa0b9499c588df662b22a9919c442e4867100b9589be8aa3a62b00b9799c542e425d0f068819c3cb96c5e91,
    0x26dd19dc03f0c676f0fbb87d809b7062d60fac07c8c3e32054d26dc99db8c25862d5248607b583d90490b225607a383e0e1ea50fd919db43f4c05220f7e87bacc2565e9b09e599d94cb92676409e510540af9062d123d8895108610053d2be099d8cc25204b72dc619db03f445b5d22ce903b4b63e62d4079503ca01e5205102d6916ba4b9745a8a,
    0x35f119de8cb9e676b31ef19de4cb9662d90cf019de0870e055731ee99da8c25c62d30cf099ddc879c677622bb90360bf8462d835ef99da4536205302fb419dd4c2545e9c25ed19dd0cb9a677322e310498cb9862d723aa8950c859405422ee519dc8c25a04c635ee99da0cb94676722dc89bf4bf8262d22ebf19dc4bb405d122fb399d98b9765e9a,
    0x35e219c9ccb8067200ae119c98cb7e62b90ae199c94869e672435e099c7cc23c62b724d819c8c469e6722228388a98935e62b835df99c78875e671d2fb199c84c23a5e932cc919cec273e673709d0104e8b2c662be23ce19ce485d867382c94964d8c24204b2089019c70223c671b088f903ecb63a62b62c6d83bbcb1e058b0065b832d8b1265a88,
    0x27da19d183b1e67410ec399d149f6062c40ebc19d1086c2674327d899d00c24662c00ead074b03a4a6742228c902d03a9e62c327d919cfc9f5c052b0ea2074e4c2445e9625848737439ae4b060e65072cc960e62c2235587258851e46aa258407408394c62c127d999cf83b52673d22d309be49f5e62bf0e7f073c439d81cfa069e99cf0b9705e95,
    0xdea99d44cb8a674b0de719d40378662c823e299d3c864a674e0de519d28c24a62c624a892534929c674d22641025c929e44c72de819d248752052424a812530c2485e9735e599cb8cb84672a35e619cb4cb8262bb23dc19cb04a0e672b2ee419ca4c23e62ba2dc599d20b750674722d1103c8b63c62c507b219ca01ec65d102d6896ba0b96e5a89,
    0x35eb19d70cb8e67350de799d6ccb8862cc0de919d68871e67590de599cd0c24e62bd0de999d60378a675722c310378bf8062cb0de899ccc536067322fb299d58c2405e980dea19d54cb8c675422e6904b4378462ca23ba0950885ae05432ee499d4cc24c62c935e899cc4cb86673013dc09bf0bf7e62bc2ebe99d48bb3e5d112fb219cbcb9725e94,
    0x9c019df026fa597b09bf10514b2c862da09bf8951485fc05372c95164dcc25e04b100000000000000000000000000000000002c6e03b681db658b1000000000b1280000,
    0x35f299e24cba4678031f010620cba262df23f199e1c86f0055431ef99dfcc26262dc24ed99e18438a057322ac1032cbf8662de2cef99df85364052a2fb499e14c2605e9d25de19e1042e8678310aa88460437062dd2386883104156210610d899e0841f804c008e899df4cba0056422d909bf8b37e62db2ebf99e0443385d130698034bcb9780494,
    0x0,
    0x0,
    0x35f399e40cba6678d31f0905e40ba262e211ed99e3c86b4054b2dee99e30c26604d324de88dc046a2056f118608aa0476062e12de899e2c876605202fb519e38c2645e9e000000000000000000000000000000000000000000000000000000000000000000002dc699e2823165b5e08c6103fcb64062e0000000000000000002d698338000005a8b,
    0x0,
    0x2ef499e4ccba8058012ed1056c0b9662e312de095184a1205412ee599e48c26804bd00000000000000000000000000000000002ec019e441f245d14000000000b97a0000,
    0x35f58000000006798000000000cbac00000000000000000000031f119e5c000062e5000000000000000000000000000000000030f299e5853680535000000000c26a0000000000000000000000000000000000000000000000000000000000000000000000002ff399e54cbaa056b13dd09c00bf8862e4000000000000000002fb599e5000005e9f,
    0xaa30550475ba153b1d96054f85a0c15370aa2054fc752c15390aa1054f475e260ef0aa2855007566153a115a113e4760407360aa195cac755457381d9c97cf075f406b009541b278254a12a2095304a8cd9366c9936539b290751a12a1364b9b24cd9426ca0086204300758410be0861842fcad8256b207471b228d91a6c8c064b15a54d90c6c84,
    0xb801b39075c216ee0b7e05bccd9c26ce00b7e85bd4753616eb366f1b36c75e860e70b7f05bd8757016ec0b7d05bc42df016e8366c1b348514a6cd40b7c85bbcd99e6ccd367f9b3dc759e16ed367d85bc8d9e816e9106785bd0750c20a136791b3c075cc60e636659b2f0758e6cc536619b2fcd9706cb636769b3a475426cea365a1b2c0d9cc5ca0,
    0x1dc89369c75b41f811d9407dc45a0607820f9407d4875241f151da91369875de60f10f6d1240c755e1ebe0f49112a4760249021db88c69875523b9b0f7787be475f206bf1dc78c6c075ae659f1d928eea45a0e07631db091eb8751e24ec1da78eebc75d860f01dc096e08757c3ba11d8a9166c5a045b16079183c88754c0f21067896afc15700693,
    0x1dcb0c6d075c665a31d998eeb45a1207921db48c6b0753a43851dad0eecc75ec60f31dbf0c6ac75763ba01d89115c4760a07531dbc0c6c85156299c1d9f97cf875fc06db1dc58c6a875a265a21d8f0eea05a08077223a391d20751242c51da48c6a475d060f21dc38c6c4759465a0138c89e98761007291db6975b475463b9a1da217cf475f05ca3,
    0x36ad9b4d075bc6d561d969b54c59f86d2f36a81b528752e434c36969b4a475e460e836a29b50075682339115988c0859f26d3c36931b47c514c6d211d9d17cd875f606b61dc71663875a865991d9084e6859d6595f1daf91e64751842ea1da61648475d460ea088c1b44c758611151d8b9b45859f46d0f077596350514258ea0659832c81542588c,
    0x1dca13e7875c01d8e1d978761459dc078e1db3075d47532435f1dab13e7059d260eb0e9787558756c1d211d879145459d0074c1dba93e7451444f991d9e17ce459da06d40e7012bb8759a1cd40e5b0731495ce4aeb0e4c91a887508428c257412bb08d4046a11dc28c670758a4f9a138a93e6c59d80721257492bb475404aea069c97ce095cc5ca1,
    0x1dc90c68c75b6659c1d948c68059e607851db18c67c752643211da986e8075e060ec249b924ec756049381159112f859de49391db90c68851461b9a1d9b124e859e406c536bc9b5a875b06d751d931b5c859fa6d6612b01b5b8491c24eb1da81b58c75da60e91dc116e04757e659b1d8b1168459e25b1507b01b574754e6d5f068116af8159e0699,
    0x1dcb9b65c75c8659e1d9a06e8c5a006d941db506e90753c438e1dad9b64875ee60ee1dbf86e9475781b9c1d899160459ec07561dbc9b63051506d8e1da017cec75fe06e01dc60c69075a4659d1d8f86e8859ea07751dae91db0751442d41da506e7c75d260ed1dc41b5fc75966d85138c1b60859fc072f1db7175b075485d991da297cdc59e85ca2,
    0x9b804dbc75ac136c1d9184db47616075d1db004db8751c24ed2ca69648875d606e90000000000000000000000000000000000076b16354754a0ed40000000001536068a,
    0x1dca8c6e875c465a41d988eeb05a18078c1db40eedc753843751dac0eec875ea60f51dbe8c6d875723b9f1d88915487608074a1dbb8eee475583b9d1d9f17cfc75fa06d21dc512ed475a0216c1d8e085207614076e106811c28750e20a21da40eeb875ce60f41dc30c6e075903ba21d8c8ee98760e071f1db6175b875443b990696034ac15e85ca4,
    0x0,
    0x0,
    0x1dc98c6f075be3ba51d970eeac761a077f1db28eed8753043561daa8eec475e660f61dbe0eeec756a233b115a88c0c760607401dba0eee075563b9c1d9d97d0075f806bc000000000000000000000000000000000000000000000000000000000000000000001dc216e0c758811811d8c04608760c071300000000000000000066e96b0000000000,
    0x0,
    0x1dc80eef475b23ba41d938eea87618076a1db10eed4752024ee1da88eec075dc60f700000000000000000000000000000000001db8175bc75500f8e00000000015c2069e,
    0xeef800000000000000000761c0797000000000000000001dae0eed00000000000000000000000000000000000000000001dbd0eee8755a3b9e000000000760006e4000000000000000000000000000000000000000000000000000000000000000000001dc48eef075983ba31d8d0ee9c76120734000000000000000001da317d0400000000]

def move (t : Fin 4) (k : ℕ) :=
  ((moves[16*t.val+k/64]?).getD 0 >>> (17*(k%64))) % 131072

def headD (t : Fin 4) := decide (t.val ≠ 0)
def first (t : Fin 4) : Letter := if t.val < 2 then 0 else 1
def second (t : Fin 4) : Letter := if t = 3 then 0 else 1
def third (t : Fin 4) : Letter := if t=1 then 1 else if t=2 then 0 else 2
def prefixWord (t : Fin 4) (tail : Word) := first t :: second t :: third t :: tail

def verifyRep (i : ℕ) := checkRep i (record i)

def verifyMove (t : Fin 4) (k : ℕ) :=
  let z := move t k
  checkMove (headD t) (prefixWord t (spell (headD t) (second t) 10 k)) (record (z%512)) z

end Fourteen.Labels
end

section
namespace Fourteen.Labels

abbrev Pass (f : ℕ → Bool) (s n : ℕ) := ∀ i : Fin n, f (s+i.val) = true

lemma Pass.join {f : ℕ → Bool} {s t m n : ℕ} (a : Pass f s m) (b : Pass f t n)
    (h : t = s+m) : Pass f s (m+n) := by
  intro i
  by_cases hi : i.val < m
  · exact a ⟨i,hi⟩
  · have hb := b ⟨i.val-m,by omega⟩
    change f (t+(i.val-m)) = true at hb
    rwa [show s+i.val=t+(i.val-m) by omega]

lemma Pass.all {f : ℕ → Bool} {n : ℕ} (a : Pass f 0 n) (k : ℕ) (h : k < n) :
    f k = true := by
  simpa only [Nat.zero_add] using a ⟨k,h⟩

end Fourteen.Labels
end

section
namespace Fourteen.Labels

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit0Box : PLift (Pass verifyRep 0 3) := ⟨by decide +kernel⟩
private theorem orbit0 : Pass verifyRep 0 3 := orbit0Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit1Box : PLift (Pass verifyRep 3 3) := ⟨by decide +kernel⟩
private theorem orbit1 : Pass verifyRep 3 3 := orbit1Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit2Box : PLift (Pass verifyRep 6 3) := ⟨by decide +kernel⟩
private theorem orbit2 : Pass verifyRep 6 3 := orbit2Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit3Box : PLift (Pass verifyRep 9 3) := ⟨by decide +kernel⟩
private theorem orbit3 : Pass verifyRep 9 3 := orbit3Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit4Box : PLift (Pass verifyRep 12 3) := ⟨by decide +kernel⟩
private theorem orbit4 : Pass verifyRep 12 3 := orbit4Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit5Box : PLift (Pass verifyRep 15 3) := ⟨by decide +kernel⟩
private theorem orbit5 : Pass verifyRep 15 3 := orbit5Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit6Box : PLift (Pass verifyRep 18 3) := ⟨by decide +kernel⟩
private theorem orbit6 : Pass verifyRep 18 3 := orbit6Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit7Box : PLift (Pass verifyRep 21 3) := ⟨by decide +kernel⟩
private theorem orbit7 : Pass verifyRep 21 3 := orbit7Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit8Box : PLift (Pass verifyRep 24 3) := ⟨by decide +kernel⟩
private theorem orbit8 : Pass verifyRep 24 3 := orbit8Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit9Box : PLift (Pass verifyRep 27 3) := ⟨by decide +kernel⟩
private theorem orbit9 : Pass verifyRep 27 3 := orbit9Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit10Box : PLift (Pass verifyRep 30 3) := ⟨by decide +kernel⟩
private theorem orbit10 : Pass verifyRep 30 3 := orbit10Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit11Box : PLift (Pass verifyRep 33 3) := ⟨by decide +kernel⟩
private theorem orbit11 : Pass verifyRep 33 3 := orbit11Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit12Box : PLift (Pass verifyRep 36 3) := ⟨by decide +kernel⟩
private theorem orbit12 : Pass verifyRep 36 3 := orbit12Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit13Box : PLift (Pass verifyRep 39 3) := ⟨by decide +kernel⟩
private theorem orbit13 : Pass verifyRep 39 3 := orbit13Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit14Box : PLift (Pass verifyRep 42 3) := ⟨by decide +kernel⟩
private theorem orbit14 : Pass verifyRep 42 3 := orbit14Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit15Box : PLift (Pass verifyRep 45 3) := ⟨by decide +kernel⟩
private theorem orbit15 : Pass verifyRep 45 3 := orbit15Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit16Box : PLift (Pass verifyRep 48 3) := ⟨by decide +kernel⟩
private theorem orbit16 : Pass verifyRep 48 3 := orbit16Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit17Box : PLift (Pass verifyRep 51 3) := ⟨by decide +kernel⟩
private theorem orbit17 : Pass verifyRep 51 3 := orbit17Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit18Box : PLift (Pass verifyRep 54 3) := ⟨by decide +kernel⟩
private theorem orbit18 : Pass verifyRep 54 3 := orbit18Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit19Box : PLift (Pass verifyRep 57 3) := ⟨by decide +kernel⟩
private theorem orbit19 : Pass verifyRep 57 3 := orbit19Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit20Box : PLift (Pass verifyRep 60 3) := ⟨by decide +kernel⟩
private theorem orbit20 : Pass verifyRep 60 3 := orbit20Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit21Box : PLift (Pass verifyRep 63 3) := ⟨by decide +kernel⟩
private theorem orbit21 : Pass verifyRep 63 3 := orbit21Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit22Box : PLift (Pass verifyRep 66 3) := ⟨by decide +kernel⟩
private theorem orbit22 : Pass verifyRep 66 3 := orbit22Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit23Box : PLift (Pass verifyRep 69 3) := ⟨by decide +kernel⟩
private theorem orbit23 : Pass verifyRep 69 3 := orbit23Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit24Box : PLift (Pass verifyRep 72 3) := ⟨by decide +kernel⟩
private theorem orbit24 : Pass verifyRep 72 3 := orbit24Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit25Box : PLift (Pass verifyRep 75 3) := ⟨by decide +kernel⟩
private theorem orbit25 : Pass verifyRep 75 3 := orbit25Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit26Box : PLift (Pass verifyRep 78 3) := ⟨by decide +kernel⟩
private theorem orbit26 : Pass verifyRep 78 3 := orbit26Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit27Box : PLift (Pass verifyRep 81 3) := ⟨by decide +kernel⟩
private theorem orbit27 : Pass verifyRep 81 3 := orbit27Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit28Box : PLift (Pass verifyRep 84 3) := ⟨by decide +kernel⟩
private theorem orbit28 : Pass verifyRep 84 3 := orbit28Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit29Box : PLift (Pass verifyRep 87 3) := ⟨by decide +kernel⟩
private theorem orbit29 : Pass verifyRep 87 3 := orbit29Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit30Box : PLift (Pass verifyRep 90 3) := ⟨by decide +kernel⟩
private theorem orbit30 : Pass verifyRep 90 3 := orbit30Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit31Box : PLift (Pass verifyRep 93 3) := ⟨by decide +kernel⟩
private theorem orbit31 : Pass verifyRep 93 3 := orbit31Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit32Box : PLift (Pass verifyRep 96 3) := ⟨by decide +kernel⟩
private theorem orbit32 : Pass verifyRep 96 3 := orbit32Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit33Box : PLift (Pass verifyRep 99 3) := ⟨by decide +kernel⟩
private theorem orbit33 : Pass verifyRep 99 3 := orbit33Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit34Box : PLift (Pass verifyRep 102 3) := ⟨by decide +kernel⟩
private theorem orbit34 : Pass verifyRep 102 3 := orbit34Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit35Box : PLift (Pass verifyRep 105 3) := ⟨by decide +kernel⟩
private theorem orbit35 : Pass verifyRep 105 3 := orbit35Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit36Box : PLift (Pass verifyRep 108 3) := ⟨by decide +kernel⟩
private theorem orbit36 : Pass verifyRep 108 3 := orbit36Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit37Box : PLift (Pass verifyRep 111 3) := ⟨by decide +kernel⟩
private theorem orbit37 : Pass verifyRep 111 3 := orbit37Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit38Box : PLift (Pass verifyRep 114 3) := ⟨by decide +kernel⟩
private theorem orbit38 : Pass verifyRep 114 3 := orbit38Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit39Box : PLift (Pass verifyRep 117 3) := ⟨by decide +kernel⟩
private theorem orbit39 : Pass verifyRep 117 3 := orbit39Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit40Box : PLift (Pass verifyRep 120 3) := ⟨by decide +kernel⟩
private theorem orbit40 : Pass verifyRep 120 3 := orbit40Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit41Box : PLift (Pass verifyRep 123 3) := ⟨by decide +kernel⟩
private theorem orbit41 : Pass verifyRep 123 3 := orbit41Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit42Box : PLift (Pass verifyRep 126 3) := ⟨by decide +kernel⟩
private theorem orbit42 : Pass verifyRep 126 3 := orbit42Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit43Box : PLift (Pass verifyRep 129 3) := ⟨by decide +kernel⟩
private theorem orbit43 : Pass verifyRep 129 3 := orbit43Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit44Box : PLift (Pass verifyRep 132 3) := ⟨by decide +kernel⟩
private theorem orbit44 : Pass verifyRep 132 3 := orbit44Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit45Box : PLift (Pass verifyRep 135 3) := ⟨by decide +kernel⟩
private theorem orbit45 : Pass verifyRep 135 3 := orbit45Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit46Box : PLift (Pass verifyRep 138 3) := ⟨by decide +kernel⟩
private theorem orbit46 : Pass verifyRep 138 3 := orbit46Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit47Box : PLift (Pass verifyRep 141 3) := ⟨by decide +kernel⟩
private theorem orbit47 : Pass verifyRep 141 3 := orbit47Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit48Box : PLift (Pass verifyRep 144 3) := ⟨by decide +kernel⟩
private theorem orbit48 : Pass verifyRep 144 3 := orbit48Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit49Box : PLift (Pass verifyRep 147 3) := ⟨by decide +kernel⟩
private theorem orbit49 : Pass verifyRep 147 3 := orbit49Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit50Box : PLift (Pass verifyRep 150 3) := ⟨by decide +kernel⟩
private theorem orbit50 : Pass verifyRep 150 3 := orbit50Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit51Box : PLift (Pass verifyRep 153 3) := ⟨by decide +kernel⟩
private theorem orbit51 : Pass verifyRep 153 3 := orbit51Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit52Box : PLift (Pass verifyRep 156 3) := ⟨by decide +kernel⟩
private theorem orbit52 : Pass verifyRep 156 3 := orbit52Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit53Box : PLift (Pass verifyRep 159 3) := ⟨by decide +kernel⟩
private theorem orbit53 : Pass verifyRep 159 3 := orbit53Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit54Box : PLift (Pass verifyRep 162 3) := ⟨by decide +kernel⟩
private theorem orbit54 : Pass verifyRep 162 3 := orbit54Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit55Box : PLift (Pass verifyRep 165 3) := ⟨by decide +kernel⟩
private theorem orbit55 : Pass verifyRep 165 3 := orbit55Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit56Box : PLift (Pass verifyRep 168 3) := ⟨by decide +kernel⟩
private theorem orbit56 : Pass verifyRep 168 3 := orbit56Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit57Box : PLift (Pass verifyRep 171 3) := ⟨by decide +kernel⟩
private theorem orbit57 : Pass verifyRep 171 3 := orbit57Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit58Box : PLift (Pass verifyRep 174 3) := ⟨by decide +kernel⟩
private theorem orbit58 : Pass verifyRep 174 3 := orbit58Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit59Box : PLift (Pass verifyRep 177 3) := ⟨by decide +kernel⟩
private theorem orbit59 : Pass verifyRep 177 3 := orbit59Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit60Box : PLift (Pass verifyRep 180 3) := ⟨by decide +kernel⟩
private theorem orbit60 : Pass verifyRep 180 3 := orbit60Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit61Box : PLift (Pass verifyRep 183 3) := ⟨by decide +kernel⟩
private theorem orbit61 : Pass verifyRep 183 3 := orbit61Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit62Box : PLift (Pass verifyRep 186 3) := ⟨by decide +kernel⟩
private theorem orbit62 : Pass verifyRep 186 3 := orbit62Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit63Box : PLift (Pass verifyRep 189 3) := ⟨by decide +kernel⟩
private theorem orbit63 : Pass verifyRep 189 3 := orbit63Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit64Box : PLift (Pass verifyRep 192 3) := ⟨by decide +kernel⟩
private theorem orbit64 : Pass verifyRep 192 3 := orbit64Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit65Box : PLift (Pass verifyRep 195 3) := ⟨by decide +kernel⟩
private theorem orbit65 : Pass verifyRep 195 3 := orbit65Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit66Box : PLift (Pass verifyRep 198 3) := ⟨by decide +kernel⟩
private theorem orbit66 : Pass verifyRep 198 3 := orbit66Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit67Box : PLift (Pass verifyRep 201 3) := ⟨by decide +kernel⟩
private theorem orbit67 : Pass verifyRep 201 3 := orbit67Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit68Box : PLift (Pass verifyRep 204 3) := ⟨by decide +kernel⟩
private theorem orbit68 : Pass verifyRep 204 3 := orbit68Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit69Box : PLift (Pass verifyRep 207 3) := ⟨by decide +kernel⟩
private theorem orbit69 : Pass verifyRep 207 3 := orbit69Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit70Box : PLift (Pass verifyRep 210 3) := ⟨by decide +kernel⟩
private theorem orbit70 : Pass verifyRep 210 3 := orbit70Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit71Box : PLift (Pass verifyRep 213 3) := ⟨by decide +kernel⟩
private theorem orbit71 : Pass verifyRep 213 3 := orbit71Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit72Box : PLift (Pass verifyRep 216 3) := ⟨by decide +kernel⟩
private theorem orbit72 : Pass verifyRep 216 3 := orbit72Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit73Box : PLift (Pass verifyRep 219 3) := ⟨by decide +kernel⟩
private theorem orbit73 : Pass verifyRep 219 3 := orbit73Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit74Box : PLift (Pass verifyRep 222 3) := ⟨by decide +kernel⟩
private theorem orbit74 : Pass verifyRep 222 3 := orbit74Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit75Box : PLift (Pass verifyRep 225 3) := ⟨by decide +kernel⟩
private theorem orbit75 : Pass verifyRep 225 3 := orbit75Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit76Box : PLift (Pass verifyRep 228 3) := ⟨by decide +kernel⟩
private theorem orbit76 : Pass verifyRep 228 3 := orbit76Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit77Box : PLift (Pass verifyRep 231 3) := ⟨by decide +kernel⟩
private theorem orbit77 : Pass verifyRep 231 3 := orbit77Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit78Box : PLift (Pass verifyRep 234 3) := ⟨by decide +kernel⟩
private theorem orbit78 : Pass verifyRep 234 3 := orbit78Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit79Box : PLift (Pass verifyRep 237 3) := ⟨by decide +kernel⟩
private theorem orbit79 : Pass verifyRep 237 3 := orbit79Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit80Box : PLift (Pass verifyRep 240 3) := ⟨by decide +kernel⟩
private theorem orbit80 : Pass verifyRep 240 3 := orbit80Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit81Box : PLift (Pass verifyRep 243 3) := ⟨by decide +kernel⟩
private theorem orbit81 : Pass verifyRep 243 3 := orbit81Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit82Box : PLift (Pass verifyRep 246 3) := ⟨by decide +kernel⟩
private theorem orbit82 : Pass verifyRep 246 3 := orbit82Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit83Box : PLift (Pass verifyRep 249 3) := ⟨by decide +kernel⟩
private theorem orbit83 : Pass verifyRep 249 3 := orbit83Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit84Box : PLift (Pass verifyRep 252 3) := ⟨by decide +kernel⟩
private theorem orbit84 : Pass verifyRep 252 3 := orbit84Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit85Box : PLift (Pass verifyRep 255 3) := ⟨by decide +kernel⟩
private theorem orbit85 : Pass verifyRep 255 3 := orbit85Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit86Box : PLift (Pass verifyRep 258 3) := ⟨by decide +kernel⟩
private theorem orbit86 : Pass verifyRep 258 3 := orbit86Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit87Box : PLift (Pass verifyRep 261 3) := ⟨by decide +kernel⟩
private theorem orbit87 : Pass verifyRep 261 3 := orbit87Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit88Box : PLift (Pass verifyRep 264 3) := ⟨by decide +kernel⟩
private theorem orbit88 : Pass verifyRep 264 3 := orbit88Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit89Box : PLift (Pass verifyRep 267 3) := ⟨by decide +kernel⟩
private theorem orbit89 : Pass verifyRep 267 3 := orbit89Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit90Box : PLift (Pass verifyRep 270 3) := ⟨by decide +kernel⟩
private theorem orbit90 : Pass verifyRep 270 3 := orbit90Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit91Box : PLift (Pass verifyRep 273 3) := ⟨by decide +kernel⟩
private theorem orbit91 : Pass verifyRep 273 3 := orbit91Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit92Box : PLift (Pass verifyRep 276 3) := ⟨by decide +kernel⟩
private theorem orbit92 : Pass verifyRep 276 3 := orbit92Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit93Box : PLift (Pass verifyRep 279 3) := ⟨by decide +kernel⟩
private theorem orbit93 : Pass verifyRep 279 3 := orbit93Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit94Box : PLift (Pass verifyRep 282 3) := ⟨by decide +kernel⟩
private theorem orbit94 : Pass verifyRep 282 3 := orbit94Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit95Box : PLift (Pass verifyRep 285 3) := ⟨by decide +kernel⟩
private theorem orbit95 : Pass verifyRep 285 3 := orbit95Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit96Box : PLift (Pass verifyRep 288 3) := ⟨by decide +kernel⟩
private theorem orbit96 : Pass verifyRep 288 3 := orbit96Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit97Box : PLift (Pass verifyRep 291 3) := ⟨by decide +kernel⟩
private theorem orbit97 : Pass verifyRep 291 3 := orbit97Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit98Box : PLift (Pass verifyRep 294 3) := ⟨by decide +kernel⟩
private theorem orbit98 : Pass verifyRep 294 3 := orbit98Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit99Box : PLift (Pass verifyRep 297 3) := ⟨by decide +kernel⟩
private theorem orbit99 : Pass verifyRep 297 3 := orbit99Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit100Box : PLift (Pass verifyRep 300 3) := ⟨by decide +kernel⟩
private theorem orbit100 : Pass verifyRep 300 3 := orbit100Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit101Box : PLift (Pass verifyRep 303 3) := ⟨by decide +kernel⟩
private theorem orbit101 : Pass verifyRep 303 3 := orbit101Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit102Box : PLift (Pass verifyRep 306 3) := ⟨by decide +kernel⟩
private theorem orbit102 : Pass verifyRep 306 3 := orbit102Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit103Box : PLift (Pass verifyRep 309 3) := ⟨by decide +kernel⟩
private theorem orbit103 : Pass verifyRep 309 3 := orbit103Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit104Box : PLift (Pass verifyRep 312 3) := ⟨by decide +kernel⟩
private theorem orbit104 : Pass verifyRep 312 3 := orbit104Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit105Box : PLift (Pass verifyRep 315 3) := ⟨by decide +kernel⟩
private theorem orbit105 : Pass verifyRep 315 3 := orbit105Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit106Box : PLift (Pass verifyRep 318 3) := ⟨by decide +kernel⟩
private theorem orbit106 : Pass verifyRep 318 3 := orbit106Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit107Box : PLift (Pass verifyRep 321 3) := ⟨by decide +kernel⟩
private theorem orbit107 : Pass verifyRep 321 3 := orbit107Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit108Box : PLift (Pass verifyRep 324 3) := ⟨by decide +kernel⟩
private theorem orbit108 : Pass verifyRep 324 3 := orbit108Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit109Box : PLift (Pass verifyRep 327 3) := ⟨by decide +kernel⟩
private theorem orbit109 : Pass verifyRep 327 3 := orbit109Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit110Box : PLift (Pass verifyRep 330 3) := ⟨by decide +kernel⟩
private theorem orbit110 : Pass verifyRep 330 3 := orbit110Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit111Box : PLift (Pass verifyRep 333 3) := ⟨by decide +kernel⟩
private theorem orbit111 : Pass verifyRep 333 3 := orbit111Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit112Box : PLift (Pass verifyRep 336 3) := ⟨by decide +kernel⟩
private theorem orbit112 : Pass verifyRep 336 3 := orbit112Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit113Box : PLift (Pass verifyRep 339 3) := ⟨by decide +kernel⟩
private theorem orbit113 : Pass verifyRep 339 3 := orbit113Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit114Box : PLift (Pass verifyRep 342 3) := ⟨by decide +kernel⟩
private theorem orbit114 : Pass verifyRep 342 3 := orbit114Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit115Box : PLift (Pass verifyRep 345 3) := ⟨by decide +kernel⟩
private theorem orbit115 : Pass verifyRep 345 3 := orbit115Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit116Box : PLift (Pass verifyRep 348 3) := ⟨by decide +kernel⟩
private theorem orbit116 : Pass verifyRep 348 3 := orbit116Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit117Box : PLift (Pass verifyRep 351 3) := ⟨by decide +kernel⟩
private theorem orbit117 : Pass verifyRep 351 3 := orbit117Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit118Box : PLift (Pass verifyRep 354 3) := ⟨by decide +kernel⟩
private theorem orbit118 : Pass verifyRep 354 3 := orbit118Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit119Box : PLift (Pass verifyRep 357 3) := ⟨by decide +kernel⟩
private theorem orbit119 : Pass verifyRep 357 3 := orbit119Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit120Box : PLift (Pass verifyRep 360 3) := ⟨by decide +kernel⟩
private theorem orbit120 : Pass verifyRep 360 3 := orbit120Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit121Box : PLift (Pass verifyRep 363 3) := ⟨by decide +kernel⟩
private theorem orbit121 : Pass verifyRep 363 3 := orbit121Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit122Box : PLift (Pass verifyRep 366 3) := ⟨by decide +kernel⟩
private theorem orbit122 : Pass verifyRep 366 3 := orbit122Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit123Box : PLift (Pass verifyRep 369 3) := ⟨by decide +kernel⟩
private theorem orbit123 : Pass verifyRep 369 3 := orbit123Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit124Box : PLift (Pass verifyRep 372 3) := ⟨by decide +kernel⟩
private theorem orbit124 : Pass verifyRep 372 3 := orbit124Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit125Box : PLift (Pass verifyRep 375 3) := ⟨by decide +kernel⟩
private theorem orbit125 : Pass verifyRep 375 3 := orbit125Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit126Box : PLift (Pass verifyRep 378 3) := ⟨by decide +kernel⟩
private theorem orbit126 : Pass verifyRep 378 3 := orbit126Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit127Box : PLift (Pass verifyRep 381 3) := ⟨by decide +kernel⟩
private theorem orbit127 : Pass verifyRep 381 3 := orbit127Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit128Box : PLift (Pass verifyRep 384 3) := ⟨by decide +kernel⟩
private theorem orbit128 : Pass verifyRep 384 3 := orbit128Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit129Box : PLift (Pass verifyRep 387 3) := ⟨by decide +kernel⟩
private theorem orbit129 : Pass verifyRep 387 3 := orbit129Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit130Box : PLift (Pass verifyRep 390 3) := ⟨by decide +kernel⟩
private theorem orbit130 : Pass verifyRep 390 3 := orbit130Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit131Box : PLift (Pass verifyRep 393 3) := ⟨by decide +kernel⟩
private theorem orbit131 : Pass verifyRep 393 3 := orbit131Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit132Box : PLift (Pass verifyRep 396 3) := ⟨by decide +kernel⟩
private theorem orbit132 : Pass verifyRep 396 3 := orbit132Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit133Box : PLift (Pass verifyRep 399 3) := ⟨by decide +kernel⟩
private theorem orbit133 : Pass verifyRep 399 3 := orbit133Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit134Box : PLift (Pass verifyRep 402 3) := ⟨by decide +kernel⟩
private theorem orbit134 : Pass verifyRep 402 3 := orbit134Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit135Box : PLift (Pass verifyRep 405 3) := ⟨by decide +kernel⟩
private theorem orbit135 : Pass verifyRep 405 3 := orbit135Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit136Box : PLift (Pass verifyRep 408 3) := ⟨by decide +kernel⟩
private theorem orbit136 : Pass verifyRep 408 3 := orbit136Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit137Box : PLift (Pass verifyRep 411 3) := ⟨by decide +kernel⟩
private theorem orbit137 : Pass verifyRep 411 3 := orbit137Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit138Box : PLift (Pass verifyRep 414 3) := ⟨by decide +kernel⟩
private theorem orbit138 : Pass verifyRep 414 3 := orbit138Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit139Box : PLift (Pass verifyRep 417 3) := ⟨by decide +kernel⟩
private theorem orbit139 : Pass verifyRep 417 3 := orbit139Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit140Box : PLift (Pass verifyRep 420 3) := ⟨by decide +kernel⟩
private theorem orbit140 : Pass verifyRep 420 3 := orbit140Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit141Box : PLift (Pass verifyRep 423 3) := ⟨by decide +kernel⟩
private theorem orbit141 : Pass verifyRep 423 3 := orbit141Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit142Box : PLift (Pass verifyRep 426 3) := ⟨by decide +kernel⟩
private theorem orbit142 : Pass verifyRep 426 3 := orbit142Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit143Box : PLift (Pass verifyRep 429 3) := ⟨by decide +kernel⟩
private theorem orbit143 : Pass verifyRep 429 3 := orbit143Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit144Box : PLift (Pass verifyRep 432 3) := ⟨by decide +kernel⟩
private theorem orbit144 : Pass verifyRep 432 3 := orbit144Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit145Box : PLift (Pass verifyRep 435 3) := ⟨by decide +kernel⟩
private theorem orbit145 : Pass verifyRep 435 3 := orbit145Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit146Box : PLift (Pass verifyRep 438 3) := ⟨by decide +kernel⟩
private theorem orbit146 : Pass verifyRep 438 3 := orbit146Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit147Box : PLift (Pass verifyRep 441 3) := ⟨by decide +kernel⟩
private theorem orbit147 : Pass verifyRep 441 3 := orbit147Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit148Box : PLift (Pass verifyRep 444 3) := ⟨by decide +kernel⟩
private theorem orbit148 : Pass verifyRep 444 3 := orbit148Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit149Box : PLift (Pass verifyRep 447 3) := ⟨by decide +kernel⟩
private theorem orbit149 : Pass verifyRep 447 3 := orbit149Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit150Box : PLift (Pass verifyRep 450 3) := ⟨by decide +kernel⟩
private theorem orbit150 : Pass verifyRep 450 3 := orbit150Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit151Box : PLift (Pass verifyRep 453 3) := ⟨by decide +kernel⟩
private theorem orbit151 : Pass verifyRep 453 3 := orbit151Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit152Box : PLift (Pass verifyRep 456 3) := ⟨by decide +kernel⟩
private theorem orbit152 : Pass verifyRep 456 3 := orbit152Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit153Box : PLift (Pass verifyRep 459 3) := ⟨by decide +kernel⟩
private theorem orbit153 : Pass verifyRep 459 3 := orbit153Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit154Box : PLift (Pass verifyRep 462 3) := ⟨by decide +kernel⟩
private theorem orbit154 : Pass verifyRep 462 3 := orbit154Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit155Box : PLift (Pass verifyRep 465 3) := ⟨by decide +kernel⟩
private theorem orbit155 : Pass verifyRep 465 3 := orbit155Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit156Box : PLift (Pass verifyRep 468 3) := ⟨by decide +kernel⟩
private theorem orbit156 : Pass verifyRep 468 3 := orbit156Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit157Box : PLift (Pass verifyRep 471 3) := ⟨by decide +kernel⟩
private theorem orbit157 : Pass verifyRep 471 3 := orbit157Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit158Box : PLift (Pass verifyRep 474 3) := ⟨by decide +kernel⟩
private theorem orbit158 : Pass verifyRep 474 3 := orbit158Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit159Box : PLift (Pass verifyRep 477 3) := ⟨by decide +kernel⟩
private theorem orbit159 : Pass verifyRep 477 3 := orbit159Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit160Box : PLift (Pass verifyRep 480 3) := ⟨by decide +kernel⟩
private theorem orbit160 : Pass verifyRep 480 3 := orbit160Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit161Box : PLift (Pass verifyRep 483 3) := ⟨by decide +kernel⟩
private theorem orbit161 : Pass verifyRep 483 3 := orbit161Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit162Box : PLift (Pass verifyRep 486 3) := ⟨by decide +kernel⟩
private theorem orbit162 : Pass verifyRep 486 3 := orbit162Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def orbit163Box : PLift (Pass verifyRep 489 3) := ⟨by decide +kernel⟩
private theorem orbit163 : Pass verifyRep 489 3 := orbit163Box.down

theorem orbitall : ∀ k, k < 492 → verifyRep k = true :=
  Pass.all (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join orbit0 orbit1 rfl) (Pass.join orbit2 (Pass.join orbit3 orbit4 rfl) rfl) rfl) (Pass.join (Pass.join orbit5 orbit6 rfl) (Pass.join orbit7 (Pass.join orbit8 orbit9 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join orbit10 orbit11 rfl) (Pass.join orbit12 (Pass.join orbit13 orbit14 rfl) rfl) rfl) (Pass.join (Pass.join orbit15 orbit16 rfl) (Pass.join orbit17 (Pass.join orbit18 orbit19 rfl) rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join orbit20 orbit21 rfl) (Pass.join orbit22 (Pass.join orbit23 orbit24 rfl) rfl) rfl) (Pass.join (Pass.join orbit25 orbit26 rfl) (Pass.join orbit27 (Pass.join orbit28 orbit29 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join orbit30 orbit31 rfl) (Pass.join orbit32 (Pass.join orbit33 orbit34 rfl) rfl) rfl) (Pass.join (Pass.join orbit35 (Pass.join orbit36 orbit37 rfl) rfl) (Pass.join orbit38 (Pass.join orbit39 orbit40 rfl) rfl) rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join orbit41 orbit42 rfl) (Pass.join orbit43 (Pass.join orbit44 orbit45 rfl) rfl) rfl) (Pass.join (Pass.join orbit46 orbit47 rfl) (Pass.join orbit48 (Pass.join orbit49 orbit50 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join orbit51 orbit52 rfl) (Pass.join orbit53 (Pass.join orbit54 orbit55 rfl) rfl) rfl) (Pass.join (Pass.join orbit56 orbit57 rfl) (Pass.join orbit58 (Pass.join orbit59 orbit60 rfl) rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join orbit61 orbit62 rfl) (Pass.join orbit63 (Pass.join orbit64 orbit65 rfl) rfl) rfl) (Pass.join (Pass.join orbit66 orbit67 rfl) (Pass.join orbit68 (Pass.join orbit69 orbit70 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join orbit71 orbit72 rfl) (Pass.join orbit73 (Pass.join orbit74 orbit75 rfl) rfl) rfl) (Pass.join (Pass.join orbit76 (Pass.join orbit77 orbit78 rfl) rfl) (Pass.join orbit79 (Pass.join orbit80 orbit81 rfl) rfl) rfl) rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join orbit82 orbit83 rfl) (Pass.join orbit84 (Pass.join orbit85 orbit86 rfl) rfl) rfl) (Pass.join (Pass.join orbit87 orbit88 rfl) (Pass.join orbit89 (Pass.join orbit90 orbit91 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join orbit92 orbit93 rfl) (Pass.join orbit94 (Pass.join orbit95 orbit96 rfl) rfl) rfl) (Pass.join (Pass.join orbit97 orbit98 rfl) (Pass.join orbit99 (Pass.join orbit100 orbit101 rfl) rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join orbit102 orbit103 rfl) (Pass.join orbit104 (Pass.join orbit105 orbit106 rfl) rfl) rfl) (Pass.join (Pass.join orbit107 orbit108 rfl) (Pass.join orbit109 (Pass.join orbit110 orbit111 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join orbit112 orbit113 rfl) (Pass.join orbit114 (Pass.join orbit115 orbit116 rfl) rfl) rfl) (Pass.join (Pass.join orbit117 (Pass.join orbit118 orbit119 rfl) rfl) (Pass.join orbit120 (Pass.join orbit121 orbit122 rfl) rfl) rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join orbit123 orbit124 rfl) (Pass.join orbit125 (Pass.join orbit126 orbit127 rfl) rfl) rfl) (Pass.join (Pass.join orbit128 orbit129 rfl) (Pass.join orbit130 (Pass.join orbit131 orbit132 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join orbit133 orbit134 rfl) (Pass.join orbit135 (Pass.join orbit136 orbit137 rfl) rfl) rfl) (Pass.join (Pass.join orbit138 orbit139 rfl) (Pass.join orbit140 (Pass.join orbit141 orbit142 rfl) rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join orbit143 orbit144 rfl) (Pass.join orbit145 (Pass.join orbit146 orbit147 rfl) rfl) rfl) (Pass.join (Pass.join orbit148 orbit149 rfl) (Pass.join orbit150 (Pass.join orbit151 orbit152 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join orbit153 orbit154 rfl) (Pass.join orbit155 (Pass.join orbit156 orbit157 rfl) rfl) rfl) (Pass.join (Pass.join orbit158 (Pass.join orbit159 orbit160 rfl) rfl) (Pass.join orbit161 (Pass.join orbit162 orbit163 rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl)

end Fourteen.Labels
end

section
namespace Fourteen.Labels

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnA0Box : PLift (Pass (verifyMove 0) 0 64) := ⟨by decide +kernel⟩
private theorem turnA0 : Pass (verifyMove 0) 0 64 := turnA0Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnA1Box : PLift (Pass (verifyMove 0) 64 64) := ⟨by decide +kernel⟩
private theorem turnA1 : Pass (verifyMove 0) 64 64 := turnA1Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnA2Box : PLift (Pass (verifyMove 0) 128 64) := ⟨by decide +kernel⟩
private theorem turnA2 : Pass (verifyMove 0) 128 64 := turnA2Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnA3Box : PLift (Pass (verifyMove 0) 192 64) := ⟨by decide +kernel⟩
private theorem turnA3 : Pass (verifyMove 0) 192 64 := turnA3Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnA4Box : PLift (Pass (verifyMove 0) 256 64) := ⟨by decide +kernel⟩
private theorem turnA4 : Pass (verifyMove 0) 256 64 := turnA4Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnA5Box : PLift (Pass (verifyMove 0) 320 64) := ⟨by decide +kernel⟩
private theorem turnA5 : Pass (verifyMove 0) 320 64 := turnA5Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnA6Box : PLift (Pass (verifyMove 0) 384 64) := ⟨by decide +kernel⟩
private theorem turnA6 : Pass (verifyMove 0) 384 64 := turnA6Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnA7Box : PLift (Pass (verifyMove 0) 448 64) := ⟨by decide +kernel⟩
private theorem turnA7 : Pass (verifyMove 0) 448 64 := turnA7Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnA8Box : PLift (Pass (verifyMove 0) 512 64) := ⟨by decide +kernel⟩
private theorem turnA8 : Pass (verifyMove 0) 512 64 := turnA8Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnA9Box : PLift (Pass (verifyMove 0) 576 64) := ⟨by decide +kernel⟩
private theorem turnA9 : Pass (verifyMove 0) 576 64 := turnA9Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnA10Box : PLift (Pass (verifyMove 0) 640 64) := ⟨by decide +kernel⟩
private theorem turnA10 : Pass (verifyMove 0) 640 64 := turnA10Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnA11Box : PLift (Pass (verifyMove 0) 704 64) := ⟨by decide +kernel⟩
private theorem turnA11 : Pass (verifyMove 0) 704 64 := turnA11Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnA12Box : PLift (Pass (verifyMove 0) 768 64) := ⟨by decide +kernel⟩
private theorem turnA12 : Pass (verifyMove 0) 768 64 := turnA12Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnA13Box : PLift (Pass (verifyMove 0) 832 64) := ⟨by decide +kernel⟩
private theorem turnA13 : Pass (verifyMove 0) 832 64 := turnA13Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnA14Box : PLift (Pass (verifyMove 0) 896 64) := ⟨by decide +kernel⟩
private theorem turnA14 : Pass (verifyMove 0) 896 64 := turnA14Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnA15Box : PLift (Pass (verifyMove 0) 960 64) := ⟨by decide +kernel⟩
private theorem turnA15 : Pass (verifyMove 0) 960 64 := turnA15Box.down

theorem turnAall : ∀ k, k < 1024 → (verifyMove 0) k = true :=
  Pass.all (Pass.join (Pass.join (Pass.join (Pass.join turnA0 turnA1 rfl) (Pass.join turnA2 turnA3 rfl) rfl) (Pass.join (Pass.join turnA4 turnA5 rfl) (Pass.join turnA6 turnA7 rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join turnA8 turnA9 rfl) (Pass.join turnA10 turnA11 rfl) rfl) (Pass.join (Pass.join turnA12 turnA13 rfl) (Pass.join turnA14 turnA15 rfl) rfl) rfl) rfl)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnB0Box : PLift (Pass (verifyMove 1) 0 64) := ⟨by decide +kernel⟩
private theorem turnB0 : Pass (verifyMove 1) 0 64 := turnB0Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnB1Box : PLift (Pass (verifyMove 1) 64 64) := ⟨by decide +kernel⟩
private theorem turnB1 : Pass (verifyMove 1) 64 64 := turnB1Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnB2Box : PLift (Pass (verifyMove 1) 128 64) := ⟨by decide +kernel⟩
private theorem turnB2 : Pass (verifyMove 1) 128 64 := turnB2Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnB3Box : PLift (Pass (verifyMove 1) 192 64) := ⟨by decide +kernel⟩
private theorem turnB3 : Pass (verifyMove 1) 192 64 := turnB3Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnB4Box : PLift (Pass (verifyMove 1) 256 64) := ⟨by decide +kernel⟩
private theorem turnB4 : Pass (verifyMove 1) 256 64 := turnB4Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnB5Box : PLift (Pass (verifyMove 1) 320 64) := ⟨by decide +kernel⟩
private theorem turnB5 : Pass (verifyMove 1) 320 64 := turnB5Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnB6Box : PLift (Pass (verifyMove 1) 384 64) := ⟨by decide +kernel⟩
private theorem turnB6 : Pass (verifyMove 1) 384 64 := turnB6Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnB7Box : PLift (Pass (verifyMove 1) 448 64) := ⟨by decide +kernel⟩
private theorem turnB7 : Pass (verifyMove 1) 448 64 := turnB7Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnB8Box : PLift (Pass (verifyMove 1) 512 64) := ⟨by decide +kernel⟩
private theorem turnB8 : Pass (verifyMove 1) 512 64 := turnB8Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnB9Box : PLift (Pass (verifyMove 1) 576 64) := ⟨by decide +kernel⟩
private theorem turnB9 : Pass (verifyMove 1) 576 64 := turnB9Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnB10Box : PLift (Pass (verifyMove 1) 640 64) := ⟨by decide +kernel⟩
private theorem turnB10 : Pass (verifyMove 1) 640 64 := turnB10Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnB11Box : PLift (Pass (verifyMove 1) 704 64) := ⟨by decide +kernel⟩
private theorem turnB11 : Pass (verifyMove 1) 704 64 := turnB11Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnB12Box : PLift (Pass (verifyMove 1) 768 64) := ⟨by decide +kernel⟩
private theorem turnB12 : Pass (verifyMove 1) 768 64 := turnB12Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnB13Box : PLift (Pass (verifyMove 1) 832 64) := ⟨by decide +kernel⟩
private theorem turnB13 : Pass (verifyMove 1) 832 64 := turnB13Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnB14Box : PLift (Pass (verifyMove 1) 896 64) := ⟨by decide +kernel⟩
private theorem turnB14 : Pass (verifyMove 1) 896 64 := turnB14Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnB15Box : PLift (Pass (verifyMove 1) 960 64) := ⟨by decide +kernel⟩
private theorem turnB15 : Pass (verifyMove 1) 960 64 := turnB15Box.down

theorem turnBall : ∀ k, k < 1024 → (verifyMove 1) k = true :=
  Pass.all (Pass.join (Pass.join (Pass.join (Pass.join turnB0 turnB1 rfl) (Pass.join turnB2 turnB3 rfl) rfl) (Pass.join (Pass.join turnB4 turnB5 rfl) (Pass.join turnB6 turnB7 rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join turnB8 turnB9 rfl) (Pass.join turnB10 turnB11 rfl) rfl) (Pass.join (Pass.join turnB12 turnB13 rfl) (Pass.join turnB14 turnB15 rfl) rfl) rfl) rfl)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnC0Box : PLift (Pass (verifyMove 2) 0 64) := ⟨by decide +kernel⟩
private theorem turnC0 : Pass (verifyMove 2) 0 64 := turnC0Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnC1Box : PLift (Pass (verifyMove 2) 64 64) := ⟨by decide +kernel⟩
private theorem turnC1 : Pass (verifyMove 2) 64 64 := turnC1Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnC2Box : PLift (Pass (verifyMove 2) 128 64) := ⟨by decide +kernel⟩
private theorem turnC2 : Pass (verifyMove 2) 128 64 := turnC2Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnC3Box : PLift (Pass (verifyMove 2) 192 64) := ⟨by decide +kernel⟩
private theorem turnC3 : Pass (verifyMove 2) 192 64 := turnC3Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnC4Box : PLift (Pass (verifyMove 2) 256 64) := ⟨by decide +kernel⟩
private theorem turnC4 : Pass (verifyMove 2) 256 64 := turnC4Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnC5Box : PLift (Pass (verifyMove 2) 320 64) := ⟨by decide +kernel⟩
private theorem turnC5 : Pass (verifyMove 2) 320 64 := turnC5Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnC6Box : PLift (Pass (verifyMove 2) 384 64) := ⟨by decide +kernel⟩
private theorem turnC6 : Pass (verifyMove 2) 384 64 := turnC6Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnC7Box : PLift (Pass (verifyMove 2) 448 64) := ⟨by decide +kernel⟩
private theorem turnC7 : Pass (verifyMove 2) 448 64 := turnC7Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnC8Box : PLift (Pass (verifyMove 2) 512 64) := ⟨by decide +kernel⟩
private theorem turnC8 : Pass (verifyMove 2) 512 64 := turnC8Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnC9Box : PLift (Pass (verifyMove 2) 576 64) := ⟨by decide +kernel⟩
private theorem turnC9 : Pass (verifyMove 2) 576 64 := turnC9Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnC10Box : PLift (Pass (verifyMove 2) 640 64) := ⟨by decide +kernel⟩
private theorem turnC10 : Pass (verifyMove 2) 640 64 := turnC10Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnC11Box : PLift (Pass (verifyMove 2) 704 64) := ⟨by decide +kernel⟩
private theorem turnC11 : Pass (verifyMove 2) 704 64 := turnC11Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnC12Box : PLift (Pass (verifyMove 2) 768 64) := ⟨by decide +kernel⟩
private theorem turnC12 : Pass (verifyMove 2) 768 64 := turnC12Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnC13Box : PLift (Pass (verifyMove 2) 832 64) := ⟨by decide +kernel⟩
private theorem turnC13 : Pass (verifyMove 2) 832 64 := turnC13Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnC14Box : PLift (Pass (verifyMove 2) 896 64) := ⟨by decide +kernel⟩
private theorem turnC14 : Pass (verifyMove 2) 896 64 := turnC14Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnC15Box : PLift (Pass (verifyMove 2) 960 64) := ⟨by decide +kernel⟩
private theorem turnC15 : Pass (verifyMove 2) 960 64 := turnC15Box.down

theorem turnCall : ∀ k, k < 1024 → (verifyMove 2) k = true :=
  Pass.all (Pass.join (Pass.join (Pass.join (Pass.join turnC0 turnC1 rfl) (Pass.join turnC2 turnC3 rfl) rfl) (Pass.join (Pass.join turnC4 turnC5 rfl) (Pass.join turnC6 turnC7 rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join turnC8 turnC9 rfl) (Pass.join turnC10 turnC11 rfl) rfl) (Pass.join (Pass.join turnC12 turnC13 rfl) (Pass.join turnC14 turnC15 rfl) rfl) rfl) rfl)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnD0Box : PLift (Pass (verifyMove 3) 0 64) := ⟨by decide +kernel⟩
private theorem turnD0 : Pass (verifyMove 3) 0 64 := turnD0Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnD1Box : PLift (Pass (verifyMove 3) 64 64) := ⟨by decide +kernel⟩
private theorem turnD1 : Pass (verifyMove 3) 64 64 := turnD1Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnD2Box : PLift (Pass (verifyMove 3) 128 64) := ⟨by decide +kernel⟩
private theorem turnD2 : Pass (verifyMove 3) 128 64 := turnD2Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnD3Box : PLift (Pass (verifyMove 3) 192 64) := ⟨by decide +kernel⟩
private theorem turnD3 : Pass (verifyMove 3) 192 64 := turnD3Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnD4Box : PLift (Pass (verifyMove 3) 256 64) := ⟨by decide +kernel⟩
private theorem turnD4 : Pass (verifyMove 3) 256 64 := turnD4Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnD5Box : PLift (Pass (verifyMove 3) 320 64) := ⟨by decide +kernel⟩
private theorem turnD5 : Pass (verifyMove 3) 320 64 := turnD5Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnD6Box : PLift (Pass (verifyMove 3) 384 64) := ⟨by decide +kernel⟩
private theorem turnD6 : Pass (verifyMove 3) 384 64 := turnD6Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnD7Box : PLift (Pass (verifyMove 3) 448 64) := ⟨by decide +kernel⟩
private theorem turnD7 : Pass (verifyMove 3) 448 64 := turnD7Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnD8Box : PLift (Pass (verifyMove 3) 512 64) := ⟨by decide +kernel⟩
private theorem turnD8 : Pass (verifyMove 3) 512 64 := turnD8Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnD9Box : PLift (Pass (verifyMove 3) 576 64) := ⟨by decide +kernel⟩
private theorem turnD9 : Pass (verifyMove 3) 576 64 := turnD9Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnD10Box : PLift (Pass (verifyMove 3) 640 64) := ⟨by decide +kernel⟩
private theorem turnD10 : Pass (verifyMove 3) 640 64 := turnD10Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnD11Box : PLift (Pass (verifyMove 3) 704 64) := ⟨by decide +kernel⟩
private theorem turnD11 : Pass (verifyMove 3) 704 64 := turnD11Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnD12Box : PLift (Pass (verifyMove 3) 768 64) := ⟨by decide +kernel⟩
private theorem turnD12 : Pass (verifyMove 3) 768 64 := turnD12Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnD13Box : PLift (Pass (verifyMove 3) 832 64) := ⟨by decide +kernel⟩
private theorem turnD13 : Pass (verifyMove 3) 832 64 := turnD13Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnD14Box : PLift (Pass (verifyMove 3) 896 64) := ⟨by decide +kernel⟩
private theorem turnD14 : Pass (verifyMove 3) 896 64 := turnD14Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private def turnD15Box : PLift (Pass (verifyMove 3) 960 64) := ⟨by decide +kernel⟩
private theorem turnD15 : Pass (verifyMove 3) 960 64 := turnD15Box.down

theorem turnDall : ∀ k, k < 1024 → (verifyMove 3) k = true :=
  Pass.all (Pass.join (Pass.join (Pass.join (Pass.join turnD0 turnD1 rfl) (Pass.join turnD2 turnD3 rfl) rfl) (Pass.join (Pass.join turnD4 turnD5 rfl) (Pass.join turnD6 turnD7 rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join turnD8 turnD9 rfl) (Pass.join turnD10 turnD11 rfl) rfl) (Pass.join (Pass.join turnD12 turnD13 rfl) (Pass.join turnD14 turnD15 rfl) rfl) rfl) rfl)

end Fourteen.Labels
end

section
/-
# Classifying relations with one of the four prescribed prefixes

Rotations and reversal do not change which words act as the identity.
Renaming labels simultaneously on the word and the graph preserves
both closure and the hypotheses on the label action.
-/
namespace Fourteen.Labels
open SimpleGraph Function
variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V} {w : Word}

lemma Uniform.no_rep (U : Uniform G d f) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G) (h32 : ¬ cycleGraph 32 ⊑ G) (x : V)
    (i : ℕ) (hi : i < 492) (hd : kind i=d) :
    ¬Closed f (relator i (record i)) := by
  subst d
  intro h
  exact U.not_tests hg odd h16 h32 x h (h.result U.inv (record i >>> 13))
    (record i >>> 49) (orbitall i hi)

lemma Uniform.thin_of_move (U : Uniform G d f) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G) (h32 : ¬ cycleGraph 32 ⊑ G) (x : V)
    (hw : Closed f w) (hc : cyclic d w = true) (z : ℕ)
    (hm : checkMove d w (record (z%512)) z = true) : w=thin w := by
  simp only [checkMove,hc,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at hm
  rcases hm with h|⟨⟨hi,hd⟩,he⟩
  · exact h
  · exfalso
    apply (U.rename (z/512)).no_rep hg odd h16 h32 x _ hi hd
    intro y
    rw [follow_rename,← he]
    exact hw.variant U.inv _ y

theorem Uniform.thin (U : Uniform G d f) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G) (h32 : ¬ cycleGraph 32 ⊑ G) (x : V)
    (t : Fin 4) (hd : headD t=d)
    (hw : Closed f (prefixWord t (second t :: w))) (hl : w.length=10)
    (hs : straight d (prefixWord t (second t :: w)) = true)
    (hc : cyclic d (prefixWord t (second t :: w)) = true) :
    prefixWord t (second t :: w) = Labels.thin (prefixWord t (second t :: w)) := by
  simp only [prefixWord,straight,Bool.and_eq_true] at hs
  obtain ⟨k,hk,hspell⟩ := spelled (second t) w hs.2.2.2
  rw [hl] at hk hspell
  have ht : verifyMove t k = true := by
    fin_cases t
    · exact turnAall k hk
    · exact turnBall k hk
    · exact turnCall k hk
    · exact turnDall k hk
  unfold verifyMove at ht
  rw [hd,hspell] at ht
  exact U.thin_of_move hg odd h16 h32 x hw hc (move t k) ht

end Fourteen.Labels
end

section
/-
# Every labeled tetradecagon has period two

The first failure of two-step periodicity followed by a success gives
one of four prefixes, up to renaming. If every position failed, the
labels would have period six, hence period two on fourteen points.
-/

namespace Fourteen.Labels
open SimpleGraph Function Finset
open Fin.NatCast

variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V}
variable {l m : Fin 14 → Letter} {a b : Ring V}

def letters (l : Fin 14 → Letter) : Word :=
  [l 0,l 1,l 2,l 3,l 4,l 5,l 6,l 7,l 8,l 9,l 10,l 11,l 12,l 13]

def Periodic (l : Fin 14 → Letter) := ∀ i, l (i+2)=l i

lemma periodic_of_thin (h : letters l = thin (letters l)) : Periodic l := by
  change letters l = [l 0,l 13,l 0,l 13,l 0,l 13,l 0,l 13,l 0,l 13,l 0,l 13,l 0,l 13] at h
  simp only [letters,List.cons.injEq] at h
  obtain ⟨_,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,_,_⟩ := h
  have e (i : Fin 14) : l i = if i.val%2=0 then l 0 else l 13 := by
    fin_cases i
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11
    · exact e12
    · rfl
  intro i
  rw [e (i+2),e i,(by decide : ∀ j : Fin 14, (j+2).val%2=j.val%2) i]

lemma follows_face (hl : ∀ i, f (l i) (a i) = a (i+1)) :
    follow f (letters l) (a 0) = a 0 := by
  simp only [letters,follow]
  rw [show f (l 0) (a 0) = a 1 from hl 0,show f (l 1) (a 1) = a 2 from hl 1,
      show f (l 2) (a 2) = a 3 from hl 2,show f (l 3) (a 3) = a 4 from hl 3,
      show f (l 4) (a 4) = a 5 from hl 4,show f (l 5) (a 5) = a 6 from hl 5,
      show f (l 6) (a 6) = a 7 from hl 6,show f (l 7) (a 7) = a 8 from hl 7,
      show f (l 8) (a 8) = a 9 from hl 8,show f (l 9) (a 9) = a 10 from hl 9,
      show f (l 10) (a 10) = a 11 from hl 10,show f (l 11) (a 11) = a 12 from hl 11,
      show f (l 12) (a 12) = a 13 from hl 12,show f (l 13) (a 13) = a 0 from hl 13]

lemma admissible (hn : ∀ i, back d (l i) ≠ l (i+1)) :
    straight d (letters l) = true ∧ cyclic d (letters l) = true := by
  constructor
  · simp only [letters,straight,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,True.intro⟩
  · simp only [cyclic,letters,List.take_succ_cons,List.take_zero,List.cons_append,
      List.nil_append,straight,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,True.intro⟩

set_option maxHeartbeats 1000000 in
private lemma six : ∀ (s : Bool) (a b c e f g h : Letter),
    back s a ≠ b → back s b ≠ c → back s c ≠ e → back s e ≠ f →
    back s f ≠ g → back s g ≠ h → a≠c → b≠e → c≠f → e≠g → f≠h → h=a := by
  decide +kernel

private lemma prefix_exists (hn : ∀ i, back d (l i) ≠ l (i+1)) (hp : ¬Periodic l) :
    ∃ i, l i ≠ l (i+2) ∧ l (i+1)=l (i+3) := by
  by_contra h
  have hh (i) (he : l i ≠ l (i+2)) : l (i+1) ≠ l (i+1+2) := by
    rw [(by decide : ∀ j : Fin 14, j+1+2=j+3) i]
    exact fun ee => h ⟨i,he,ee⟩
  unfold Periodic at hp
  push Not at hp
  obtain ⟨r,hr⟩ := hp
  have fail (k : ℕ) : l (r+k) ≠ l (r+k+2) := by
    induction k with
    | zero => simpa using hr.symm
    | succ k ih => simpa only [Nat.cast_succ,← add_assoc] using hh _ ih
  have all (i) : l i ≠ l (i+2) := by
    simpa using fail (i-r).val
  have step6 (i) : l (6+i)=l i := by
    let m := fun j => l (j+i)
    have h1 (j) : back d (m j) ≠ m (j+1) := by
      simpa only [m,add_right_comm j 1 i] using hn (j+i)
    have h2 (j) : m j ≠ m (j+2) := by
      simpa only [m,add_right_comm j 2 i] using all (j+i)
    have hx : m 6 = m 0 := six d (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6)
      (h1 0) (h1 1) (h1 2) (h1 3) (h1 4) (h1 5)
      (h2 0) (h2 1) (h2 2) (h2 3) (h2 4)
    simpa [m] using hx
  have hp := (step6 (6+(r+2))).trans (step6 (r+2))
  rw [(by decide : ∀ i : Fin 14, 6+(6+(i+2))=i) r] at hp
  exact hr hp.symm

set_option maxHeartbeats 1000000 in
private lemma shape : ∀ (s : Bool) (a b c : Letter),
    back s a ≠ b → back s b ≠ c → a≠c →
      ∃ u v : Fin 6, (∀ i, perm s u (perm s v i)=i) ∧
        ∃ t, headD t=s ∧ perm s v a=first t ∧ perm s v b=second t ∧ perm s v c=third t := by
  decide +kernel

private lemma Uniform.renamed (U : Uniform G d f) (u : Fin 6) :
    Uniform G d (fun i => f (perm d u i)) := by
  constructor
  · intro x i j e
    exact perm_inj d _ i j (U.inj x e)
  · exact fun x i => U.adj _ _
  · intro x y
    obtain ⟨g,he,hm⟩ := U.trans x y
    exact ⟨g,he,fun i v => hm (perm d u i) v⟩
  · intro i x
    simp only [perm_back]
    exact U.inv _ _

theorem Uniform.period (U : Uniform G d f) (hg : Girth G)
    (odd : ∀ k : ℕ, 1 ≤ k → ¬cycleGraph (2*k+1) ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G) (h32 : ¬ cycleGraph 32 ⊑ G)
    (ha : Good G a) (hl : ∀ i, f (l i) (a i) = a (i+1)) : Periodic l := by
  have hn (i : Fin 14) : back d (l i) ≠ l (i+1) := by
    intro he
    have hh := U.inv (l i) (a i)
    rw [he,hl,hl] at hh
    exact (show ∀ j : Fin 14, j+1+1 ≠ j by decide) i (ha.inj hh)
  by_contra hp
  obtain ⟨r,hr,hr'⟩ := prefix_exists hn hp
  have hs := hn (r+1)
  rw [(by decide : ∀ i : Fin 14, i+1+1=i+2) r] at hs
  obtain ⟨u,v,inv,t,hd,he0,he1,he2⟩ := shape d _ _ _ (hn r) hs hr
  let m := fun i => perm d v (l (i+r))
  let b := fun i => a (i+r)
  have hn' (i) : back d (m i) ≠ m (i+1) := by
    simp only [m,← perm_back,add_right_comm i 1 r]
    exact fun e => hn (i+r) (perm_inj d v _ _ e)
  have hm (i) : (fun j => f (perm d u j)) (m i) (b i) = b (i+1) := by
    simpa only [m,b,inv,add_right_comm i 1 r] using hl (i+r)
  obtain ⟨hs,hc⟩ := admissible hn'
  have U' := U.renamed u
  have hw := U'.transport (b 0) (follows_face hm)
  have tall : letters m = Labels.thin (letters m) := by
    have e0 : m 0 = first t := by simpa [m] using he0
    have e1 : m 1 = second t := by simpa only [m,add_comm 1 r] using he1
    have e2 : m 2 = third t := by simpa only [m,add_comm 2 r] using he2
    have e3 : m 3 = second t := by simpa only [m,add_comm 3 r,← hr'] using he1
    unfold letters at hw hs hc ⊢
    rw [e0,e1,e2,e3] at hw hs hc ⊢
    exact U'.thin hg odd h16 h32 (b 0) t hd hw rfl hs hc
  apply hp
  intro i
  apply perm_inj d v
  simpa only [m,add_right_comm (i-r) 2 r,sub_add_cancel] using periodic_of_thin tall (i-r)

end Fourteen.Labels
end

section
namespace Fourteen.Labels
open SimpleGraph Function Finset
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V}
variable {f : Letter → V → V}
variable {l m : Fin 14 → Letter} {a b : Ring V}

lemma agree (hl : Periodic l) (hm : Periodic m) (e0 : l 0=m 0) (e13 : l 13=m 13) :
    l=m := by
  have e1 : l 1=m 1 := (hl 13).trans (e13.trans (hm 13).symm)
  have e (n : ℕ) : l (n : Fin 14) = m (n : Fin 14) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < 2
      · interval_cases n
        · exact e0
        · exact e1
      have eq : (n : Fin 14) = ((n-2 : ℕ) : Fin 14)+2 := by
        simpa using congrArg (fun k : ℕ => (k : Fin 14)) (show n=n-2+2 by omega)
      rw [eq,hl,hm]
      exact ih _ (by omega)
  funext i
  simpa using e i.val

lemma equal_of_period (hf : ∀ x, Injective (fun i => f i x))
    (hl : ∀ i, f (l i) (a i) = a (i+1)) (hm : ∀ i, f (m i) (b i) = b (i+1))
    (htl : Periodic l) (htm : Periodic m)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h9 : a 13 = b 13) : a = b := by
  have first : l 0 = m 0 := by
    apply hf (a 0)
    change f _ _ = f _ _
    rw [show f (l 0) (a 0) = a 1 from hl 0,h0,h1]
    exact (hm 0).symm
  have last : l 13 = m 13 := by
    apply hf (a 13)
    change f _ _ = f _ _
    rw [show f (l 13) (a 13) = a 0 from hl 13,h0,h9]
    exact (hm 13).symm
  have hlm := agree htl htm first last
  subst m
  have hh (n : ℕ) : a (n : Fin 14) = b (n : Fin 14) := by
    induction n with
    | zero => simpa only [Nat.cast_zero] using h0
    | succ n ih => rw [Nat.cast_succ,← hl,← hm,ih]
  funext i
  simpa using hh i.val

variable [Fintype V] [DecidableRel G.Adj]

lemma choose_labels (hd : ∀ x, G.degree x = 3)
    (hf : ∀ x, Injective (fun i => f i x)) (adj : ∀ x i, G.Adj x (f i x))
    (ha : Good G a) : ∃ l : Fin 14 → Letter, ∀ i, f (l i) (a i) = a (i+1) := by
  have exists_at (i : Fin 14) : ∃ j, f j (a i) = a (i+1) := by
    rcases three hd (adj _ 0) (adj _ 1) (adj _ 2) (ha.step i)
        ((hf _).ne (by decide)) ((hf _).ne (by decide)) ((hf _).ne (by decide)) with h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  exact Classical.axiomOfChoice exists_at

theorem turn_le_one (hd : ∀ x, G.degree x = 3) (f : Fin 3 → V → V)
    (hf : ∀ x, Injective (fun i => f i x)) (adj : ∀ x i, G.Adj x (f i x))
    (hs : ∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ i z, g (f i z) = f i (g z))
    (hi : (∀ x i, f i (f i x) = x) ∨
      ((∀ x, f 0 (f 0 x) = x) ∧ (∀ x, f 1 (f 2 x) = x) ∧ ∀ x, f 2 (f 1 x) = x))
    (hg : Girth G) (odd : ∀ k : ℕ, 1 ≤ k → ¬cycleGraph (2*k+1) ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G) (h32 : ¬ cycleGraph 32 ⊑ G) (x u v : V) :
    (turn G x u v).card ≤ 1 := by
  obtain ⟨d,hinv⟩ : ∃ d : Bool, Inverts d f := by
    rcases hi with hi|⟨h0,h1,h2⟩
    · exact ⟨false,fun i z => hi z i⟩
    · refine ⟨true,fun i z => ?_⟩
      fin_cases i
      · exact h0 z
      · exact h2 z
      · exact h1 z
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,ha0,ha1,ha9⟩ := Fourteen.mt.mp ha
  obtain ⟨hb,hb0,hb1,hb9⟩ := Fourteen.mt.mp hb
  obtain ⟨l,hl⟩ := choose_labels hd hf adj ha
  obtain ⟨m,hm⟩ := choose_labels hd hf adj hb
  have U : Uniform G d f := ⟨hf,adj,hs,hinv⟩
  exact equal_of_period hf hl hm (U.period hg odd h16 h32 ha hl)
    (U.period hg odd h16 h32 hb hm)
    (ha0.trans hb0.symm) (ha1.trans hb1.symm) (ha9.trans hb9.symm)

end Fourteen.Labels
end

section
end

section
/-
# Cyclic words in the two orientations over a vertex

A frame consists of a vertex and a choice of one of its two
nonmatching neighbours. Letters 1 and 2 move along the nonmatching
line in opposite directions. Letter 0 crosses the matching edge using
an equivariant transport of frames. Crossing twice may either preserve
or interchange the frames, encoded by the Boolean parameter k.

A pair (word, sign) asserts that the word sends every frame to itself
or its opposite according to the sign. All computations on such pairs
are justified separately.
-/
namespace Fourteen.Signed
open Labels

abbrev Trace := Word × Bool

def flip (s : Bool) (i : Letter) := if s then back true i else i
def twist (s : Bool) (w : Word) := if s then w.map (back true) else w
def cross (k : Bool) (i : Letter) := k && decide (i=0)

def push (k : Bool) (i : Letter) (p : Trace) : Trace :=
  match p with
  | ([],s) => ([i],s)
  | (j::w,s) =>
    if back true i = j then (twist (cross k i) w,s ^^ cross k i) else (i::j::w,s)

def free (k : Bool) : Word → Trace
  | [] => ([],false)
  | i::w => push k i (free k w)

def simplify (k : Bool) (p : Trace) : Trace :=
  let q := free k p.1
  (q.1,p.2 ^^ q.2)

def pair (k : Bool) (x y : Trace) : Trace :=
  simplify k (x.1 ++ y.1, x.2 ^^ y.2)

def invAux (k : Bool) : Word → Trace
  | [] => ([],false)
  | i::w =>
    let q := invAux k w
    (q.1 ++ [flip q.2 (back true i)], q.2 ^^ cross k i)

def invert (k : Bool) (x : Trace) : Trace :=
  let q := invAux k x.1
  (q.1, x.2 ^^ q.2)

def rotate (x : Trace) (i : ℕ) : Trace :=
  (x.1.drop i ++ twist x.2 (x.1.take i),x.2)

def mirror (x : Trace) (s : Bool) : Trace := (twist s x.1,x.2)

def op (k : Bool) (x : Trace) (h : ℕ) :=
  mirror (rotate (if h%4 ≥ 2 then invert k x else x) (h/4)) (decide (h%2=1))

def closed (x : Trace) : Bool :=
  straight true (x.1 ++ twist x.2 (x.1.take 1))

def bad (x : Trace) : Bool :=
  if x.1.length = 16 then closed x
  else if x.1.length = 0 then x.2
  else decide (x.1.length < 14) && straight true x.1

def doubled (x : Trace) := x.1 ++ twist x.2 x.1

def cut (x : Trace) (i : ℕ) : Trace :=
  (((doubled x).drop (i/2)).take 14, decide (i%2=1))

def reject (k : Bool) (w y : Trace) (z : ℕ) : Trace :=
  if z=0 then simplify k (rotate y 7)
  else pair k (invert k (rotate y ((z-1)/56%14))) (op k (if z ≤ 784 then w else y) ((z-1)%56))

def tests (k : Bool) (w x : Trace) (z : ℕ) : Bool :=
  bad x || (decide (x.1.length = 32) && closed x &&
    decide (∀ i : Fin 64, bad (reject k w (cut x i.val) ((z >>> (11*i.val))%2048)) = true))

def step (k : Bool) (w x : Trace) (z : ℕ) : Trace :=
  if z=0 then x else pair k (op k x ((z-1)/56)) (op k w ((z-1)%56))

def result (k : Bool) (w : Trace) (z : ℕ) : Trace :=
  let x := step k w w (z%8192)
  let y := step k w x ((z >>> 13)%8192)
  step k w y ((z >>> 26)%8192)

/-- A matching edge followed by two consecutive nonmatching edges.
Choose the frame so that the second edge reads as letter 1. -/
def decode (n : ℕ) : Trace := (0 :: 1 :: spell true 1 11 (n%2048), decide (n ≥ 2048))

def kind (i : ℕ) := decide (668 ≤ i)

def checkRep (i r cuts : ℕ) : Bool :=
  let w := decode (r%4096)
  tests (kind i) w (result (kind i) w (r >>> 12)) cuts

def checkMove (k : Bool) (n r z : ℕ) : Bool :=
  let w := decode n
  (!closed w) || (decide (z%2048 < 1280) && decide (kind (z%2048) = k) &&
    decide (op k w (z/2048) = decode (r%4096)))

end Fourteen.Signed

end

section
/-
Each orbit representative has a 59-bit record. It contains its spelling
and sign, three 13-bit multiplication instructions, and an index into
the cut table for length 32. The 64 cuts account for both signs at each
of the 32 positions. A separate routing table carries any input to one
of the representatives. All entries are checked by kernel reduction.
-/

namespace Fourteen.Signed
private def records : List ℕ := [
    0x2d209800000000185c12c0c000a88473025000000000b3b04900000000185608e000000002e9c118000000005d8022800000000c2b04400000000185e086000000002eb410808000afe1c70208080006342aa040000000000e1403e000000002cec0780000000061200e80000000097b01b0000000015ae0340000036b1c640640000000059980c00000000061201700000000185802c000000002ebc0540000000030900a00000000097b013000002308e3c024000000002b14044000000003158080000000005c900700000000168600c000000002bb0014000000002e4802000000000781001,
    0x15be0dc000000002b141b400000000568836000000000a6906b080000b98b8e0d4000000002b441a40000000060e03400000000076d0670700027251c40ca000000002eb418c0000000060e031000000000241061060002be85540c000000000309c17c0000000052f82f000000000c2405d0000000014be0b80000000015e416c0000000059982d000000000c230590000000014140b000000000283c15c140003122c882b000000000bba05500000000141e0a8000000001a3414c00000000611829000000000ba90510000000018460a000000000309c13c10000312475027000000000b3d04d,
    0x179e2341a0001611c78464000000005e788c000000000bcf1170c0000c48b2222c000000002ee8454000000005e788a00000000097b1130b0001124e3a224000000001e0844428000a8631d087800000000bc410e0000000014be21a000000001bfc42c000000005e2085000000000bbd109000000000ae4210000000002d0c418000000005d48828000000008d207f0000000016660fc000000002b141f40000000060e03d800000000c2907a00000000174a0f01200019230fc1dc000000003b703b000000000bb707500000000099a0e80000000005841cc000000005d4838800000000ad106f,
    0x15d628a0000000011ec510480003893018a1000000000c2713f110000c4956427c0000000030844f40000000023189e000000000b4113b000000001844272000000002eac4dc0000000004509b000000000bb21350000000016842660000000027b44c40000000039c89780000000060f12e1000028d987625a0000000014cc4b0000000005628958780005ccaad12a000000001752252000000002ec449c0000000060f8930000000005eb125000000001524248000000001da448c38000a365570910000000005b4121000000000e1423e000000002f3c4780000000061208e800000000bcf11b,
    0xe722de000000002b445b40000000037a0b6000000000bad16b00000000158c2d22e00013a8a885a0000000003b68b3800000000c1f1660000000018362ca00000000307c590000000006178b18b00007129211620000000018362c200000000309c57c0000000052f8ae000000000c231590000000017622ae000000002ea4554000000005d88aa00000000068d1530000000018462a42a0005460e38544000000006138a7800000000c1b14e00000000167629a00000000306c530000000005d68a5800000000c1b14a00000000167c292280001cc0ab85204c0002ba2ab0a3800000000b43146,
    0xbd6364360000e80e346c40000000039c8d7800000000bc31ac0000000015ce352000000001db469c0000000060f8d3000000000bb21a500000000183e34800000000309c67c0000000054a8ce800000000b3319b00000000152c332000000002b1465c68000a3e5550ca800000000b33193190002a18c7431e000000001bfc638000000005d48c6800000000ac618b000000001734314000000002ef46240000000026e8c3800000000b9a18200000000184e2fe00000000295c5f00000000005e8bd8c000074ac3f179000000000de82ee00000000306c5cc000000006150b90000000007d0171,
    0xf563d200000000022479c000000003490f1800000000c1c1e200000000184e3be00000000297c778000000006120ee800000000a5f1dc000000000af23b600000000308c764000000005718eb80000000068d1d30000000018463a400000000309c73c000000000468e58e80015185561c700000000168638c0000000030507140000000023d8e20e00006344721c300000000184e37e0000000018746f8000000004bd8de8000000005eb1bc000000000af23760000000025ec6e4000000003b08dc000000000bb11b700000000174a36c0000000027b46d40000000060a0da00000000068d1b3,
    0x240000c645548c4000000001c2917c8c00023a38f22c800000000c2b45700000000158a8aa0000000030ad150000000003eba2980000000062b452000000000c0288c000000001e091140000000059da0f000000000c2441d0000000012f683644000582955905c000000005d520a90800062455a41400000000185880c4000057e8e390140000000054d0ff800000000ba51fe0000000017523fa0000000030a47ec7c0009431550fc000000000c141f7000000000edc3ec000000002ec47d078000e081c68f8800000000ac61ef00000000176a3dc000000002ed47b4000000003d58f60000000005421eb,
    0x2c0004e388fe9a600000000309d33cac0002aa4e7266800000000b374cb2a870da4870e992000000002c3131800000000613a5f800000000b5a4b90000000014f49665200018900092c8000000005d8a57800000000ba94ab280000c480049544e0001c90e492a49800039a2ad253800000000c1f4a600000000174a94a000000001c2927c9400163a4d3a4f000000000c2449d00000000159e9360000000018bd2640000000030b24b800000000b37495000000000d42926000000001035248000000000cca3d80000000076d47700000000184e8de000000002b151b400000000568a36000000000ad1469,
    0xde6ace000000000905594000000003852af9a800058471e559340000ae8aacaae000000001e05554000000000b4aa7000000000b3b54d3300008f4542a9400000000118d4f800000000610a9e800000000b4153b000000001764a6e6400054318e94bc00000000562a9580000000057252a310002a3071ca2a0000000012cd418000000004db27f8000000009444fe0000000018529fa0000000030713ec000000005d6a7b800000000bb14ef300000b100669dc5e00015517313b4b80002b41c9274800000000c2b4e700000000184e9be5a000b1d1d31374000000005d4a6d800000000c234d9,
    0x3effe7600057d8141fbc000000003853ef9d00015f60177cf000000000fdcf7e000000001c29e7c000000004693bf8000000007ee73f0000000009a2e760000000026d9bfc0000000059bb739cc38ad223886cd000000000cced3a000000001a89a6c0000000046933f9c00011ae03367d000000001842cf6000000002ea59dc0000000046d339800000000bad66f000000000b82cce000000002a697fcdc0009525572f3800000000bb55cf360000c688e4b9600000000309d67c0000000054aace800000000b3359b00000000152cb3200000000137565c000000004692bf800000000085573,
    0x1839098000000001da612c0000000060e425000000000b3c849000000001777090000000002eca11c00000000615c23000000000baf845000000001765088000000002eba10c000000005d7421000000000bb28410000000018390800000000030a207cf00002fa3ab40e800000000bd081c0000000012f9036000000003092064000000005e140c000000000c2c817000000000df702c0000000030d20540000000061640a000000000bd0813000000001849024000000002b1a04400000000612408000000000bd080700000000096900c000000002eea014000000005e8402000000000bd0801,
    0x18530e00000000030a21bc00000000563436800000000ad286c0000000018610d6000000002b4a1a5000008a548f4341f80007bcc408670000000018410cc00000000307219400000000610432000000000bae86300000000048d0c40000000030721840000000061442f800000000a6085e0000000018470ba00000000298217000000000346c2d800000000b3485a0000000018490b2000000002d56160f80002f12aac2b800000000aeb8563d0000d24ab30a80000000015ea14c00000000612429000000000bb98510000000018490a0000000002b4a13c0000000060e427000000000b3e84d,
    0x16792380000000025f246c0000000061248c800000000bc2918000000000c0522e000000002bb24580000000030148a00000000097c913000000001849224000000002f3e4440000000061248800000000073a90f00000000177d21a000000001bfe430000000003edc85800000000baa90900000000182921000000000184a41c0000000061a482800000000b4490400000000158d206000000001bfe4080000000052ec80800000000c149000000000018510fe000000002cd21f0000000000b143d800000000ac6879000000000edb0ee0000000030721cc000000004f7439000000000baa871,
    0xee1284000000002ea6505100008a5472ca0000000000c2893f00000000182927c00000000308a4f40000000060a49e000000000b4293b000000000ec32740000000030864e4000000005d649b800000000c1493643000296c71b26a000000002e9a4d0000000005a0c998000000005ec9320000000013dd2620000000017b24c000000000614497800000000bc392e0000000015cf25a840001a4b1024b0000000005d5494800000000bb292700000000184124c000000001a2649400000000610492000000000a71923000000001765242000000001bea4800000000061448fa080014aa75291d,
    0x174d2f4000000001db65dc00000000266cbb000000000baa975000000000edb2e80000000002fa5cc000000005dc4b8800000000c2896f0000000015a52dc000000002b4a5b4000000005704b6000000000ac59690000000018372d0000000001bd259c0000000013d4b2800000000a6a9634600028051c32c200000000298257800000000611cae80000000068d95b00000000174f2ac000000002eca5440000000039d4a78000000001a294e00000000167929a8a0001a4a3a6530000000006184a5800000000b3d94900000000141f28e0000000012d2518000000005a24a2000000000618943,
    0x1153680000000017b26cc00000000299cd7000000000baa9ad000000000bd934e000000002b2a698000000002f64d2800000000c209a400000000158b3460000000017b268400000000375cd0000000000c2899f00000000184533c00000000308e67400000000610cce000000000b3499b0000000018493320000000030b265c000000006164ca000000000b34993000000001849320000000001cea63c000000005df4c6800000000bc498c00000000158d30e0000000012d2618000000005a24c2000000000c149810000000011a32fe0000000029625f91c000b5c61e4be800000000c1b97b,
    0x15ff8000000000030a27fc000000005d34fe000000000baa9f90000000001153ee0000000030a67cc000000005d74f8000000000c289ef0000000018293ce000000003082798000000006104f2000000000c2d9e10000000018513be000000001a3676c000000006124ec80000000057a9d34800029d95c53a2000000002b1a73c0000000060f4e7000000000c189cd00000000183b39800000000305272c0000000060c4e4800000000ae49c7000000001829386000000003072700000000006144df80000000097c9bd000000000bd9378000000001a366ec000000004be4dc800000000bb29b7,
    0x4c0000bc4aab88e0000000011f3110000000005d7621800000000bb9c410000000004fd8800000000030a30fc0000000059c61e000000000a58c39000000000af58669600018900eb0c0000000005d8e17250000792391c2d0000000013dd84e00000000164309800000000610612000000000baac2300000000174d8420000000030a307c0000000059e60e000000000c24c19490000d24b2582c0000000025f304c0000000061a608800000000c24c1000000000176581e000000002ecb030000000005d9604800000000b38c0800000000185980e0000000030b3010000000005d5601800000000bafc01,
    0x18539f20000000030b33dc0000000060e679800000000c28cef00000000175d9ce00000000307338400000000384e6f8000000002a4cd90000000017979a6000000002ecb33c0000000060e667000000000c18ccd0000000000999980000000030633240000000059c661800000000c28c9f000000000cd193a0000000030632700000000061864d800000000c24c9900000000176d926000000002edb21c00000000585e42000000000bb6c810000000011a38fe00000000066b1cc000000003b6e3380000000027ac614d0000be8ead8ba0000000030a313c000000000d1626000000000b3cc49,
    0x15d600c0000000030cc014000000005e7802000000000bcf0010000000000b1ffe000000001a4bf3c000000006147cf800000000c28f3f0000000009a5e66000000002cdfbdc0000000061473f800000000912e7b510003e800d7cf20000000017eb9dc00000000610f39800000000baae6700000000175dc9e000000002c0f925400009895736fb800000000bb6def000000001851bbe000000003093764000000004be6de8000000005ecdbb00000000010daf6000000001bcf5dd3c0002713ab6aea7000167c555d070000000008f9a080000000030d34040000000061467f800000000943cfc,
    0x17840a0000000001ce813c00000000569027000000000b3e04d0000000015be0980000000030c012c000000005d68252a00005bec40049000000001776090000000001bec11c000000005ae822000000000a69043000000001408084000000002b141054c0008522e4020000000000c2701f0000000014be03c0000000025a80740000000052f80e00000000068e01b000000001848034a4000187b0f00640000000061200c000000000c2c01700000000168802c000000002ebc054000000005d880a00000000057a013000000001666024000000002ec4044000000005aa808000000000bd0007,
    0x174a0e400000000306c1c400000000614838000000000c2706f0000000018360dc000000002cec1b40000000060d836000000000bad06b000000000aaa0d4000000002cec1a4000000005e50342b8001528c3b0670000000014940cc000000002ea41955800031d62003200000000057a0630000000017700c2000000002f28180000000003a082f800000000b3b05e550000f598800ba000000002cec170000000004bd82d800000000c2405a0000000017840b20000000030901600000000061602b800000000b440560000000014980aa000000002ec4150000000004bd829800000000bb1051,
    0x590002c398782320000000030b045c000000005a208b000000000c33115000000000af422600000000295c448000000005e808880000000073a10f00000000178621c000000002ea4434000000005e1886000000000c3010b000000001826214000000002ba04240000000037c884000000000bb11070000000014e820c000000002ec4410000000005d8880800000000c2807f0000000014b00fc000000002f281f40000000052c03e000000000bca07b0000000018540f4b000083d30f01e4000000004f703c000000000bca07700000000183e0ec00000000306c1d40000000060f83a000000000ad8073,
    0x184427a0000000018784f0000000005a109d8000000005eb13a0000000018422720000000017ac4e0000000005d609b800000000c1f1360000000013dc26a00000000307c4d0000000005a089980000000076113200000000133e262b600054299c44bc0000000037f897000000000ba912d00000000177c258000000001da44ac000000005df094800000000c131285a0000b6187e24e000000002e944980000000061a092800000000c19124000000000fb624600000000277048400000000609890000000000c2711f00000000179e23c000000002f3c4740000000052f88e000000000bcf11b,
    0x18602d6000000002cec5a57c0008512ff8b4000000000a4a166000000000f542cabc0001ef3100590000000005d68b1800000000ba91610000000017782c0000000001d0457c0000000059d8af2e800161ac3c15d0000000016762b80000000025ec56c000000006120ad000000000bc21590000000018482b00000000030b055c000000005d38ab00000000097b1530000000014982a2000000002f24539700003de6200a6800000000bc914c0000000014d2296000000002cf4524000000005d88a3800000000bb114400000000175a286000000002ec45040000000061409f8000000005ec13e,
    0x168632c000000001f7c654000000005dd0ca00000000057a1930000000012f6324000000002ee86440000000039d0c780000000053318e600002c4d87831a00000000183c630000000003b48c5800000000ba91890000000015c630e0000000029cc618000000002bd0c1800000000b391800000000018502fe000000002cd05f8000000005630be800000000aca17b0000000016ac2f40000000030a85e0000000003b70bb800000000c1f1760000000018362ea00000000307c5d0000000006148b9000000000c1b17100000000184e2de00000000306c5b80000000059d8b6800000000c1b16c,
    0xaf4386000000001f20704000000006140df8000000004641be00000000166837ac60001892ac86f0000000005630dd800000000b341b9000000000bd6370000000002b286dc0000000060f8db000000000c341b500000000183e368000000002b186cc000000002d78d90000000009ee1b1620002a14ce235e000000002f106b0000000005df0d4800000000aca1a700000000183434c00000000276c694000000005d28d2000000000c2819f00000000184433c000000003078674000000006108ce00000000068e19b000000001846334000000003074664000000006118cc30800151658d197,
    0xf8e3ee0000000030a47cda00009431708f9000000000c281ef670000c649523d6000000002edc79c000000005d90f3330001c103c61e5650000c7987e3c800000000023878c000000005db0f1000000000bb61e00000000018503bec80001252ab87740000000059a0ed8000000008c41d90000000018463b000000000145875c0000000059a0e98000000005a91d200000000176c39e000000003078738000000003d60e6800000000c1d1cc000000000d94396000000002ed8728000000005db0e4800000000bb61c800000000158c38e0000000029cc718000000003448e2800000000b5d1c4,
    0x18488b000000000184515c000000004bda29800000000baf45100000000184e89e000000002f251380000000059f226800000000bc944c00000000175a896d600059230f1124000000002c6a24000000000c2c4470000000015d6888000000001d0507c0000000052fa0f3500007acc4041d0000000014be8380000000015e906c000000005e120cb48001648c3c41700000000176282c000000001f5d04c00000000525a08800000000c2c40700000000174e8080000000030cd004000000006138ff800000000ba61fe0000000017543fa000000002e987f0000000006150fd800000000baa1f9,
    0x15cc93c000000002b992740000000030024d800000000b59499000000001846930000000003031258000000005db24a800000000bcb4930000000017989240000000030a11fc0000000052c23e000000000bc94790000000013dc8f000000000307d1d80000000060fa3a000000000bc947300000000174a8e400000000306d1c40000000060da37000000000b3b46d0000000018368d8000000002ced1a4000000005e4a33b6800063cc404660000000017528ca000000002925190000000003b4a31800000000b3b45e0000000014fc8ba000000002ced170000000004bda2db6000061ec3c459,
    0xa709c00000000030a137c000000002a226f000000000b384dd0000000005d09b6000000002bbd34800000000502267800000000bb24ce6f0000aa879299a0000000014e9329b80002b4301a648000000005384c700000000176898c0000000014e13040000000061425f800000000b384be0000000014b097a000000001da92ec0000000060625c00000000043e4b700000000183e96c0000000013392c8000000005dd2588000000005aa4ae00000000186895a000000001a392ac0000000052fa548000000007564a800000000149494c000000002d15294000000005d4a51800000000c2849f,
    0x740000b7d880a9a0000000015e952c000000006162a3800000000c2853f000000000b52a7000000000276d4c5cc000311620297000000000ba952d000000000af4a56000000002ba14a4000000003a0a8f800000000a5f51e720002c39878a3a0000000015e946c000000005e128c800000000ba8517000000000faea260000000030cd44400000000616283800000000c274ff00000000158c9fc0000000030a93f4000000003b527d800000000c294f90000000018589ee0000000015e93cc00000000614277b880005543c94ed700000b1539c9d2000000002b4939c0000000008d273000000000b384e3,
    0x7b0000c64952bc60000000030a177c00000000461aeebd0000492aae5d9000000001668ba60000000030a173c0000000028b2e3800000000c285bf790000c49564b7c000000002cd16f4000000005632dd800000000c1a5a6000000001850b3e000000002d0d659e0000a85338ac7800000000bc458e00000000177cb120000000030a15fc000000005d2abc000000000c1b571000000001836adc000000002ced5a5dc00031e6202b3000000000bb8565000000001860ac6000000002f41578000000005e82ae800000000bd055b760002c35878ab2ea000582b0f155c000000004bdaa9800000000adf54e,
    0x179f0020000000030a5ffc0000000008d3e7800000000c2779f000000001858ece00000000309dcfc0000000061a39e800000000c3073b00000000174cdfa000000002ea9bec000000005d737b800000000baa6f3000000001858dce0000000030a1b3c0000000061434f800000000c2767f000000001854cfc000000001d999f40000000061833d800000000c2c677000000001842ce60000000030a19bdf00002a6172b37000000000bc866700000000174cbfc000000002ea97f4000000005d72fd800000000baa5f9000000001770bee000000002eb97cc0000000056faf7800000000bb25e7,
    0x7f00022285c50d0000000002f2619c000000005ddc31000000000c2885f7e00023e4e3b0b40000000018b2160000000005a1c2b000000000aec8550000000017650a8000000002b621480000000034f428800000000b3485000000000185109e000000002f261280000000043a424000000000ba784600000000175f08a000000002f2610800000000563420800000000bc984000000000185103e00000000308e06800000000611c0c000000000b4381600000000176102a000000002eca050000000005e7c093e80015983c681100000000179f020000000002d7a01800000000563402800000000bcf804,
    0x175d2850a00059b0f1a506100008891714a0000000000c2193d000000000a67278000000002d064ec0000000061149c800000000bab937000000001685266000000001ce64bc000000003b74938000000005a9920000000001847234000000002bae454000000005e848a000000000c2890f8300029b55cd214000000002d7a41800000000537482800000000bb2904820002ba95cd2040000000007ee404000000002d7c80000000000a5787e8100028018790fa00000000295e1f00000000056c43d800000000bc9879800002b2d8790ee000000002f261cc0000000039cc37800000000bae86a,
    0x158b3ae000000002cce74c000000005dace1800000000c139be00000000166737a00000000304e6f000000000562cdd800000000b339b900000000159336e000000002b166cc0000000039ccd7800000000b9a9aa00000000159334e000000002e6a688000000002bcccd800000000c1e9990000000015c932e000000001a3a64c000000006164c3800000000b3397c00000000158b2f2000000002b265cc000000003b74b3800000000c2895f860002d14e3b2b4000000002806554000000005a1caa000000000b559520000000014b12a00000000030a253c000000005af4a3000000000a5d945,
    0x18518de0000000021cf1a80000000061462fc380015963c6c550000000017a188a00000000169f0f8000000005ad61e800000000a7ac3b000000000fbf86e000000001ce70bc000000005a161100000000062cc1a000000000d3d82a000000002d0702800000000539e03000000000ac6c05000000001751804000000002b4a7fc000000005d6cfd000000000c1f9f600000000185b3ea00000000307e7d00000000060dcf7000000000c179ed0000000018373d800000000304e7ac0000000060bcf4800000000c179de0000000018273ba00000000305e77000000000599ced800000000c139d9,
    0xe85fbe000000000237f3c000000004137df800000000742f9f000000001215efe00000000209bcfc000000004f777f80000000090ae7f0000000015a5bfe00000000307b664000000000fe6a2800000000c21d3d000000001683a771000059a8f1b414000000002d4e810000000009eecff0000000017539f400000000306f3d40000000060be76800000000c1bcec00000000166f9d600000000305f3700000000059be6c80000000076fcc90000000016b593a000000002bbf270000000005dae4d800000000aefc99000000001861926000000002f2b1f4000000005e563d800000000bcac77]

def record (i : ℕ) :=
  ((records[i/32]?).getD 0 >>> (59*(i%32))) % (2^59)

private def cuts : List ℕ := [
    0x2a45480080101803000153000000000192324640881101a034048090821043c8790004a4b081d2ba5740415900031400000000184000000f400000000000504000002b4000030000000000580000000001800000000ab00000055ca99532c4588af15e2b4568c920f39491c0981301e03c0580b00010c3d87b2564acb19632be000000005c4000048090821043c8791622c4748e9024484098000000000580000000001800000000070000140000000000010000000000464000002b8000000000f400003006004008058002b45683d87b23c478ab15600600c000060000000000b0000000000301c0380500a01c108ad800000000a9800000000ad0002bc00000000018000000002ae55ca995300004c0000000002c0000000000c0d01a02c0580901200056c00000028000b516a018030040210b2164488911d83b092124000570b89713526a4098000000000580000000001800000000b1800000000ad800,
    0x2a4000ad95b00055c000000005e87281123a0000480900a0000000001800022044000484001592aa554001510000017d00000000030800132264000d1000000a08002f2000d88000040080580b00e01c018030540a83106200056c0000000054c000002b40000d96b2b4568098000000000000b2b45680007b000000b180000000002000000000048000000003c8001622c4748e901c484ac8000fc000000000160000000000600000000014000000000001248d91b2a654cb49692ca594041614106640d01a02c0580784e10c2180380707e000b516a2cc598738e702c058000120000000500000c018010022cc598b11622bc5780d15a2ac558a915200600c0c81902a000088110001249a9352da5b4b49692ca594110000000000001a0000580000000054c388710004c80016a000000a880002c0580900001c0380500a00c000010022cc598b11622bc578ad15a2ac000a915203a0740c80002a00008811,
    0xa21440011c2a8550b8800000000001693fe684008010280500004c00000008800232464000090425903c879032000000000220000680d012024000050005a4000002c200000000018000000000000101082103a0740c8002be57c0015b2ae55c001532dc5b8039a63bc7780f01e0000680b01600e01c1f83f26c4d8b716e2d4000000002ae0000e81d0aa1540008d18a314000fd0004d4000000f40000000001e0000580000000001800000000b180009e13c9a8000000000002d0000000016733e67c16000050000300600380702a0070000fcbe17c0000780000002c0000c01801c000050000460000100203606cb10082bc5781c0382ac000a900003a0740c81902a0000880008610c0012f2ce59c00163000000088000000000000900a0140003d0ea1d4748e9242484090000260000000000002c0000000000c000000300000a0002b60000000000054c00000000010b216402e05c098000000000000b,
    0x7c0f80012a2c45880015e000000ab00031c838130260440880005a0000000200027c4f81680001c5c84e89d0000180000000000c1903205c0b8150002ac0000000000054c00000000068000000240000700e0140280000600a01400801000578000000005740000000004403006004008018030000ec00000000088ab1560340680b01602404807015014028068160005a8b31662c4098af0000000000d0000000000900000000005000000000048000881100007c2584b0b21642c00000500a660000010120260000000008e00000000000468001520000580115f01c0380780f0160000380700600c110222bc578af800000000ab8002a6000028000000000a00000000006000000124b516a2a654cb49692ca5940c8080a21440d01a02c0582704e2624c4b49690004c8b500f2cc5980380702c058090000000000500000c018010022cc598b11622bc5780c8082ac5580d01a00600c0c81902a00008811,
    0x240480000e014028030002c0000ae0022c40000000000004c00000000144448890004bcb396700058cb48173420000781901602c0380700600c0d01a0a4148af8002b6000ab8000000000e0000000000a000000000060000901200a9342d85b0b41682c80000000025a000028050020041c8390101c4000e5000000aa8000000003d00002604c0780f01602c03807006000000002c6000af95f002004ab9572a6020b596b0380700c000028050080100001249a80d2da5b4b4800000000001610004940d01a02c0002704e000218000fa004008b500003c0785500002c0000901201c0380500000c000010022cc598b11622bc000ad15a2ac094a900003a0000c80002a00008811012024b101b008000ad15a2d85b00700e2b200003000000000000360001b80000023c000ab000000000000220001680000000014c0e88b0004e80a815022098068000000000d00002c0000000001c00005000000000b5000,
    0x10cae95d2b2564aa800000000000030000000500000c0181f0000ec1d8750ea244000ad15a0180000000000001000000012000028050020040003900055000000000564aa8082a25440680d012024000050000000000b0740e80a9262bc578ad15a2ac000000000004b41082103a0742a85511a02080800000000b88000000000007a00a0140080101602c0380700000c000002aa000a8951002004ab9572a6058bc97901c0380500000c018010022be57c0680d2ae55c0580b0005883d87b24a494120240400800e01c00015000000278000000002e00000000000125808811092000408811722e4788f12524a40d800000000098000000000580000000001800000000b1800090120121342d85b00e01c0000600000000022002805002004b616c0105a020000000000001550000000012002604c0780f01602c03807006000000002c6000af95f020040ab9572a6090af15e0380700c00002805008010,
    0x80000b4168000590b01602b8570001581f63ec008010480002e05c00e250000e1232464a895102004244800000000000040220440000d01202400005000560000002c20001015d2b25640001802805008010018000000002dc5b80016a000000b10002bc5780b00000000007000014028030000000000f0000ac158af15e0005680000002a00000000000034000000001f45a8b50003b49292504c0019c2ba03c0780d01a02c0580901201c038230462be57c0015b2ae55ca98002dc5b8039a63bc7780f01e0340000b01609c1384308603a4d8b716e0005a8000000003f40e81d2da5b40008d18a314000fd0004d4000000f40000000001e0000580000000001800000000b180001a0340480000a014000182c85900016004008000005050004b4000130000728e523a474aa80000c0001f00002c0000000000002c03807006000000002c6000af80003a074ab95706a000c38000380000c00002805008010,
    0x54c000052b4568c900039472901000474a2c0100204e09c118230b616c49800000000001522ee5dc048090821048d11a2a454874800242484ac800322644078000160000000000600000000014000000002b6000000000780f0b2164000580ae15c00056000000478000100200000702a05411800000000270000b80000280511b800018000040080080100881101a034048000000000015800000000161000574000140000400000c000000000042be57cad8002ae55ca99532d40000680d000768000050020040e01c0a80000000023a000aa9552a2000000000008d40c8190a200044800018000220442624c40d8000000000980001e0000580000000001800000000b180000013442885000464000002a80000700e5ba00003000004008018000760ec3987323c478001562a4548000060000000000302c058000120000380500a084108a9800000000b10002bc000ad0003240000000000800000000,
    0x509a935018030110080080101082103a0741102203c0780d0002a8550b8800000000b9000000000020000780f00001600000007000014028aa1540004b8000002c4000000000080000000003a0000c80002a0000000000006cb31662c4000048092b4568999332d65ac0a014020040060000880003e07c2584b0b21640000500015c000210048090821049612c2c8590748e903248405800000000018000000000b00002400007000014000000000920008e11c2a8550b49692ca5940396140e6640d01a02c0580784e10c2180380707e000b516a2cc598738e702c058000120000000500000c018010022cc598b11622bc5780d15a2ac558a91520080100c81902a0000881100055ca99532c4588af15e2b4568c92103949200a0140200400600c0880003e07c2584b0b21642c0000000005c4000048090821043c8791622c4748e90224840980000000005800000000018000000000700001400000000,
    0x120001342d85b0b41682c80000f8000000000001702604c2584b00020c000000004bc0000a2c606c3d0000000000780001602c03807006000000002c6000af8002b656cab9572a6000b11620380700c01802805008010000120001342d85b0030002c8000b000215c0000b800000000ab0001060007b8f7000028b396700058c000b202604c078000000000000700000c000002c6000af8002b6000ab8002a654cb516a0380000c0180280500801003406800016000048001532fc5f80500a0005a80100200e01c000030000ec39873234000a90002ae55c0015300062c000000000e4388711522a470800232000090006689f40000a0000180000000e000018000000000f00000010000000000468000002b8000000000f200003006004008060002b25643e07c23c478ab15600600c02800000000058000000000180001c0380500a01a108ad800000000a9800000000ad0002ba0000000001800000000,
    0xe4000002ba000ac8002aa5541502a0005a4000220000002b00007e0fc000772744e8b917201c038001570000180000000001c0000305c0b8330662ac000a9152002004a98002fc5f80881101a0000480000a0140080100039400000000554a8951312624001c15d47e4000050000f40007515a2b4728e523a474000040000000000d00002402805002004000080801000015d2b2564001552a2544ac158000640e41c80000140080107200000000000120001340000000016801602c0f81f00000c0b81702604c258002b656cab9572a654c0016700000c1d83b02604c0780f01602c0000700000c000002c6000af95f2b656cab9572a6090a90000380000c0180280500801000014000134000000001682c8590b41683406800b81702604c0380707e0fc3b87725e4bcb38002c606cab95702604c0780f01602c03807006000000002c6000af95f2b656cab9572a6090a91520380700c01802805008010,
    0x110000002d0000b20002c05800680d2d2000028000000000003907e0fc3b80023a474aa95502e05cab80001e0000000000e000018000380702a0542be000ad95b002004a98002d85b00e01c0300000a0000200400600c000110000000005a0001642c05800680d0005cc000050000000003907e0fc0007723a474aa95502e05c0015700003c0000000e000018000240482504a2be000ad95b01602ca98002c45880e01c0300000a0000200400600c008000ad95b00055ca99532e20000500a2a800001002028050000100000542684d234000a9152000590001602ca594008010000e4000710000002c800008000028000e81d00980001e03c0580b00e00001800000000b180000054c001662b0560eb0003907200f81f0009a80b81702604c0000f08e11c3f80025e000b38002c658c0015f00065ce79cf40e81c0023f3fa9dd1aaaf00004c0000f01602c0380002000000000010000af95f00056cab957,
    0x86000af15e2b456800156000000020000000000000900a0141e8000ea1d4748e9242000ac95900002c0000000600000000000028030060040081d0002a6000000002b4000ab0072a45480700e01402803000000000058002be57cad8002ae55c001532dc5b8039a63bc7780f01e0000680b01600e01c1f83f26c4d8b716e0005a80000000055c0e81d0aa1544680018a314000fd0004d4000000f40000000001e0000580000000001800000000b18002be57c0700e2ae55c0580b0005883d87b24c498120240400800e01c0a8000000000004f0000000005c00000092c00008811092000408811722e4788f12524a40d800000000098000000000580000000001800000000b1800000110280502584b0b20002c0580ae00c2d0000020000000001a0000d81b052000238470aa000000000c20000f60000780000000003800006000000000000e8000002b6000ab8002a60000000055e0000a00002000000000,
    0x588af15e0005680012e0005980500a00007801002006000190320d41a8510a2234468a90002a654cc10000821043c80009a13400085242484ac80025a4b40f0000000000b00002400007000014000000002d40000000000013442885232000000000005500700e5ba00003000004008000030760ec3987323c478001562a4548030000000000180002c058000120000380500a084108a9800000000b10002bc000ad00032400000000008000000000881103e0002584b0b21642c00000500a6600000100200004c0000000011c000000004680015200058caf80232eb9c0780f0160000380700600c110220b4168af800000000ab8002a6000028000000000a000000000060000881103e0002584b0030002c00000115c0002b8000000260000000000011c3f87f000038b39672c6000af8171dc0000780f01602c0380700600c0d01a00600caf8002b6000ab8000000000e0000000000a00000000006000,
    0x5a0000132c0580ae0002b0000798002564ac00008000010010020000e800072000000001580005500780f3f8000038000020fc1c8000e20007380023e47cab8002a2000000000300000a000020000060000100000000000059c000132be57c0015b00055c000f32564ac0000700000c0100207400039000000000ab8002a6000080103f600004000080004000390001c4000e8240480ac0002a20000000002e0000980001e0000580000e000000001cc000000002ac000a9152314628e10003f4ba4000060000f80007615c2b8730e623c4780180000000007000014000030060040080380007e0fc0015e2b4568ab0002a4548ab95731e000e39c7000018010020000e80000000055ca99532a4000900002b00000000000077c0002f0000ac000000be0003586b28e51c0017f2f65ecbb80100060c000710000003b800232000020000780f0098000000000580000e00001800000000b18002be00000000,
    0xa4148a9000000000b38002c60000a000098000120000000000e0000300000a000012024aa955000544088110000500c810000030040080000100000000059000160000074001582a855000801000070000180280500c8100240480000e0140280000600057cad8022c40000000000004c000000001484508a25e000b396700058c0c16a00068808019018030040080080100d01a0a414800160000570001580000000001c000000000140000000000c0005988d91b2a654cb49692ca594b08073327300c81902a054040080801003c0780004c4b49692ca594ac00f02c058000120000000000a00c018010022cc598b11622bc578ad15a02a054a91520080100d01a0000580901208610c0007b2564acb19632be00004809000cbc008120260000000008e0000000000046400151000054af80201a0340801000003004008008010108212ba574001600000000015800055000006000000000140000000000c,
    0x2a654c001612ba574ac95923847000154318630000060000000002300016c4989323c004001562a45480700e1c20000000000000cc4989000705759f90288c40026900003000000000010000000000380000a000000000030001249a9352da5b4000050000001b0000640c80c81902a000000000c8000c300030460800169000000be00002c0000901201c0380500a00c000010022cc598b1038000578ad15a04c558a915203c0780001a00005809012018030b4800000000b080000000006000000000020000420840001d03206428851238470aa1542e2000b696d000058000000000380000008e000000001dc0009312603a074af80803c0780001a0000580901201c0380780f2ba574009590005e40000000000c1d83b0e61cc0600c01002002004000014000000160000380700600c1502a0c41889192300056c0000000054cbd17a03c0780001a000000000120000000000a0000000016a00000000162,
    0x2d2000b29652c2584ae95d2de0000280007a0000b00001e03c0580b00010c00155034068098002be0000000008e000050000b0160b180024e49caf95f2704e0001700006a00001e000068000160000000000e00002800000000548ad95b00055c000000005e4090e60004780500a00c0000000001600021843244000ad0002ac558001520000017d0000000003100013426869000000000001420005e8001b20020040600c010020020040540a8310620001249a9352da5b4b49692ca59410800000000000190000540000000055038871262000b48000000000015102c0580900001c0380500a00c000010022cc598b11622bc578ad15a000558a915203c0780001a000058090122ba574ac81e1da000000000240002504a1042080580b00e01c01803044000000000000680b0160240480700e014028070422d4000000002c4000af15e03c0780001a000000000120000000000a0000000016a00000000162,
    0x11c001330000000016701602c0f81f00000c0b81702604c258002b656cab9572a654cb38000080001e03c028050080100180300400000800000000000590b01602b8570ac158048550001510000700c0180280500801000011c001332d65acb39672c60000f8000000000001702604c2584b00020c000000004bc0000a03858c0007a000000000100180300400800001000000000590001602b8570ac158000550b11620380700c018028050080102cc0008e11c2a8550b49692ca594b080833272c0c81902a0540380707e0fc3b8770004c4b49692ca5940815702c058000120000000000a00c018010022cc598b11622bc578ad15a02a054a915200600c0d01a000058090122da5b4b4800000000001612ba5740a80000000006800012024000050000000001e0ac158ae95d2b2000000000000580000001c000000000fc0005b0b60003b8931260000999c2ba03c0780d01a02c0580901201c03823046,
    0x280009a935018030108080080101082103a0741082103a074000192a8550b8800000000b8800000000018000760ec0b0000000000000e014028a995325c000000000005880000000000c000000000780001a00005800000038000b29652c2000048092b25649a1342d85b00a014020040060000880003e07c2584b0b2164026000ae0001060000500a0841089592b2c658c750ea2440640000c00000000004000000000160000480000e0000280000008610c3d8002564acb19632be00004809000cbc0080100004c0000000011c000000004640015100058c0115f5ce65c0801000003004008008010108210b2164001600000000015800055000006000000000140000000000c08610c3d8002564ac0000600057c0115b0002b8000000260000000000011c3f87f01a000b39672c60000c15f0003b408010018030040080080100d01a00600c00160000570001580000000001c000000000140000000000c,
    0x2ba574ac8022ba000000000240002504a1042080d01a02c05809012000014000000000640b0160240480700e08c118991322d4000000002c4000af15e0020040c8000000000880000000004800000000b4800000000b080005e0bc3d8002564acb196300057c1002074c000138180000500000009000000000260000b40000560000b95f0480900780f00002c040380080101b8372e65cc0015f0000000015700054c0001b000000000130000000000b0005d0b81702d85b0b40002c8000011608ba660000300000b0000640000500004c000000c0000040080020000300000a0000000000000c000020aa1542d0000b2000056000000000460000f8000360000b800026000000002c2000ae95d0005640012e0005980500a03a00001002008000188310d21a4508a1234468a90002a8550001810841083d00009a13442800244488ad00025a4b40001e000000000160000480000e000028000000005a800000,
    0x2be57cad8002b00a4aa154310620001050004f41582b0500001202400016c49893000510000002f000000000154000000000001bc0015200007800056082104c40001fa000098000000000580000000001800000000b18000920009a800000000001690000000002d000000000250000842d05a1242488310627c000bb00003a0000000002a0000881101a0340480900c0000080d2ca594b09612ba574ac9592aa000ae80003c0780d01a02c0000901230c61800134000000b40002c8000030000000001b0000620c4000691422848a91529a53400186000070000000000500780f00002c0000004a000000000000740001902a054088170000d80018803606c0b81702604c0780f028000000000000300001300057c000000005900001f000000b18001182308010026e000b817002e05c2180003803c0000b0000000000306e0dc3786f00057cad95b2ae008001533106200d81b00005c0981303803c0580b,
    0x2c05800015c2ae55c001532da5b4d28073ba7740e81d0000640a81509a1344288526a074b696d2d4000000000003f80f01e2da5b44680018a314000fe0004d8000000f20000000001e0000580000000001800000000b180000054413827000018001640005800081f0720000b81702604c0004b024048a900025e4bc001670000609a80801e00005800000000018000700e0380702be000ad8002ae000a99530040080e0000300600a0140200000600c0005a4b29652c2584ae95d000568fb192024728000360620c41682d0cc0003386729a534c300000a0000000006a000048000841083d07a22c458a714e044618128000000000e8000320000a800000000068000120000000009a134001760005c8000000005a8000000002dc00000000098149600c20004d09a284000bc9792ea000bc80003c0780c80002a0540881101a034050000000000016a0000000002e000000000260000880001e00006800016,
    0x2ba574079590003b80000000000c1d83b0e61cc0c81902a05408811028000000000180000380700600c0d81b02e05c2780d00056c0000000054cb596b0040080c8000000000880000000004800000000b4800000000b08002d05a09a000000000b400000c000000000000d800006000000000460fa1f4a6800042084aa82c2ba000120240280000781a01602c038070060000000000058caf95f2b656c00157030060c418800006c0001702604c0d00f0005a4b29652c2584ae95d000568ea192050728000350640c81702e0001943406829c5380018500006c0000000004c000090841083d07a1e83d09612c2c8590128000000000e8000320000a800000000068000120000000030c618999332d65ac000212c658c0d00002c058030000020a0300600004c4b50112cc5980a0000000000000c00005000000018000038070060000000000058c0015f2b656cab9570000d8c418803606c0001702604c0d80f,
    0x920009b00e2dc5b8b4800000000b080024a0000c8190000582684d000214000f9004008b500003a074000a90000580901201c0380500000c000008012ca594b09612ba000ac9592aa098a880003c0000d00002c000090122c05800015c2ae55ca98002da5b4d28073ba7740e81d0320000a8150100202004026a4d4b696d0005a8000002ae0000f01e0ac1584680018a314000fe0004d8000000f20000000001e0000580000000001800000000b18002be57cad8002b0560aa1540005a40680d000768000060020040d81b0a80000000023c000ab1562a20000000065e0000d01a0a400045000016000218432644c80d8000000000980001e0000580000000001800000000b18000005a4000002c2000af15e2b45680000c0000000c0000700e01a0340d81b0520000000000015305e0bcc2011042084050000821040700e2fe5fc0d01a0000540000001a000000000320000a8000000000680001200000000,
    0x13443086000464000000005500700e5bc00002800004008018000760ec3987323c478001552a2544000050000000200002a0540001100003404809082104a9800000000b08002ba000ac80032200000000008000000000760ecb196300057cad95b00056000000000cbc0f81f00006c2a054118000000000004e00017002604d1b8000180000380700600c0881101a034050000000000015800000000162000578000140000400000c000000000040920009a80000000000169000000001610004e400025000084b31661242481d80027a000ba80003c0000000002c0000901201c0380500000c0000080d2ca594b09612ba000ac8002aa000ae80003c0780d01a02c0000901200000c2b05605a0b40002a04c0981102203c0001903205c0b8000292ea5d4001712da5b400015000000018000760000a8000000000000d012024a99530004b4000002c2000ae80004c0000000003c0000d00002c00000000,
    0x5a8b31660365880600c0000500781c01602c098000360400600c00005000160000000b18002be0000000000059000009000000068000a41484508a244488ad0002c4000000000320000a80000000006800012000000002c658c9a000000000b40002c800003000000000000360620c4000691422848a91529a53400186000070000000280000780f00002c0000004a000000000000740001902a0540881100004c0018803606c1381702604c0780f0000d8b31662c20000500a2b2564a694d30a6140981301e03c0001e0001584688d2584b0b216405c000b680013c0000500a084108a31462fc5f8750ea03401c128000000000e8000000000a800022000068000120000000000054c000052b4568c9000392724002015188e40080104e09c118230b616c00094000000001522ee5dc0500a0841088d11a2a4548000ea24448800159322644078000160000000000600000000012000000002b600000000,
    0x10c0000000059c001632c05800c0180005cc0000f000000000430b8170000942504a0b01600300600017300003c0000000e000018000240482504a2be000ad95b018030a98002c25840e01c0300000a0000200400600c00010c000002ce000b18002c05800c0182d200007800000000000430a4148450002504a0b0160030060b480001e0000000000e000018000380702a0542be000ad95b004008a98002d65ac0e01c0300000a0000200400600c00012400135000000b480000000017000000000130000440002c82c0380702a0540004f400030000074000000000540881101a034048090000180080e2ca594b09612ba574ac9592aa000af00003c0780d01a02c0000901205e0bc0007b2564acb196300057c100207260000c018028000000000001200000004a000b400002c0000881701a0340780f00002c1b8080080101b8372bc5780015f0000000015700054c0001b000000000130000000000b,
    0x1249b1362dc5b8028000000001a8000640c80d01a0000540000000001000023304608b5000000000001570000540881103603404809000018008012ca5941c1612ba000ac9592aa098a895103c0780d00002c000090120005a4b29652c2584ae95d000568fa992022728000360620c41682d0cc0003386729a534c300000c0000000006c000048000841083d07a22a454a694d30a614128000000000e8000320000a80000000006800012000000000000e8000000005780015a2aa5540680d5ba000030000000001d0000e21c47280023a474aa95501a0356e80000c0000000000001c000030240482504a2ac000a91522ae55ca98002c25840881101a0000480000a014008010000e8000002bc000ad0002aa5540680d0005a4000060000001d0000a41480008a23a474aa95501a034001690000180000000001c0000305a0b4328652ac000a9152004008a98002fc5f80881101a0000480000a01400801,
    0x12400135000000b480000000017000000000130000440002c859014028210420004f400175000074000000000540881101a034048090000180080e2ca594b09612ba574ac9592aa000af00003c0780d01a02c000090120005a4b29652c2584ae95d000568ea192050728000350640c81702e0001943406829c5380018500006c0000000004c000090841083d07a1e83d09612c042590128000000000e8000320000a80000000006800012000000000000d4b2965000588048092b4568a714e30c6181682d0520a4000250001744b09628c518bf17e000050001760002100500a0841089612c2c8590750ea03208412800000000128000000000a80002200006800012000000000260000000000002c0001300057c0000000058c0001f000000b1800118230801000cc000b817002e05c2200001e06c058000000000000306e0dc3786f00057cad95b2ae008001533106200d81b00005c0981303603c0580b,
    0x13443086232000000002a80000700e5bc00002800004008000030760ec3987323c478001552a2544028000000000000402a0540001100003404809082104a9800000000b08002ba000ac80032200000000008000000000000102a85505c0b80002904a0941082103a0001883105a0b40002a2ec5d8b90002dc5b800016000000018000760000a8000000000000d012024a99530004b4000002c2000ae80004c0000000003c0000d00002c000000000001249b00e2dc5b800169000000001610004940c8190000582684d10a0007c800004008b500003a0745480002c0000901201c0380000a000018008012ca594b09612ba000ac9592aa098a880003c0000d00002c000090122c0580ae0002ae55ca98002da5b4d28073ba7740e81d0320000a8150100202004026a4d4b696d2d40000000000055c0f01e0ac1580008d18a314000fe0004d8000000f20000000001e0000580000000001800000000b1800,
    0x2bc5780115a2d6000000000002a8710e22344680580b00e01c0180300004c00000248000ad8242ae55c0e01c0a81504608c00031000000268000b616c0200400000c00000000004000000000090000000015c000000001542ae55c0b016024000000000140000000025c0000c81902a054088112b200000000024000b4969012024111610b41684909203a0742a8082b2000b91721fa3f4000140000000000c00000000004000000001640000000015c2c05800700e2b005caa1542c25840680d00049403006004008120240b600000000000474000002a2000000007c8000000000000100003c0e61cc788f12524a40001c000000000140000000000c0000000000400000000003088110ae95d00056800156000000ad80032600000801018030220440f8000708e1234000000002b6000c98000020040600c00001c00003000000000452a4548ad95b2ae000a98002ba5740680d0120000280500200406000,
    0x2cc598b11622bc0000000058c00000000332000030060040080200407600000000000010ab15605c0b80695413c2780b0d621c4380700e2fc0003f07e04a2d8000ee000000000190000000001100000000009000000001692b256400156000000001540000000d0000000000900001a034048090821043c8792524a4088002ba000000000002e4000000d2000000000003640000029200000000000e3c0000000002800006000000000040000000015e03a074001570000580018800021808011092124040080080101b8370de1bc00162240480001582a654c018005a0e4c003c7830fed96c308ff1911c80003606c001bf000054000000000300000000001000000000590001602be57cad8002b0560aa15430e61c001bf0007dc1602c00009c118230b80004a09400050c000002ee00000000152000000000001c00015100007800056084108001870003f4000140000000000c0000000000400000000164,
    0x2c05800680d030560aa1542c25840700e00049802805002004118230001700000023c0000000000054800000000f8c000000060001d8000e81d0788f12524a40001c000000000140000000000c00000000004000000000042d400000000000588000002b400049092194328000130000000580008610c3d8020740e8b200000000009000000000050000821043c8791622c4748e9242484000030000000001d0000640000000004400000000024000002ae000a99532c4588af15e2b45691f1924ec7280981301e03c0580b0001103d87b2564acb196300057c0000008e000048090821043c87924e49caf95f00e484000140000000000c000000000130000000000d000024000002bc578ad010000120000002bc000780f02504a00600c0100200200400c0000000000048c0415c2b05600680d0120240684108a00000000000494ae95d0200400000c00000000004000000000090000000015c00000000154,
    0x2ae000a99532c4588af15e2b45691e9924ea7280a0140200400600c0860003e07c2584b0b21640005800000008e000048090821043c87924e49caf95f00e484000140000000000c000000000130000000000d00002400000]

def cutdata (r : ℕ) :=
  let i := r >>> 51
  ((cuts[i/4]?).getD 0 >>> (704*(i%4))) % (2^704)

private def routes (k : Bool) : List ℕ :=
  if k then [
    0x15800abc055c02ad015600aac055402a9015400a9c054c02a5015200a8c054402a10000000000000000000000000000000000015000a7c053c029d00000000005380000,
    0x17600bac05d402e9017400b9c05cc02e5017200b8c05c402e1017000b7c05bc02dd016e00b6c05b402d9016c00b5c05ac02d5016a00b4c05a402d1016854acc059e02ce016680b30059602ca016480b20058e02c6016280b10058602c20160acafc058002bf015f00af4057802bb015d00ae4057002b7015b3ca96653c02b5015a00acc056402b1,
    0x0,
    0x0,
    0x19080c80063e031e018e80c700636031a018c80c60062e0316018a80c500626a2f2018900c440620030f018754be8061a030c018580c28061203080183d4a8c060c0305018200c0c0604030101802eaac05febaa9017f00bf405f8fa9f017d80be805f2a2f1017c00bdc05ec02f5017a00bcc05e402f1017800bbe658602ee916ec8afc05db22a1,
    0x1a780d38069a7adc01a600d2cf5c8034a01a480d20068e03463d7400d140688a2f401a180d0806820340019fbab54067c033d3d7500cf00676033a019cd4ae406700337019b00cd406680333019900cc40660032f019700cb665f8faef019654bcc0656a2f33d7580ca80652032801939eb54064c7ace0192bcb0a654c032401919eb5c0644e2b3,
    0x1be80df006f6037a01bcaadb406f0037701bb00dd406e8037301b900dc406e0a2f601b7cad8e5638036e9573caaac06db2ac801b600dac06d4036995a5d4aad86a52b3101b400d9c06cc036501b200d8c06c4036101b000d7c06bc035d01ae00d6c06b4a2f501ac80d6006ae035601aad4cc406a83b5001a980d4a0671030601a8d4b22059e0350,
    0x1d280e90074603a201d08edbc07403b5901cf8edd8771c3b6c01cf00e747706a2f801ce0ede477223b7201cdbab60771aeb3f01cd00e640730039701cb00e5586a6039401c98edec07243b7801c8aadb80720038f01c742c5e15c50b7401c680e32168ea2f701c580e280712038801c380e18070a038401c180e080702038001bfb8c8c06fce2b4,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0xb1d124db126e5639749bc2add2c711638049bd58dcec6dd6369b1b2d8d76c6aca306696e58d1ac681633ab199d4bbec6516324b18f58c5ac61f6308b180d4a7ec5eb62ee01d900ec4076003af01d72ecc4075abb2f01d600eae6644fac401d554c140752a305b174d8b86c5b362d1b16558b0ac57762b501d43cbba656403a7b156d8a94074d629d,
    0x1eb1caf8e5a803d539702ad5407a803d3397300f49970203d101e800f3c079ca307397480f34079803cb75ca9cacc079472b901e480f20078e03c601e29cac586b472b7595800f10078603c201e0d4d40078003bf01df3ce9e65dafb2d01deaca840778b2a301dd80ee8077203b801dbd4cdc076c03b501da3ca76653803b371c254b3a674ce2b7,
    0x1f880fc007de9b1901f72adc1363a03ed01f600fad971e63da4d8f80fa807d2a30969a180fa007ce63d901f354bf407ca03e44d9000f8c07c4c3d701f0d4a9d86b753ab01f000f7c07bc63d801eeaadd407b803db798c80f6807b263d701ec00f5e078ca308b1ead8f46c79763c6b1e154cb6c77163b381cbc0da606750308b1d7d4b1205a363a7,
    0x2060102c081463e00204aadd808105bf4020396fed972263df020354e64b800a30b020296ff0080863de89c8bab680806eb410201010066712c3d802003af3186b803ff01ff00ff407f863dd01fdaadcd77bd0beb79bb42c6215c70b755def80fea1690a30a01fc80fe007ee63dc89b200fd807eae3b601fa00fce17a463db71c2b8c9807e4e2b8,
    0x20e0cc7866ca332019c42ad5c66ce041b19cbb2fcd970463e319c5290580834a30d697c01064083063e2020b8cbc4082c330c19ccc8fea47d523d791e7d4a8586ba3305020a81050082663e102092eb200822bac6020854f926656faa70207d4c30081ca30c19cec8e3246e3235b91a28cbce462922fa0206bcc926580fbab916fd4afe677922a3,
    0x2171ceece7927b4339e82ad44f692042d39ea32fc996fc63e83da62905c0858a30e39ea810add7fe63e775ca3ab380854eb373da6810a40850c3d90213d4add86bc73b5598201098084a63e602122ad400846bbbf02113cece65f2fafd0210d4bc6681cb2fa3da701080083e63e5020f1ecf5c7ec7b37020ebcad6654463e471c354b566752e2b9,
    0x21c010dc086c63ec021aaad5137dcac2f79fa4af6d970063eb4df7a906257daa31069accad8656352b8f9572caaa656ef2ac64df8010d18864c3da95a554aa586bf2b2f02198cc6c66c4331f19c2aad6066ccac3079a9810ca085063ea19c4c0f8a078ea30f0218810c2583663e995e9d4cbc085f2bbf19cc40daa067703099616d4b1a05a553bf,
    0x19d28111c088c63f10222aad6408883c310221b2fd1970663f002210cbe07872331202208f0d5d80063ef75cb3ab407876eb3902200cc2c66a63319021fbaf1466c0ec27021f0f0d8087a63ee8a002ad5808790be979c1c2c4e15bd0b70021da90661688a311021d0cc5466b8331d19bfb907866c8e3b7021cc306a179c63ed19c3b8c9e1858e2ba,
    0xb623a4c2d262a63f4498daada9386b6c32498f32fe9971863f34e1b2906ad832a313695f5af22d7756bd2b5d8d4bbad79b6bab4e1bdb0d2d860c3dbb5e254a7586c353a7a1d02ce3567214385a1bc50db686c54354797250cfa86614326a18dd0c3685ff42f269dddb0a6d84063f2b60a54c92d857b3e4a17350b5a858f42b8b61354ad6855553b3,
    0x2280113c089c63f90226aade50890ac35022632ff1972463f80225d4e29987aa31502250112667f863f789bcbab6db7f0eb42022454fe266ccc3dc8a1abaf3586c4ec2ba2222d0ed6878bb6489f72addd76cd442f79a4d10aa884663f65db3d105a8822a314a2043500e67bc63f5898ed0f9687b8e3b8a1ea50f2a878143b671c438ca2875ae2bb,
    0xb5d25ae66d7149b76b5b3dad4936f36b5fb5905ac2ad5ef6b184dbddae0ad622a317b575dab4ed57b6ae3b557daa7ed5b76aa74dbe5adaed6b16b75b56654a9586c76ac40228acf6167b853df89ec2adaca7f0ac347985c10d2085263fa2a00c0f8e0790a316b5a75acf2d6556b48b581dabbed6856afd81ccc0dae0679030ab59ad4b0a05a76b2d,
    0x2a061b14408ae63fe022b2adb10895b3f0022aecf7d971a63fd022a54e5d9876a319b627ecfe1d80663fc89c6bab590892eb3e022994f62670a53dd8a1dbaf2986c8ec2ab605db006d7f063fbb5efaada577f96bda79b642c5a15c30b735dfedafce168ca318022914f70a7ea53de89ae3907ca7eee3b9b5f85af8e17a36beb71c4b8ca6d7d0e2bc,
    0x22d1b15408b26402022c2aded0896ac36922a32ff666f664019225d4d9e686ca31b9221490ee67dedb8989a649085b715240f920354f7e663f23d891e848ef586cb23aaa6232cd7166c4640059b2aadc5787b4c18796a52ee697614bcca61b2906e9786a31a91cf48e3646e5235c897448cb2462b22fb79e4d307e982663ff917048b06984b22a4,
    0x3a281b14918b66405a62caadc90899b3efa6276cf799721b3fc522c54e219878a31da60552fde97bc640489b93ab6697f8eb40022decf7266c4c3dea5f7baf2d86cd4be7a5d1d2e2696ccbb91a58fd2bd977254b10a57552af2955d4adaa5bdd2d5e9596a31ca62bb4fd667b86403898ab9081c7f0e3baa5a6d2ca696054b4171c538caa9668e2bd,
    0x4a2d1b14e58b064079626aade1089bb3ee9604caf7666f12bfb522cd4d9657dca31f95d0cad92563b2b9195744aab256f32ac9962b6cf626636c3df95a64ac0186cf2b32022e1b15a08b664068229aadf20890ac37822054fc2669afb99820154c820792a31e9622b4e15a711b40089704aeba586b2bc181cd40db265d5030b89e84b04a05a92c24,
    0x22f6d03368a0640cda2d2adf508a0ac38da2e32ff99726640b522d29071987ca3216a2ebb129d80a640a75ce3ab71089eeb43622e311458866c3e07620d4ba586d153d55a2e1b152189864098603aade9089d0bec85cfc2c6615c90b76862ad4c7a1692a320022e9b15dc8a46408721d54d39c7f2e3bb8621bce5e65cdb3f471c5d4bae67a8e2be,
    0x235aebed75feb3c15d80811a9678604697d5b011a008ce046659e20119408c8046300000000000000000000000000000000007dda0118808c2046000000000008be0000,
    0x3deb01220090e048602429ccfc0908733902419cd04e68e733e024156e10e6887bb702409cd08e690734039a581200e68c047f023f1eeda76b47bb939a5011f4f78eec72023e2f03d7822b2c98df0811ed6596047a7d92811e408f004775966011d808ea047402399eee0f78c7bba8d83811c8f79004717e0e811c008defc683de7811b808da046c,
    0x0,
    0x0,
    0x1a238d26c0938049b024d56e3c093293e9024c24fae76e0f3da024bd6d8527da3430024b370be77d2d3108d9cc91a5a623247a024ad6f6e762634348e138d226783404945a35aea917554b4245d568124d684b54897d503d180092404915a132d18e68beb465024836d51b6acd4188d680123da83354697dd401238091a048c8de28122c09140489,
    0x3d761d1cce8fc04ac3a4156e50095674273a4256ffe76fc742a02551ead0e8587aba3a431d0ae77e4d3e78da89d1b9a7d0747202549eae0f59e7abc3a169d1b0f5a4747102542eea9775ab3325dd78129d6668ac947d783d230094c04a5599a8129268da04a302511eaecf5a27abd3d6eb91f4f5a7546c7e06812840940fc793d6f8127c093c049d,
    0x1dd1012f0097604ba025c8ebdc09703b11025b8ec2876a43b18025b0ebd476be3b0f025a8ec5076b63b1c8d91812d076c7547402598ec22760c3b161dc3012c876bb54a31a230d2646960349c0258d6ddc0960342f0257d6fb67688f35f025756c6a78595c1b6a4836bc9b5ea3b1a8d5a4b29076c354630256bee0275bcf4321dc24b1da779d2c65,
    0x2670ec8476d034381dc581334687cac961dcd01330099604ca1a208d241995e34961dcf01324099004c702630ebd0098a3b0e1a218d254695a34988a5ed6b74695e3b071dd001310098604c202608ebd809803b10025f8ec2676703b17025f0ebc876bc3b0d1a228d25c695c349a1a5ed6d2869635c2d7a568ec1a759e3b13025ed6b9476b55bd3,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x4e0e0136809b29cb7026c24dd139729370026ba4dd676da93734e5dd6d7526efbbea026b6efda77cad2da8d9659345a5b754774e5e6ef5e761bbbfa8e1081356782d54a55a542ecb17660b3ae5d99813516760ac8f7d62bd1dc09a754d259d8ad28e68ceb4a46a5136c99b650d3cc8d6081349a79b54667ddf0134409a0fc8e8dde8133e69255491,
    0x3e171b35809c47c8102709cb60f90672d002701cb68e5c472d63e42d6e18e5bc7c1e026f9cb6ce5c672d9397381378e5c354803e43d6fda76bc7c1f3972bb27cf850ec6e026eaf0857846b2ac8df32f1a9655cbc697d973d29409b8fcd15957a92ca68f154b43e4436f9677b27c208d871f1fcf85354727e111b35409b6fc628e0b9f202694c7c7d,
    0x4d90a5255292f64cc4a4cd6e02c993bbed4a4deef6e76a8f3ebb26226c1a785e9b09b24436ed9b770d3418d7dd9189a6856468b25e26c2275e49b0a8e07d91c1362964795e289539809ce04e60272d6dcc09c9bbeb82656ef6a767cf3180271d6c5a7855bbe36a39b6ae1b577bbff8d5259239a85754607a59beda675adbbf38dd5592867795548c,
    0x27816f80b7f3bc0b2e01013bf789eac982e031b3a809dccce52a2aa92cd996354ca2e041b3a409da04ec0275d6cea69d05bd92a2b1538d897c54e58a5756b46698b5bc65df02d38d69c804ea5a7356da409d25bdab26d16f5e764cf3758a71d6c20b7ecbbd72a2b95390a9d054e77262d6d1809d1bbe87a4abec2275705bdb8a5f56b86776d5bd1,
    0x19d21b35c09e89cd702798cdb939b0335692778cdce76e833694e6cd6d8c6700335892668cddc671ed2f68d9fc91a9a5ef247b4e6d0cdd6762e336b19ca4924c670524a75a3e2eb05758eb4125d652b3c56826ac8b7d543d19a69a154cf5a0a2d1d268c2b4766a5ab6db5b6dc33718d6c493506719546a7dd61b34809e4fca119ca813c6691b5493,
    0x3da79d288e9527cdf3a5556e54f9c073c53a559cf32770273ca3e709ec8ce79c7b273a561cf34e7a473cb8daa9d27ce7a3547d3e711ec98f6707b2939e99d274f676ec6c5a6eaeef57780b3005de12f24d6604ac897d7f3d24669b754d55981a92d268df54b26a6b1eca0f6747b2a8d7a39200f679546e7e081b33c09eafc703da29f37a6941549f,
    0x4df88f2f079883cba1e64d6e3079843c191e6656fea76d4f3f31e63d6d6c78649be21e66b705a77c4d3578d938f2c9a6b154761e6556f5e76129be38e0f0f2d137d554a419d19b36069ec34f482770cdb409ec335482658cdc2768ef3528a75d6c7066fc33576a4b36c35b61e3c1b8d5d4b28da86154657a5f8cdd275c4336a8ddbcb1d067032c63,
    0x27b8f0707866337d1e1d0f2d46726ac901e200f2dc797e3cb319ce292d5995b54cd1e210f2e479823cb61e6356d14797c3c1719cf9b369897f54ef765ed6b7e69975bcf1e220f2ec79863cb81e6456dc479803c181e65d6faa7676f3821e62d6c5278503c1619d09b365c9d634f3726356d2e69dc33517a57bed7675a43c1a8a6356b9e778e3355,
    0x4e1c5b32ad98e9c98b66124c5d39349313b65d24c61263893164e4e56d7d26355c32b656370aa77ced2bc8d995b295a57b5479b64dd6f6a76209c348e125b24678316c8c5e199b3ad69ecbcc1a27a56db97986b38fa2716ef667660f2e35e6256c3e7847bbe2b64336cf9b680d3b98d64db1dda77554687a54becea758ef3d28de0db19a77816c60,
    0x27c6f020f891bc0a3e25ab3cf789cac9a7e241b3b269eccce7de2ca92da696154c76dfcb53a289cf44eda26cd6ca269c9bbe57e2db13a5898154ec8a4bd6aee69815bb85db42d2b9696144c8a24e56d5a8987bbe9a243bef1a75fef348a25dd6bd67822bb5b6e291b3b5c9d8dced7263d6d0269d3bbe77a3f3eb467555bbf28a5b56b66775b5bcb,
    0x4dbea52cd296dbcef4a5c56e0939e6941a4a5d56fce76aef3e34e7a56d4928369b6a6a6fb6f29b796d3298d806f355a65554707a6ba6da675ec9b6b8e096f33d36e354a12a059b396d9d8bce5b67556dd579ceb3db826656fae7682f30ab67356c60a7fe53f36a40b6b59b5b2d41f8d5655345a84154627a5bbedce75b453fa8dd76f34a7799548e,
    0x27c97144b8a453fe2e29ef368a80aac952e2a1b398b9d6cce32a03a92dd995d54cc6e251b390b9da5ce92e7756cf1d9d15c292a04ef3998983bcea8a58d6b4e69915bc85dff1b38d69d25cea5a7556dacb9d95c342e77d6f8e7652f36b8a72d6c2a783ebbfa2a051b39dc9dbbcec726456d2269da53f27a4c3ec5a7578f4348a60d6b8e77735bd2,
    0x27d6f01b7897bc098e25ab3d3789aac9c7e014939649b154e6de2c292e2693354c26dc5c92c6493524c19242d6c064973bbe17e29b13a9898554ea8a4156ab669715baf5e1f533169980bcb1a65c2cd8e9960b361a655d6fa27668f2d3a64cd6c46784b5c196e1d1b3ba49e6dcc89270d6ccdb993bbe6a6423ed1a7596f3c88a5556b2a77875bc2,
    0x27ded15cf8b6744a8e2c6f364e898ac977e266f39d99eccce43a26a92e5996154c96e029b3a1a9d9bced8a79d6caa69cf5c203a276f3918987bce98a4d56af669875bba5dc9ad2f96981bcee5a6156d6299ed5c307a703ef467604f33c8a6c56bde7826bb8c3a27ef3a299d34ce87264d6d0a99c95c2b7a41beb86755cf4298a5cd6b6e77615bcd,
    0x27eed15a78b3b4548e26ef36128b0ac997e03ef39669e8cce64a2ca92ee693954c46dce35315a98fbceb8a70d6c0e69b35c147e2aef38d89892ce38a42d6abe69775bb1027e6f00b7891bc078e034135f7899549b7dcd41262090704b78e2a292ea690954ba6e20cb2fa596d2cae965556cd6592f5c267e201b3be09c0fccc964156b3269575bc4,
    0xde2f1b3c119f064f9567d56e9109f75c47667e5702e7747b451527ed6e8a788dbbf1767f5713e7815b4528dd0ef35a78af5488627feef827741bbfe8e22bb28a7888ec73027fed156789db4538e04ef35f68b6ac9b7dcfbd32a69c554da8e2b292f2690f54bc027f6efe67811bc058dcf39207789554867e21c32ce19530c958e213937e18fd54ac]
  else [
    0x9800480022b80800080003c001c000d00060002c0014000900040001c000c0005000000000000000000000000000000000000020000c0004000100000000000000000,
    0x260012c00947822002480120f07000470023001140088004300211e078008278170020000fc007c003d001e000ec00740039001c1e080006e781c001b000d4006800330019000c40060002f0017000b40058002b0015000a400500027001300094004800230011000840040001f000f0007400387816000d8006800320018000b80058002a0014,
    0x0,
    0x0,
    0x3e001ec00f40079003c0e1c000ee3854003b001d400e8386900398e1b800e4a0500038801c000de006e0036801b000d638510035001a400d0006700330019400c9582300318018800c2b85800300017c00bc005d002e0016c00b40059002c0015c00aca04f002a8015000a6d85000290014400a0004f7c0d80138009af8188c0bc808e700d2005,
    0x539c27ce14600a600529c2540148709c00519c26ce140709e0051002840140a052004f9c274013c009d004e3a0e40136009a004c80260012e0096004a802500127583900492c0b9606000915818ac0ac0120b02d0047bc02c011c008d00460022c0114a051004480220010e00860042802100106008200408020000fe007e8c33001f67048e016,
    0x6580328019200c80063aa2ec018c00c500620030c018400c10060002fc017ca053005eb41bda0e000bc94244a03c0177282d005d002e4017000b78c4aca17e70e5582b005b0e1e8016a3877005a0e1bc0166385300590e1d00162386800580e1ae712638500057802b8015ad8aa0056002ac0155585d00548e1ca012638648c1b002a20069580d,
    0x76803b001d6387c00752a2f4716c00e900740039d91aa00e61c690e1c401ca385500720038c01c400e100703a0f001bee89c006f0e1d87164386a006e8037071535847006d8036801b200d8006baa2f001ad58c5006ac21d2108908c2006a0034e7140a05400690e1e07168387300688e1b47160385200680033c019c00cd00660e19a7082e017,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x4c3e5839ac1c2986ab06c2a30930e758cdb06458306c17960b74c3ba61a271549864b0533427ac13b6096b048d8236c10d587e4c3ca61a6c0dc98678c2c5816670a158185c19003d401e8b8260079aa2ad705958a800793c20001e200f05c17ae096709ab8236c115810ec07ad81cb017d809db03f60187c06003bc01dcf8098c045802670055801,
    0x3c539c40ce20878890082aa2b0f13358dc00821c401919c71023c511e216719ca06600819c40402040101746e3a0d40200e8943c521e21cf12e78838c56003fcf1275835007f2c18160c2b8f958312c17401fab05f007e3c06801f600fa007c803e270fea0653c531e220f13078863c509e210f12c787d7c2e003dc01ecf8598c291e20a70335816,
    0x8ca4311218e61094864a42f8023090c2486524305218a90c3008b8045a7176a068008ab40f9a07e6108008a0044c0225588d008880440021ec1068c46563ea70d75827008700434021861070085aa30c021558b70084bc30c0210590600838041a7106a0676c44b440ac202d8838c7cd83e9b10d58597c35402de012cf8678c13563c270395809,
    0x96804b00256590e00952a310b23d58e60094b248591ae610d2c921642671bea06a00940049c024c610c74713a0f8024ae89e00921642cb23859078c6a3a409816158430091ac4840244610b0090aa304024158c18473bc1d6108b08c3008fee4427136a069008f16430023a590a008e16420023758967c5d0046a7200f8b78c583820e7074e01c,
    0x4c8c804d8026a6111009a2a2b5322f58d30099b2469919e61104c8c2643e7170a06b0099342b5a15c610f0098804c2721f588b7c84a6441322d21068c42c83e270d158255c492c3cd61e8b88c587aaa2a1712158ab7c7e3c138025ef8fa5c48ae22e70b558516c38c834e417ed86b9050c822db0dd20577c15004ba71e2f8278c0f4809670152007,
    0xa09c100e08c611538249c0d8f27e703c38251c0e8e082703e00a0284c4e088a06d38259c0f4e086703f38239c0cce08a7039009f9e4e0027cc10838241c0d58162703b009eac0416022611458092c0340278b00f009dbc00c027461138c8a284c2711ca06c6c8a804e4027061128c98804de721158847c47bc3be71f6f88d8c36b82127050e01d,
    0x18760c32061b030ca1870aa2a861b430bc18730c2dc619a30c118718c2ba7184a06f1874b414da0a830c59423ca036518b282b18738c2e4619e30c38c4e4a17670e9582d00a30e4d4028a611700a22a2b8028758bf00a13c33e027c61168c8e4043e712ea06e6c5e8c2fc61a6d8bb186e0c2a1b179585f7c59402e2012f00688c1e0c2ae006f580f,
    0xa50c32c61b6611918720c2bc728c30bd18740c2e861a030c41ca40e4c861aaa07118750c30061a830c7186eba0d861aee89500a48e4cc7284c10918700c2b18165584818758c31861ac30c9186f8c2a861b230bb1872c21ca108230be18710c2b61140a07000a40e4d07288611800a38e4c5c23958a17c6a8c2e0619c30c27068b82167088e01e,
    0x4c65a44cd226898ba489aaa2e1318158cf489b3c44191a6611a4c63262e2715aa0726c81b421da110d900b47ada3bdb20358804c64262e5317e98b78c30563de70a7581a5c5b5037e81acb8b0a063502ed716740aaa0525026e81214083a03bd01ae70bd40506c20344e1a272d83a8c79d64b9b07b584e7c1c500ea8059401c8c08563be701d5803,
    0xa8ee4ac02a0611e00a7aa31cf29758e100a73248991b3b90c00a6ee46271aca07300a634499a24e611d7471ba0fe7241589d00a5ee4818286c10a8c60564058167583d5ca32c35d61b2611c586d2a315728758bc7c9fbc1167279b9088c8bee43e7121586e6c8f504968240611ba08c5044a721558867c4cd040271faf8968c39b821a7058e01f,
    0xb476241d920f168e7483d241cad1c69074483dda1a6d0a89075b46d5a33ed0e0a074b425b4081a0436845b4095a00ed07f680bb4655a2e6d15d68c3b418da06a70df58295c919a54802a6611f00a92a2e5724158b97c99bc2e6727159108c85c0442710f58696c4fda262d110d89bb4315a139b13b585b7c3b402e6013100698c175a2027041580b,
    0xab1448ca25061232894aa2e9029958e728951447d91a851212caaa84ce71c4a076289594480a24a5122746fba0e8a24ce89b00aa965498288c10b8c6bba4018169584528962c42d621861215886aa2dca24f58c384733c1a6108708c18c909446a713ca0756ca61654c02a861208ca2384e1c23b58987c625a4427204f8c18c5a3821e707ce020,
    0xac6e4ab729e612400abaa325029b58d87caaee48591b5b90b8ca6ee45e718ca0776ca434389a1c7b91c8ca06e452723158917c924847e422f21078c51483e670ef582f5c6dac511628ab8d4a49aaa2fd71ad58ae7c823c26291e949025c6c2e34e70c358546c6948352418120b090514823240e720587c23524e271e8f8438c214809a70232008,
    0xac9c530e29c612838a7aa301029d58e338a83248191ac612750aba84d271b2a078a495b4476921861267470ba0f67244e89d7ca73054d828ac10c8c63ba405816b583fa475ac2d1616b48e2a43d5214e91b3486fa425520829023483ea464d22b6906158706c941a55272a661258c9a384e6721958887c51d221e90c3489e8c3c382227060e021,
    0xad9a55522ae612994a7aa319029f58da94954a42d91b129218ca7a84d67192a07a94754a2d250f128d79424ca042518f282e7c94ca54a726ac10d8c52ca18270f5583100ad6e4a7729db92480aaaa32a029758c87ca4bc39e027fb9098092404467148a0796c724a5125268d8df8c82ca3cdb1c358627c6f402ea0133006a8c24d63d600715812,
    0xaf9a55912b2612d54adaa32d02a358ec64aeb248d91b6612c50ac6e46671d6a07c00af3a531d250612b74723a1027256e89f60ad6e48d828cc10e8c753a40d816d584b00aeec556129c612a8494aa32102a158ca8474421da108d08c48c95284da1146a07b00ae6e4a37299b91e70a46e455c23d58a67c74424ce1208f8e67069382267094e022,
    0xb92c5bc02e2017000b7ac5b402dc016d00b6005ac02d4016900b40059c02cc0165000000000000000000000000000000000000b20058c02c4016100000000002c00000,
    0xd39c678e34601a600d29c6500348719b00d19c668e340719d00d1006840340019f00cf1c670033a019c00cdd65f40334019900cc0065c032c019500ca0064c0324e97d00c880640031e018e00c6806300316018a00c48062272d4018700c3006140308018300c1006040300017f00bf005f402f8017b00bd005e402f0017700bb005d402e80173,
    0x0,
    0x0,
    0xee0076c03b401d900ec0075c03aca9cb00ea8075003a601d200e880740039e01ce00e680730039601ca8ccdc85b40393218a00e40071c038c01c500e2486f0038601c200e0ac6f8038001bf00df2c6f0037a01bc00dd806ea72f001b900dc006dc036c01b500da346cc036601b200d8d6630036001af00d73c5e4035a01ac00d5806a8035201a8,
    0x10180808040279e90100007fcf3e4a9c400ff007f403f801fb00fd1e79403f279e000fc007dc03ec01f58cd8d65d403e801f300f91e79c03e279e400f85677c03dee97b5cc8807b803dab98600f6566a97316a9c27cb6007ae72c4f9695cc72e61403d4b98300f4807a003ce01e600f2b864c03c879df00f18078a735a01e100f00077c03bc01dd,
    0x1128c88c0448022301110c8200442a9c901100c862738c021f010f28825941a321d6ce6808740438d9c98cbf5659db3943215010d8086804320218010bd66dc042c0215010a0084c0424021101085675c041ea9cc01074073e0340020d01062882203f2020b010534824041202088cf2d661653a129b701038081a73f8020594d0ca61404092967,
    0x11f0c8946466023d191c0c8280478a9cd011d8c86c64503220011d28829941c0239011c0c878646032228d155668464643217011b808d98450023575153a7940468e97e01198c884646232240119567400462a9ca7d070c85a732cfa0d01180c824045e321c0117008b40458022b0115386500452e1f001140c86613e309c60113d67fe132c0226,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x12d2475523b0025948ed2473c04b091d348eda474a739691d4012ba885923ae02566cfc0095404a8d9f48cc6d65adb3eb5a4b01298094a743802510128566e8049fb24401272c635631e024d58c82c6280498b18c7cf18092e7308f9e1012528854049202480123b4601a30202468cf656620048a02440121bc5ae73d402420120d67ac0480023f,
    0x1339c7e0e3fc7a6239001c7c0f4caa9b139009c7d0e3f271f601332885ce3f87a5d39011c7d4e3f671f78ce2565ece3fa71f301329a955845e7a6038ffba77c04c8e9755ce09a94004c6b9b88d28566bd737aa9af7cbd5691272ccf9775cdfae6de7492b9b501311a951a4aa02618d0bb866404c0e1f3012fbc6ea736c025e012ed67cc04b8025b,
    0x4d12d88dac45a9a1bb109d6819343ca9cfb0edd871e736761d44d10a6866c3989a166ccf5865ec302d99a8cb7d658db339616b4d11a686a74129a18b0c8585e6c43b618801382c9b404de026e0136d675004d8a9d47d104074a733afa1f0135a886203f7b251b1013479da3d161fd8cdf565e6c3ef61ba01353c71e73ec0269b0f75678804d161eb,
    0x140949e4a4f80280293f568d804fea9d5013f149de7458ca6d013ea886d9421b259013e149e274e9b2758d085665dd4e9b255013db09dd8461b26e75163a79c04f4e980013c9a9dec4eaba778d36d671c04f0a9d27cead694a7300f9d2013ba886ac4ab0a52013b009d404e802738d193866804e4e1f4851b3c86a73cf09c70138d67f6132fb246,
    0x1d1e8e76c742639d91d168e7307422a9b31d1b0e752739e39c71d158e728740c39b26d050e75e43ae39d08cca565b5b411218c1d1a8e748741a39c590ffd66f0740a39aa5d272c7b163daba4a58f7567097498a9aa7cd71a91272e8f9ac5d26d685674b8ba481d1cb472da39839ce8cf856628741639af01423c62273bc02831d130e708050439a8,
    0x3cd39a91ce50c79820143d6898f330a9ab01431a91a7408ca683cd11e5f9940879766d239a91674d0da458cd5d65cdb48cea5b3cd21e600f32c797c75133a774f324e9735cb91a904050ab9688d20d66a172dca9a87cb21a8fe72c0f9615cb82e59e7480b9653cd31e604f32e797f3cd09e5f4f32a79757d21bc7ae7352fa423ccf9e5ee75047973,
    0x4d2d1a94c05129a5301445682d34aea9b07d351a9467386ca694d2c28871940a9a4f6cda1a93e749ed9b08cbb56595b3655a484d2c9a94a742c9a518d2ed66d534ad2a481d1e0e768742439d61d160e72c741e39b37d140e74e734039c61d148e72603f839b0951cb4871a43b2a0b8cf05660e539d29b51d1a0e73e73f239c394cfca60c74092965,
    0x1d1f1a968651639dc1946568e47428a9b401469a9667468ca6a1d170e735940e39b401461a96274f432888d13d667dd4e2ea5d1d1b8e754741c39c87513ba780740ee97601459a95c651432898d38d67380514a9b27d039a95a7324fa05853d2887614c90a4f1d1d0e760742039d11d153866c741839b1851a4285a13df09c31d138e712132439ab,
    0xb51ea488124456a35491256836d456a9c6b511a487e73936a18b508da836d4116a056cf4da7eed3ead9e48cc3565a5b3cd69e1b4ecda74ad39569c5b4dfd66e6d36569ac5d45ac8416425b27a5909d67317514a9d77cff56956731ef9fba144d687674c7b24fb4d334676d3396995b4c75661ed2ff69777d433c65e73dbb268b4b85a5a6750b6961,
    0x14a9a9f0e525b27f014a568b40526a9d80149569d67424ca6f0148a88799425b2586d3e509d274dfb2748cec56605d4eb42540148309e18463b26c7516ba7a18514e9815d19d08b28424ba30a0ed506cd746341cb7cd1d060272e3419da11250826831f421c0147b49d1a4ebb2728d1138670051ce1f5a100d079e738141f68d44567de83dbb245,
    0x4cee1a9a9251099c84944d681533a2a9c37d299a9a67360fa514ceb26719941699c36cc11a9a2748ad97c8cb456585b2ff5a424ceca671d33a099c58d25566b1339d5a832d401a9b4b4ea5a6e8d3bd6748b4e6a9c77d0dc07527334fa18b5372887e03fa5a696d31347d9a3eeda608cdc565ddb4c35a5eb52cbc75273e96a51b526d6786d48d6a42,
    0x2d409a9c1151e5a70294b568d4b4eca9c8014b1a9ba7452ca6b2d3da888194185a6a6d479a9b274e4da8e8d0656655d4e4ea602d3e969b584645a6b7514ba790b4e2e97c5d381a9ad151cba6b8d35d671574d8a9c57ce45694672f8f9c55d375686274c10a512d3f969bcb4e85a6c8d1838674b4e4e1f6851ac286273c909c52d3d567ee132a5a68,
    0x14c1a9f91529b27d8d4a5684f6522a9da7d3f489b673b5b26d014ba88859427b2576d1c4884243b122328cd2c85be4445218d7d4b6c9de7449b26b9100486fa751321eca51e2c8ca94634a29a510d672a941ea9d07cf9527d2731749e4a4eb52726937b49b06d46348b1a45bb2718d00566424511b250a4d25266a9317497c8d43d67ba92ddb241,
    0x3d4a9a9d915207a8f554bd68acf520a9d17d481a9ce741eca6c3d48a8889941ea2886d3b1a9ca74d8da728ce8d65fdb4e6ea613d499a9d674627a8e7515ba79a7514e97f5d0a1a9c69514ba0c8d2bd66c9741ea9ce7ccc5691a72dcf9955d08d68227498ba0ba53f9a9d274f14a728d0f5667294d8e1f77d32bc7f6737b4a60a52c567d694994a45,
    0x4d4c1a9ed152262968d48d6845352ea9d67d3dd69ba73acca6e9548a88919422a2896d171a9ea74b0da298cd1565c1b4575a4d953eca9de74432a6b8d33566fe54af2a4a014cec9fa0525b27b813f5676f6520a9db7d1dc075603470220814b2888e03fdb253951d4a8c2543d2a0c8cfd5663a53a329b87d46bc8da7403b26a94d14a61a050d2968,
    0x14d9aa05152bb281554c568f7652aa9dc654c9aa027478ca70d94c288959429b25a6d4d1a9fe74feea8f8d1d56699d4ecea62d94cb09e58467b27075173a7a58516e9825d4c9a9f51527ba968d3ed67661520a9d97d1bd69667348fa35853dd688e14cb0a53014d6c9f1c4f9b276711c3867b651ee1f8851bc286e13e509c871465680a1331b247]

def move (k : Bool) (n : ℕ) :=
  (((routes k)[n/64]?).getD 0 >>> (17*(n%64))) % 131072

def verifyRep (i : ℕ) := checkRep i (record i) (cutdata (record i))

def verifyMove (k : Bool) (n : ℕ) :=
  let z := move k n
  checkMove k n (record (z%2048)) z

end Fourteen.Signed

end

section
namespace Fourteen.Signed

abbrev Pass (f : ℕ → Bool) (s n : ℕ) := ∀ i : Fin n, f (s+i.val) = true

lemma Pass.join {f : ℕ → Bool} {s t m n : ℕ} (a : Pass f s m) (b : Pass f t n)
    (h : t = s+m) : Pass f s (m+n) := by
  intro i
  by_cases hi : i.val < m
  · exact a ⟨i,hi⟩
  · have hb := b ⟨i.val-m,by omega⟩
    change f (t+(i.val-m)) = true at hb
    rwa [show s+i.val=t+(i.val-m) by omega]

lemma Pass.all {f : ℕ → Bool} {n : ℕ} (a : Pass f 0 n) (k : ℕ) (h : k < n) :
    f k = true := by
  simpa only [Nat.zero_add] using a ⟨k,h⟩

end Fourteen.Signed

end

section
namespace Fourteen.Signed

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x0Box : PLift (Pass verifyRep 0 8) := ⟨by decide +kernel⟩
private theorem orbit0x0 : Pass verifyRep 0 8 := orbit0x0Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x1Box : PLift (Pass verifyRep 8 8) := ⟨by decide +kernel⟩
private theorem orbit0x1 : Pass verifyRep 8 8 := orbit0x1Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x2Box : PLift (Pass verifyRep 16 8) := ⟨by decide +kernel⟩
private theorem orbit0x2 : Pass verifyRep 16 8 := orbit0x2Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x3Box : PLift (Pass verifyRep 24 8) := ⟨by decide +kernel⟩
private theorem orbit0x3 : Pass verifyRep 24 8 := orbit0x3Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x4Box : PLift (Pass verifyRep 32 8) := ⟨by decide +kernel⟩
private theorem orbit0x4 : Pass verifyRep 32 8 := orbit0x4Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x5Box : PLift (Pass verifyRep 40 8) := ⟨by decide +kernel⟩
private theorem orbit0x5 : Pass verifyRep 40 8 := orbit0x5Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x6Box : PLift (Pass verifyRep 48 8) := ⟨by decide +kernel⟩
private theorem orbit0x6 : Pass verifyRep 48 8 := orbit0x6Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x7Box : PLift (Pass verifyRep 56 8) := ⟨by decide +kernel⟩
private theorem orbit0x7 : Pass verifyRep 56 8 := orbit0x7Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x8Box : PLift (Pass verifyRep 64 8) := ⟨by decide +kernel⟩
private theorem orbit0x8 : Pass verifyRep 64 8 := orbit0x8Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x9Box : PLift (Pass verifyRep 72 8) := ⟨by decide +kernel⟩
private theorem orbit0x9 : Pass verifyRep 72 8 := orbit0x9Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x10Box : PLift (Pass verifyRep 80 8) := ⟨by decide +kernel⟩
private theorem orbit0x10 : Pass verifyRep 80 8 := orbit0x10Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x11Box : PLift (Pass verifyRep 88 8) := ⟨by decide +kernel⟩
private theorem orbit0x11 : Pass verifyRep 88 8 := orbit0x11Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x12Box : PLift (Pass verifyRep 96 8) := ⟨by decide +kernel⟩
private theorem orbit0x12 : Pass verifyRep 96 8 := orbit0x12Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x13Box : PLift (Pass verifyRep 104 8) := ⟨by decide +kernel⟩
private theorem orbit0x13 : Pass verifyRep 104 8 := orbit0x13Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x14Box : PLift (Pass verifyRep 112 8) := ⟨by decide +kernel⟩
private theorem orbit0x14 : Pass verifyRep 112 8 := orbit0x14Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x15Box : PLift (Pass verifyRep 120 8) := ⟨by decide +kernel⟩
private theorem orbit0x15 : Pass verifyRep 120 8 := orbit0x15Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x16Box : PLift (Pass verifyRep 128 8) := ⟨by decide +kernel⟩
private theorem orbit0x16 : Pass verifyRep 128 8 := orbit0x16Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x17Box : PLift (Pass verifyRep 136 8) := ⟨by decide +kernel⟩
private theorem orbit0x17 : Pass verifyRep 136 8 := orbit0x17Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x18Box : PLift (Pass verifyRep 144 8) := ⟨by decide +kernel⟩
private theorem orbit0x18 : Pass verifyRep 144 8 := orbit0x18Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x19Box : PLift (Pass verifyRep 152 8) := ⟨by decide +kernel⟩
private theorem orbit0x19 : Pass verifyRep 152 8 := orbit0x19Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x20Box : PLift (Pass verifyRep 160 8) := ⟨by decide +kernel⟩
private theorem orbit0x20 : Pass verifyRep 160 8 := orbit0x20Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x21Box : PLift (Pass verifyRep 168 8) := ⟨by decide +kernel⟩
private theorem orbit0x21 : Pass verifyRep 168 8 := orbit0x21Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x22Box : PLift (Pass verifyRep 176 8) := ⟨by decide +kernel⟩
private theorem orbit0x22 : Pass verifyRep 176 8 := orbit0x22Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x23Box : PLift (Pass verifyRep 184 8) := ⟨by decide +kernel⟩
private theorem orbit0x23 : Pass verifyRep 184 8 := orbit0x23Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x24Box : PLift (Pass verifyRep 192 8) := ⟨by decide +kernel⟩
private theorem orbit0x24 : Pass verifyRep 192 8 := orbit0x24Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x25Box : PLift (Pass verifyRep 200 8) := ⟨by decide +kernel⟩
private theorem orbit0x25 : Pass verifyRep 200 8 := orbit0x25Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x26Box : PLift (Pass verifyRep 208 8) := ⟨by decide +kernel⟩
private theorem orbit0x26 : Pass verifyRep 208 8 := orbit0x26Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x27Box : PLift (Pass verifyRep 216 8) := ⟨by decide +kernel⟩
private theorem orbit0x27 : Pass verifyRep 216 8 := orbit0x27Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x28Box : PLift (Pass verifyRep 224 8) := ⟨by decide +kernel⟩
private theorem orbit0x28 : Pass verifyRep 224 8 := orbit0x28Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x29Box : PLift (Pass verifyRep 232 8) := ⟨by decide +kernel⟩
private theorem orbit0x29 : Pass verifyRep 232 8 := orbit0x29Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x30Box : PLift (Pass verifyRep 240 8) := ⟨by decide +kernel⟩
private theorem orbit0x30 : Pass verifyRep 240 8 := orbit0x30Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x31Box : PLift (Pass verifyRep 248 8) := ⟨by decide +kernel⟩
private theorem orbit0x31 : Pass verifyRep 248 8 := orbit0x31Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x32Box : PLift (Pass verifyRep 256 8) := ⟨by decide +kernel⟩
private theorem orbit0x32 : Pass verifyRep 256 8 := orbit0x32Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x33Box : PLift (Pass verifyRep 264 8) := ⟨by decide +kernel⟩
private theorem orbit0x33 : Pass verifyRep 264 8 := orbit0x33Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x34Box : PLift (Pass verifyRep 272 8) := ⟨by decide +kernel⟩
private theorem orbit0x34 : Pass verifyRep 272 8 := orbit0x34Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x35Box : PLift (Pass verifyRep 280 8) := ⟨by decide +kernel⟩
private theorem orbit0x35 : Pass verifyRep 280 8 := orbit0x35Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x36Box : PLift (Pass verifyRep 288 8) := ⟨by decide +kernel⟩
private theorem orbit0x36 : Pass verifyRep 288 8 := orbit0x36Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x37Box : PLift (Pass verifyRep 296 8) := ⟨by decide +kernel⟩
private theorem orbit0x37 : Pass verifyRep 296 8 := orbit0x37Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x38Box : PLift (Pass verifyRep 304 8) := ⟨by decide +kernel⟩
private theorem orbit0x38 : Pass verifyRep 304 8 := orbit0x38Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit0x39Box : PLift (Pass verifyRep 312 8) := ⟨by decide +kernel⟩
private theorem orbit0x39 : Pass verifyRep 312 8 := orbit0x39Box.down

theorem orbit0xspan : Pass verifyRep 0 320 :=
  (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join orbit0x0 orbit0x1 rfl) (Pass.join orbit0x2 (Pass.join orbit0x3 orbit0x4 rfl) rfl) rfl) (Pass.join (Pass.join orbit0x5 orbit0x6 rfl) (Pass.join orbit0x7 (Pass.join orbit0x8 orbit0x9 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join orbit0x10 orbit0x11 rfl) (Pass.join orbit0x12 (Pass.join orbit0x13 orbit0x14 rfl) rfl) rfl) (Pass.join (Pass.join orbit0x15 orbit0x16 rfl) (Pass.join orbit0x17 (Pass.join orbit0x18 orbit0x19 rfl) rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join orbit0x20 orbit0x21 rfl) (Pass.join orbit0x22 (Pass.join orbit0x23 orbit0x24 rfl) rfl) rfl) (Pass.join (Pass.join orbit0x25 orbit0x26 rfl) (Pass.join orbit0x27 (Pass.join orbit0x28 orbit0x29 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join orbit0x30 orbit0x31 rfl) (Pass.join orbit0x32 (Pass.join orbit0x33 orbit0x34 rfl) rfl) rfl) (Pass.join (Pass.join orbit0x35 orbit0x36 rfl) (Pass.join orbit0x37 (Pass.join orbit0x38 orbit0x39 rfl) rfl) rfl) rfl) rfl) rfl)

end Fourteen.Signed

end

section
namespace Fourteen.Signed

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x0Box : PLift (Pass verifyRep 320 8) := ⟨by decide +kernel⟩
private theorem orbit1x0 : Pass verifyRep 320 8 := orbit1x0Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x1Box : PLift (Pass verifyRep 328 8) := ⟨by decide +kernel⟩
private theorem orbit1x1 : Pass verifyRep 328 8 := orbit1x1Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x2Box : PLift (Pass verifyRep 336 8) := ⟨by decide +kernel⟩
private theorem orbit1x2 : Pass verifyRep 336 8 := orbit1x2Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x3Box : PLift (Pass verifyRep 344 8) := ⟨by decide +kernel⟩
private theorem orbit1x3 : Pass verifyRep 344 8 := orbit1x3Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x4Box : PLift (Pass verifyRep 352 8) := ⟨by decide +kernel⟩
private theorem orbit1x4 : Pass verifyRep 352 8 := orbit1x4Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x5Box : PLift (Pass verifyRep 360 8) := ⟨by decide +kernel⟩
private theorem orbit1x5 : Pass verifyRep 360 8 := orbit1x5Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x6Box : PLift (Pass verifyRep 368 8) := ⟨by decide +kernel⟩
private theorem orbit1x6 : Pass verifyRep 368 8 := orbit1x6Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x7Box : PLift (Pass verifyRep 376 8) := ⟨by decide +kernel⟩
private theorem orbit1x7 : Pass verifyRep 376 8 := orbit1x7Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x8Box : PLift (Pass verifyRep 384 8) := ⟨by decide +kernel⟩
private theorem orbit1x8 : Pass verifyRep 384 8 := orbit1x8Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x9Box : PLift (Pass verifyRep 392 8) := ⟨by decide +kernel⟩
private theorem orbit1x9 : Pass verifyRep 392 8 := orbit1x9Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x10Box : PLift (Pass verifyRep 400 8) := ⟨by decide +kernel⟩
private theorem orbit1x10 : Pass verifyRep 400 8 := orbit1x10Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x11Box : PLift (Pass verifyRep 408 8) := ⟨by decide +kernel⟩
private theorem orbit1x11 : Pass verifyRep 408 8 := orbit1x11Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x12Box : PLift (Pass verifyRep 416 8) := ⟨by decide +kernel⟩
private theorem orbit1x12 : Pass verifyRep 416 8 := orbit1x12Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x13Box : PLift (Pass verifyRep 424 8) := ⟨by decide +kernel⟩
private theorem orbit1x13 : Pass verifyRep 424 8 := orbit1x13Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x14Box : PLift (Pass verifyRep 432 8) := ⟨by decide +kernel⟩
private theorem orbit1x14 : Pass verifyRep 432 8 := orbit1x14Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x15Box : PLift (Pass verifyRep 440 8) := ⟨by decide +kernel⟩
private theorem orbit1x15 : Pass verifyRep 440 8 := orbit1x15Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x16Box : PLift (Pass verifyRep 448 8) := ⟨by decide +kernel⟩
private theorem orbit1x16 : Pass verifyRep 448 8 := orbit1x16Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x17Box : PLift (Pass verifyRep 456 8) := ⟨by decide +kernel⟩
private theorem orbit1x17 : Pass verifyRep 456 8 := orbit1x17Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x18Box : PLift (Pass verifyRep 464 8) := ⟨by decide +kernel⟩
private theorem orbit1x18 : Pass verifyRep 464 8 := orbit1x18Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x19Box : PLift (Pass verifyRep 472 8) := ⟨by decide +kernel⟩
private theorem orbit1x19 : Pass verifyRep 472 8 := orbit1x19Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x20Box : PLift (Pass verifyRep 480 8) := ⟨by decide +kernel⟩
private theorem orbit1x20 : Pass verifyRep 480 8 := orbit1x20Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x21Box : PLift (Pass verifyRep 488 8) := ⟨by decide +kernel⟩
private theorem orbit1x21 : Pass verifyRep 488 8 := orbit1x21Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x22Box : PLift (Pass verifyRep 496 8) := ⟨by decide +kernel⟩
private theorem orbit1x22 : Pass verifyRep 496 8 := orbit1x22Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x23Box : PLift (Pass verifyRep 504 8) := ⟨by decide +kernel⟩
private theorem orbit1x23 : Pass verifyRep 504 8 := orbit1x23Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x24Box : PLift (Pass verifyRep 512 8) := ⟨by decide +kernel⟩
private theorem orbit1x24 : Pass verifyRep 512 8 := orbit1x24Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x25Box : PLift (Pass verifyRep 520 8) := ⟨by decide +kernel⟩
private theorem orbit1x25 : Pass verifyRep 520 8 := orbit1x25Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x26Box : PLift (Pass verifyRep 528 8) := ⟨by decide +kernel⟩
private theorem orbit1x26 : Pass verifyRep 528 8 := orbit1x26Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x27Box : PLift (Pass verifyRep 536 8) := ⟨by decide +kernel⟩
private theorem orbit1x27 : Pass verifyRep 536 8 := orbit1x27Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x28Box : PLift (Pass verifyRep 544 8) := ⟨by decide +kernel⟩
private theorem orbit1x28 : Pass verifyRep 544 8 := orbit1x28Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x29Box : PLift (Pass verifyRep 552 8) := ⟨by decide +kernel⟩
private theorem orbit1x29 : Pass verifyRep 552 8 := orbit1x29Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x30Box : PLift (Pass verifyRep 560 8) := ⟨by decide +kernel⟩
private theorem orbit1x30 : Pass verifyRep 560 8 := orbit1x30Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x31Box : PLift (Pass verifyRep 568 8) := ⟨by decide +kernel⟩
private theorem orbit1x31 : Pass verifyRep 568 8 := orbit1x31Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x32Box : PLift (Pass verifyRep 576 8) := ⟨by decide +kernel⟩
private theorem orbit1x32 : Pass verifyRep 576 8 := orbit1x32Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x33Box : PLift (Pass verifyRep 584 8) := ⟨by decide +kernel⟩
private theorem orbit1x33 : Pass verifyRep 584 8 := orbit1x33Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x34Box : PLift (Pass verifyRep 592 8) := ⟨by decide +kernel⟩
private theorem orbit1x34 : Pass verifyRep 592 8 := orbit1x34Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x35Box : PLift (Pass verifyRep 600 8) := ⟨by decide +kernel⟩
private theorem orbit1x35 : Pass verifyRep 600 8 := orbit1x35Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x36Box : PLift (Pass verifyRep 608 8) := ⟨by decide +kernel⟩
private theorem orbit1x36 : Pass verifyRep 608 8 := orbit1x36Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x37Box : PLift (Pass verifyRep 616 8) := ⟨by decide +kernel⟩
private theorem orbit1x37 : Pass verifyRep 616 8 := orbit1x37Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x38Box : PLift (Pass verifyRep 624 8) := ⟨by decide +kernel⟩
private theorem orbit1x38 : Pass verifyRep 624 8 := orbit1x38Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit1x39Box : PLift (Pass verifyRep 632 8) := ⟨by decide +kernel⟩
private theorem orbit1x39 : Pass verifyRep 632 8 := orbit1x39Box.down

theorem orbit1xspan : Pass verifyRep 320 320 :=
  (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join orbit1x0 orbit1x1 rfl) (Pass.join orbit1x2 (Pass.join orbit1x3 orbit1x4 rfl) rfl) rfl) (Pass.join (Pass.join orbit1x5 orbit1x6 rfl) (Pass.join orbit1x7 (Pass.join orbit1x8 orbit1x9 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join orbit1x10 orbit1x11 rfl) (Pass.join orbit1x12 (Pass.join orbit1x13 orbit1x14 rfl) rfl) rfl) (Pass.join (Pass.join orbit1x15 orbit1x16 rfl) (Pass.join orbit1x17 (Pass.join orbit1x18 orbit1x19 rfl) rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join orbit1x20 orbit1x21 rfl) (Pass.join orbit1x22 (Pass.join orbit1x23 orbit1x24 rfl) rfl) rfl) (Pass.join (Pass.join orbit1x25 orbit1x26 rfl) (Pass.join orbit1x27 (Pass.join orbit1x28 orbit1x29 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join orbit1x30 orbit1x31 rfl) (Pass.join orbit1x32 (Pass.join orbit1x33 orbit1x34 rfl) rfl) rfl) (Pass.join (Pass.join orbit1x35 orbit1x36 rfl) (Pass.join orbit1x37 (Pass.join orbit1x38 orbit1x39 rfl) rfl) rfl) rfl) rfl) rfl)

end Fourteen.Signed

end

section
namespace Fourteen.Signed

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x0Box : PLift (Pass verifyRep 640 8) := ⟨by decide +kernel⟩
private theorem orbit2x0 : Pass verifyRep 640 8 := orbit2x0Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x1Box : PLift (Pass verifyRep 648 8) := ⟨by decide +kernel⟩
private theorem orbit2x1 : Pass verifyRep 648 8 := orbit2x1Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x2Box : PLift (Pass verifyRep 656 8) := ⟨by decide +kernel⟩
private theorem orbit2x2 : Pass verifyRep 656 8 := orbit2x2Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x3Box : PLift (Pass verifyRep 664 8) := ⟨by decide +kernel⟩
private theorem orbit2x3 : Pass verifyRep 664 8 := orbit2x3Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x4Box : PLift (Pass verifyRep 672 8) := ⟨by decide +kernel⟩
private theorem orbit2x4 : Pass verifyRep 672 8 := orbit2x4Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x5Box : PLift (Pass verifyRep 680 8) := ⟨by decide +kernel⟩
private theorem orbit2x5 : Pass verifyRep 680 8 := orbit2x5Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x6Box : PLift (Pass verifyRep 688 8) := ⟨by decide +kernel⟩
private theorem orbit2x6 : Pass verifyRep 688 8 := orbit2x6Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x7Box : PLift (Pass verifyRep 696 8) := ⟨by decide +kernel⟩
private theorem orbit2x7 : Pass verifyRep 696 8 := orbit2x7Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x8Box : PLift (Pass verifyRep 704 8) := ⟨by decide +kernel⟩
private theorem orbit2x8 : Pass verifyRep 704 8 := orbit2x8Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x9Box : PLift (Pass verifyRep 712 8) := ⟨by decide +kernel⟩
private theorem orbit2x9 : Pass verifyRep 712 8 := orbit2x9Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x10Box : PLift (Pass verifyRep 720 8) := ⟨by decide +kernel⟩
private theorem orbit2x10 : Pass verifyRep 720 8 := orbit2x10Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x11Box : PLift (Pass verifyRep 728 8) := ⟨by decide +kernel⟩
private theorem orbit2x11 : Pass verifyRep 728 8 := orbit2x11Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x12Box : PLift (Pass verifyRep 736 8) := ⟨by decide +kernel⟩
private theorem orbit2x12 : Pass verifyRep 736 8 := orbit2x12Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x13Box : PLift (Pass verifyRep 744 8) := ⟨by decide +kernel⟩
private theorem orbit2x13 : Pass verifyRep 744 8 := orbit2x13Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x14Box : PLift (Pass verifyRep 752 8) := ⟨by decide +kernel⟩
private theorem orbit2x14 : Pass verifyRep 752 8 := orbit2x14Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x15Box : PLift (Pass verifyRep 760 8) := ⟨by decide +kernel⟩
private theorem orbit2x15 : Pass verifyRep 760 8 := orbit2x15Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x16Box : PLift (Pass verifyRep 768 8) := ⟨by decide +kernel⟩
private theorem orbit2x16 : Pass verifyRep 768 8 := orbit2x16Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x17Box : PLift (Pass verifyRep 776 8) := ⟨by decide +kernel⟩
private theorem orbit2x17 : Pass verifyRep 776 8 := orbit2x17Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x18Box : PLift (Pass verifyRep 784 8) := ⟨by decide +kernel⟩
private theorem orbit2x18 : Pass verifyRep 784 8 := orbit2x18Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x19Box : PLift (Pass verifyRep 792 8) := ⟨by decide +kernel⟩
private theorem orbit2x19 : Pass verifyRep 792 8 := orbit2x19Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x20Box : PLift (Pass verifyRep 800 8) := ⟨by decide +kernel⟩
private theorem orbit2x20 : Pass verifyRep 800 8 := orbit2x20Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x21Box : PLift (Pass verifyRep 808 8) := ⟨by decide +kernel⟩
private theorem orbit2x21 : Pass verifyRep 808 8 := orbit2x21Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x22Box : PLift (Pass verifyRep 816 8) := ⟨by decide +kernel⟩
private theorem orbit2x22 : Pass verifyRep 816 8 := orbit2x22Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x23Box : PLift (Pass verifyRep 824 8) := ⟨by decide +kernel⟩
private theorem orbit2x23 : Pass verifyRep 824 8 := orbit2x23Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x24Box : PLift (Pass verifyRep 832 8) := ⟨by decide +kernel⟩
private theorem orbit2x24 : Pass verifyRep 832 8 := orbit2x24Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x25Box : PLift (Pass verifyRep 840 8) := ⟨by decide +kernel⟩
private theorem orbit2x25 : Pass verifyRep 840 8 := orbit2x25Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x26Box : PLift (Pass verifyRep 848 8) := ⟨by decide +kernel⟩
private theorem orbit2x26 : Pass verifyRep 848 8 := orbit2x26Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x27Box : PLift (Pass verifyRep 856 8) := ⟨by decide +kernel⟩
private theorem orbit2x27 : Pass verifyRep 856 8 := orbit2x27Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x28Box : PLift (Pass verifyRep 864 8) := ⟨by decide +kernel⟩
private theorem orbit2x28 : Pass verifyRep 864 8 := orbit2x28Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x29Box : PLift (Pass verifyRep 872 8) := ⟨by decide +kernel⟩
private theorem orbit2x29 : Pass verifyRep 872 8 := orbit2x29Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x30Box : PLift (Pass verifyRep 880 8) := ⟨by decide +kernel⟩
private theorem orbit2x30 : Pass verifyRep 880 8 := orbit2x30Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x31Box : PLift (Pass verifyRep 888 8) := ⟨by decide +kernel⟩
private theorem orbit2x31 : Pass verifyRep 888 8 := orbit2x31Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x32Box : PLift (Pass verifyRep 896 8) := ⟨by decide +kernel⟩
private theorem orbit2x32 : Pass verifyRep 896 8 := orbit2x32Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x33Box : PLift (Pass verifyRep 904 8) := ⟨by decide +kernel⟩
private theorem orbit2x33 : Pass verifyRep 904 8 := orbit2x33Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x34Box : PLift (Pass verifyRep 912 8) := ⟨by decide +kernel⟩
private theorem orbit2x34 : Pass verifyRep 912 8 := orbit2x34Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x35Box : PLift (Pass verifyRep 920 8) := ⟨by decide +kernel⟩
private theorem orbit2x35 : Pass verifyRep 920 8 := orbit2x35Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x36Box : PLift (Pass verifyRep 928 8) := ⟨by decide +kernel⟩
private theorem orbit2x36 : Pass verifyRep 928 8 := orbit2x36Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x37Box : PLift (Pass verifyRep 936 8) := ⟨by decide +kernel⟩
private theorem orbit2x37 : Pass verifyRep 936 8 := orbit2x37Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x38Box : PLift (Pass verifyRep 944 8) := ⟨by decide +kernel⟩
private theorem orbit2x38 : Pass verifyRep 944 8 := orbit2x38Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit2x39Box : PLift (Pass verifyRep 952 8) := ⟨by decide +kernel⟩
private theorem orbit2x39 : Pass verifyRep 952 8 := orbit2x39Box.down

theorem orbit2xspan : Pass verifyRep 640 320 :=
  (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join orbit2x0 orbit2x1 rfl) (Pass.join orbit2x2 (Pass.join orbit2x3 orbit2x4 rfl) rfl) rfl) (Pass.join (Pass.join orbit2x5 orbit2x6 rfl) (Pass.join orbit2x7 (Pass.join orbit2x8 orbit2x9 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join orbit2x10 orbit2x11 rfl) (Pass.join orbit2x12 (Pass.join orbit2x13 orbit2x14 rfl) rfl) rfl) (Pass.join (Pass.join orbit2x15 orbit2x16 rfl) (Pass.join orbit2x17 (Pass.join orbit2x18 orbit2x19 rfl) rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join orbit2x20 orbit2x21 rfl) (Pass.join orbit2x22 (Pass.join orbit2x23 orbit2x24 rfl) rfl) rfl) (Pass.join (Pass.join orbit2x25 orbit2x26 rfl) (Pass.join orbit2x27 (Pass.join orbit2x28 orbit2x29 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join orbit2x30 orbit2x31 rfl) (Pass.join orbit2x32 (Pass.join orbit2x33 orbit2x34 rfl) rfl) rfl) (Pass.join (Pass.join orbit2x35 orbit2x36 rfl) (Pass.join orbit2x37 (Pass.join orbit2x38 orbit2x39 rfl) rfl) rfl) rfl) rfl) rfl)

end Fourteen.Signed

end

section
namespace Fourteen.Signed

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x0Box : PLift (Pass verifyRep 960 8) := ⟨by decide +kernel⟩
private theorem orbit3x0 : Pass verifyRep 960 8 := orbit3x0Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x1Box : PLift (Pass verifyRep 968 8) := ⟨by decide +kernel⟩
private theorem orbit3x1 : Pass verifyRep 968 8 := orbit3x1Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x2Box : PLift (Pass verifyRep 976 8) := ⟨by decide +kernel⟩
private theorem orbit3x2 : Pass verifyRep 976 8 := orbit3x2Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x3Box : PLift (Pass verifyRep 984 8) := ⟨by decide +kernel⟩
private theorem orbit3x3 : Pass verifyRep 984 8 := orbit3x3Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x4Box : PLift (Pass verifyRep 992 8) := ⟨by decide +kernel⟩
private theorem orbit3x4 : Pass verifyRep 992 8 := orbit3x4Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x5Box : PLift (Pass verifyRep 1000 8) := ⟨by decide +kernel⟩
private theorem orbit3x5 : Pass verifyRep 1000 8 := orbit3x5Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x6Box : PLift (Pass verifyRep 1008 8) := ⟨by decide +kernel⟩
private theorem orbit3x6 : Pass verifyRep 1008 8 := orbit3x6Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x7Box : PLift (Pass verifyRep 1016 8) := ⟨by decide +kernel⟩
private theorem orbit3x7 : Pass verifyRep 1016 8 := orbit3x7Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x8Box : PLift (Pass verifyRep 1024 8) := ⟨by decide +kernel⟩
private theorem orbit3x8 : Pass verifyRep 1024 8 := orbit3x8Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x9Box : PLift (Pass verifyRep 1032 8) := ⟨by decide +kernel⟩
private theorem orbit3x9 : Pass verifyRep 1032 8 := orbit3x9Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x10Box : PLift (Pass verifyRep 1040 8) := ⟨by decide +kernel⟩
private theorem orbit3x10 : Pass verifyRep 1040 8 := orbit3x10Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x11Box : PLift (Pass verifyRep 1048 8) := ⟨by decide +kernel⟩
private theorem orbit3x11 : Pass verifyRep 1048 8 := orbit3x11Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x12Box : PLift (Pass verifyRep 1056 8) := ⟨by decide +kernel⟩
private theorem orbit3x12 : Pass verifyRep 1056 8 := orbit3x12Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x13Box : PLift (Pass verifyRep 1064 8) := ⟨by decide +kernel⟩
private theorem orbit3x13 : Pass verifyRep 1064 8 := orbit3x13Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x14Box : PLift (Pass verifyRep 1072 8) := ⟨by decide +kernel⟩
private theorem orbit3x14 : Pass verifyRep 1072 8 := orbit3x14Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x15Box : PLift (Pass verifyRep 1080 8) := ⟨by decide +kernel⟩
private theorem orbit3x15 : Pass verifyRep 1080 8 := orbit3x15Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x16Box : PLift (Pass verifyRep 1088 8) := ⟨by decide +kernel⟩
private theorem orbit3x16 : Pass verifyRep 1088 8 := orbit3x16Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x17Box : PLift (Pass verifyRep 1096 8) := ⟨by decide +kernel⟩
private theorem orbit3x17 : Pass verifyRep 1096 8 := orbit3x17Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x18Box : PLift (Pass verifyRep 1104 8) := ⟨by decide +kernel⟩
private theorem orbit3x18 : Pass verifyRep 1104 8 := orbit3x18Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x19Box : PLift (Pass verifyRep 1112 8) := ⟨by decide +kernel⟩
private theorem orbit3x19 : Pass verifyRep 1112 8 := orbit3x19Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x20Box : PLift (Pass verifyRep 1120 8) := ⟨by decide +kernel⟩
private theorem orbit3x20 : Pass verifyRep 1120 8 := orbit3x20Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x21Box : PLift (Pass verifyRep 1128 8) := ⟨by decide +kernel⟩
private theorem orbit3x21 : Pass verifyRep 1128 8 := orbit3x21Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x22Box : PLift (Pass verifyRep 1136 8) := ⟨by decide +kernel⟩
private theorem orbit3x22 : Pass verifyRep 1136 8 := orbit3x22Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x23Box : PLift (Pass verifyRep 1144 8) := ⟨by decide +kernel⟩
private theorem orbit3x23 : Pass verifyRep 1144 8 := orbit3x23Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x24Box : PLift (Pass verifyRep 1152 8) := ⟨by decide +kernel⟩
private theorem orbit3x24 : Pass verifyRep 1152 8 := orbit3x24Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x25Box : PLift (Pass verifyRep 1160 8) := ⟨by decide +kernel⟩
private theorem orbit3x25 : Pass verifyRep 1160 8 := orbit3x25Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x26Box : PLift (Pass verifyRep 1168 8) := ⟨by decide +kernel⟩
private theorem orbit3x26 : Pass verifyRep 1168 8 := orbit3x26Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x27Box : PLift (Pass verifyRep 1176 8) := ⟨by decide +kernel⟩
private theorem orbit3x27 : Pass verifyRep 1176 8 := orbit3x27Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x28Box : PLift (Pass verifyRep 1184 8) := ⟨by decide +kernel⟩
private theorem orbit3x28 : Pass verifyRep 1184 8 := orbit3x28Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x29Box : PLift (Pass verifyRep 1192 8) := ⟨by decide +kernel⟩
private theorem orbit3x29 : Pass verifyRep 1192 8 := orbit3x29Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x30Box : PLift (Pass verifyRep 1200 8) := ⟨by decide +kernel⟩
private theorem orbit3x30 : Pass verifyRep 1200 8 := orbit3x30Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x31Box : PLift (Pass verifyRep 1208 8) := ⟨by decide +kernel⟩
private theorem orbit3x31 : Pass verifyRep 1208 8 := orbit3x31Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x32Box : PLift (Pass verifyRep 1216 8) := ⟨by decide +kernel⟩
private theorem orbit3x32 : Pass verifyRep 1216 8 := orbit3x32Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x33Box : PLift (Pass verifyRep 1224 8) := ⟨by decide +kernel⟩
private theorem orbit3x33 : Pass verifyRep 1224 8 := orbit3x33Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x34Box : PLift (Pass verifyRep 1232 8) := ⟨by decide +kernel⟩
private theorem orbit3x34 : Pass verifyRep 1232 8 := orbit3x34Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x35Box : PLift (Pass verifyRep 1240 8) := ⟨by decide +kernel⟩
private theorem orbit3x35 : Pass verifyRep 1240 8 := orbit3x35Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x36Box : PLift (Pass verifyRep 1248 8) := ⟨by decide +kernel⟩
private theorem orbit3x36 : Pass verifyRep 1248 8 := orbit3x36Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x37Box : PLift (Pass verifyRep 1256 8) := ⟨by decide +kernel⟩
private theorem orbit3x37 : Pass verifyRep 1256 8 := orbit3x37Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x38Box : PLift (Pass verifyRep 1264 8) := ⟨by decide +kernel⟩
private theorem orbit3x38 : Pass verifyRep 1264 8 := orbit3x38Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def orbit3x39Box : PLift (Pass verifyRep 1272 8) := ⟨by decide +kernel⟩
private theorem orbit3x39 : Pass verifyRep 1272 8 := orbit3x39Box.down

theorem orbit3xspan : Pass verifyRep 960 320 :=
  (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join orbit3x0 orbit3x1 rfl) (Pass.join orbit3x2 (Pass.join orbit3x3 orbit3x4 rfl) rfl) rfl) (Pass.join (Pass.join orbit3x5 orbit3x6 rfl) (Pass.join orbit3x7 (Pass.join orbit3x8 orbit3x9 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join orbit3x10 orbit3x11 rfl) (Pass.join orbit3x12 (Pass.join orbit3x13 orbit3x14 rfl) rfl) rfl) (Pass.join (Pass.join orbit3x15 orbit3x16 rfl) (Pass.join orbit3x17 (Pass.join orbit3x18 orbit3x19 rfl) rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join orbit3x20 orbit3x21 rfl) (Pass.join orbit3x22 (Pass.join orbit3x23 orbit3x24 rfl) rfl) rfl) (Pass.join (Pass.join orbit3x25 orbit3x26 rfl) (Pass.join orbit3x27 (Pass.join orbit3x28 orbit3x29 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join orbit3x30 orbit3x31 rfl) (Pass.join orbit3x32 (Pass.join orbit3x33 orbit3x34 rfl) rfl) rfl) (Pass.join (Pass.join orbit3x35 orbit3x36 rfl) (Pass.join orbit3x37 (Pass.join orbit3x38 orbit3x39 rfl) rfl) rfl) rfl) rfl) rfl)

end Fourteen.Signed

end

section
namespace Fourteen.Signed

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x0Box : PLift (Pass (verifyMove false) 0 64) := ⟨by decide +kernel⟩
private theorem route0x0 : Pass (verifyMove false) 0 64 := route0x0Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x1Box : PLift (Pass (verifyMove false) 64 64) := ⟨by decide +kernel⟩
private theorem route0x1 : Pass (verifyMove false) 64 64 := route0x1Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x2Box : PLift (Pass (verifyMove false) 128 64) := ⟨by decide +kernel⟩
private theorem route0x2 : Pass (verifyMove false) 128 64 := route0x2Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x3Box : PLift (Pass (verifyMove false) 192 64) := ⟨by decide +kernel⟩
private theorem route0x3 : Pass (verifyMove false) 192 64 := route0x3Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x4Box : PLift (Pass (verifyMove false) 256 64) := ⟨by decide +kernel⟩
private theorem route0x4 : Pass (verifyMove false) 256 64 := route0x4Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x5Box : PLift (Pass (verifyMove false) 320 64) := ⟨by decide +kernel⟩
private theorem route0x5 : Pass (verifyMove false) 320 64 := route0x5Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x6Box : PLift (Pass (verifyMove false) 384 64) := ⟨by decide +kernel⟩
private theorem route0x6 : Pass (verifyMove false) 384 64 := route0x6Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x7Box : PLift (Pass (verifyMove false) 448 64) := ⟨by decide +kernel⟩
private theorem route0x7 : Pass (verifyMove false) 448 64 := route0x7Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x8Box : PLift (Pass (verifyMove false) 512 64) := ⟨by decide +kernel⟩
private theorem route0x8 : Pass (verifyMove false) 512 64 := route0x8Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x9Box : PLift (Pass (verifyMove false) 576 64) := ⟨by decide +kernel⟩
private theorem route0x9 : Pass (verifyMove false) 576 64 := route0x9Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x10Box : PLift (Pass (verifyMove false) 640 64) := ⟨by decide +kernel⟩
private theorem route0x10 : Pass (verifyMove false) 640 64 := route0x10Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x11Box : PLift (Pass (verifyMove false) 704 64) := ⟨by decide +kernel⟩
private theorem route0x11 : Pass (verifyMove false) 704 64 := route0x11Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x12Box : PLift (Pass (verifyMove false) 768 64) := ⟨by decide +kernel⟩
private theorem route0x12 : Pass (verifyMove false) 768 64 := route0x12Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x13Box : PLift (Pass (verifyMove false) 832 64) := ⟨by decide +kernel⟩
private theorem route0x13 : Pass (verifyMove false) 832 64 := route0x13Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x14Box : PLift (Pass (verifyMove false) 896 64) := ⟨by decide +kernel⟩
private theorem route0x14 : Pass (verifyMove false) 896 64 := route0x14Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x15Box : PLift (Pass (verifyMove false) 960 64) := ⟨by decide +kernel⟩
private theorem route0x15 : Pass (verifyMove false) 960 64 := route0x15Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x16Box : PLift (Pass (verifyMove false) 1024 64) := ⟨by decide +kernel⟩
private theorem route0x16 : Pass (verifyMove false) 1024 64 := route0x16Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x17Box : PLift (Pass (verifyMove false) 1088 64) := ⟨by decide +kernel⟩
private theorem route0x17 : Pass (verifyMove false) 1088 64 := route0x17Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x18Box : PLift (Pass (verifyMove false) 1152 64) := ⟨by decide +kernel⟩
private theorem route0x18 : Pass (verifyMove false) 1152 64 := route0x18Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x19Box : PLift (Pass (verifyMove false) 1216 64) := ⟨by decide +kernel⟩
private theorem route0x19 : Pass (verifyMove false) 1216 64 := route0x19Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x20Box : PLift (Pass (verifyMove false) 1280 64) := ⟨by decide +kernel⟩
private theorem route0x20 : Pass (verifyMove false) 1280 64 := route0x20Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x21Box : PLift (Pass (verifyMove false) 1344 64) := ⟨by decide +kernel⟩
private theorem route0x21 : Pass (verifyMove false) 1344 64 := route0x21Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x22Box : PLift (Pass (verifyMove false) 1408 64) := ⟨by decide +kernel⟩
private theorem route0x22 : Pass (verifyMove false) 1408 64 := route0x22Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x23Box : PLift (Pass (verifyMove false) 1472 64) := ⟨by decide +kernel⟩
private theorem route0x23 : Pass (verifyMove false) 1472 64 := route0x23Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x24Box : PLift (Pass (verifyMove false) 1536 64) := ⟨by decide +kernel⟩
private theorem route0x24 : Pass (verifyMove false) 1536 64 := route0x24Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x25Box : PLift (Pass (verifyMove false) 1600 64) := ⟨by decide +kernel⟩
private theorem route0x25 : Pass (verifyMove false) 1600 64 := route0x25Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x26Box : PLift (Pass (verifyMove false) 1664 64) := ⟨by decide +kernel⟩
private theorem route0x26 : Pass (verifyMove false) 1664 64 := route0x26Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x27Box : PLift (Pass (verifyMove false) 1728 64) := ⟨by decide +kernel⟩
private theorem route0x27 : Pass (verifyMove false) 1728 64 := route0x27Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x28Box : PLift (Pass (verifyMove false) 1792 64) := ⟨by decide +kernel⟩
private theorem route0x28 : Pass (verifyMove false) 1792 64 := route0x28Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x29Box : PLift (Pass (verifyMove false) 1856 64) := ⟨by decide +kernel⟩
private theorem route0x29 : Pass (verifyMove false) 1856 64 := route0x29Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x30Box : PLift (Pass (verifyMove false) 1920 64) := ⟨by decide +kernel⟩
private theorem route0x30 : Pass (verifyMove false) 1920 64 := route0x30Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x31Box : PLift (Pass (verifyMove false) 1984 64) := ⟨by decide +kernel⟩
private theorem route0x31 : Pass (verifyMove false) 1984 64 := route0x31Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x32Box : PLift (Pass (verifyMove false) 2048 64) := ⟨by decide +kernel⟩
private theorem route0x32 : Pass (verifyMove false) 2048 64 := route0x32Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x33Box : PLift (Pass (verifyMove false) 2112 64) := ⟨by decide +kernel⟩
private theorem route0x33 : Pass (verifyMove false) 2112 64 := route0x33Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x34Box : PLift (Pass (verifyMove false) 2176 64) := ⟨by decide +kernel⟩
private theorem route0x34 : Pass (verifyMove false) 2176 64 := route0x34Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x35Box : PLift (Pass (verifyMove false) 2240 64) := ⟨by decide +kernel⟩
private theorem route0x35 : Pass (verifyMove false) 2240 64 := route0x35Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x36Box : PLift (Pass (verifyMove false) 2304 64) := ⟨by decide +kernel⟩
private theorem route0x36 : Pass (verifyMove false) 2304 64 := route0x36Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x37Box : PLift (Pass (verifyMove false) 2368 64) := ⟨by decide +kernel⟩
private theorem route0x37 : Pass (verifyMove false) 2368 64 := route0x37Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x38Box : PLift (Pass (verifyMove false) 2432 64) := ⟨by decide +kernel⟩
private theorem route0x38 : Pass (verifyMove false) 2432 64 := route0x38Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x39Box : PLift (Pass (verifyMove false) 2496 64) := ⟨by decide +kernel⟩
private theorem route0x39 : Pass (verifyMove false) 2496 64 := route0x39Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x40Box : PLift (Pass (verifyMove false) 2560 64) := ⟨by decide +kernel⟩
private theorem route0x40 : Pass (verifyMove false) 2560 64 := route0x40Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x41Box : PLift (Pass (verifyMove false) 2624 64) := ⟨by decide +kernel⟩
private theorem route0x41 : Pass (verifyMove false) 2624 64 := route0x41Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x42Box : PLift (Pass (verifyMove false) 2688 64) := ⟨by decide +kernel⟩
private theorem route0x42 : Pass (verifyMove false) 2688 64 := route0x42Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x43Box : PLift (Pass (verifyMove false) 2752 64) := ⟨by decide +kernel⟩
private theorem route0x43 : Pass (verifyMove false) 2752 64 := route0x43Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x44Box : PLift (Pass (verifyMove false) 2816 64) := ⟨by decide +kernel⟩
private theorem route0x44 : Pass (verifyMove false) 2816 64 := route0x44Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x45Box : PLift (Pass (verifyMove false) 2880 64) := ⟨by decide +kernel⟩
private theorem route0x45 : Pass (verifyMove false) 2880 64 := route0x45Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x46Box : PLift (Pass (verifyMove false) 2944 64) := ⟨by decide +kernel⟩
private theorem route0x46 : Pass (verifyMove false) 2944 64 := route0x46Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x47Box : PLift (Pass (verifyMove false) 3008 64) := ⟨by decide +kernel⟩
private theorem route0x47 : Pass (verifyMove false) 3008 64 := route0x47Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x48Box : PLift (Pass (verifyMove false) 3072 64) := ⟨by decide +kernel⟩
private theorem route0x48 : Pass (verifyMove false) 3072 64 := route0x48Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x49Box : PLift (Pass (verifyMove false) 3136 64) := ⟨by decide +kernel⟩
private theorem route0x49 : Pass (verifyMove false) 3136 64 := route0x49Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x50Box : PLift (Pass (verifyMove false) 3200 64) := ⟨by decide +kernel⟩
private theorem route0x50 : Pass (verifyMove false) 3200 64 := route0x50Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x51Box : PLift (Pass (verifyMove false) 3264 64) := ⟨by decide +kernel⟩
private theorem route0x51 : Pass (verifyMove false) 3264 64 := route0x51Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x52Box : PLift (Pass (verifyMove false) 3328 64) := ⟨by decide +kernel⟩
private theorem route0x52 : Pass (verifyMove false) 3328 64 := route0x52Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x53Box : PLift (Pass (verifyMove false) 3392 64) := ⟨by decide +kernel⟩
private theorem route0x53 : Pass (verifyMove false) 3392 64 := route0x53Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x54Box : PLift (Pass (verifyMove false) 3456 64) := ⟨by decide +kernel⟩
private theorem route0x54 : Pass (verifyMove false) 3456 64 := route0x54Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x55Box : PLift (Pass (verifyMove false) 3520 64) := ⟨by decide +kernel⟩
private theorem route0x55 : Pass (verifyMove false) 3520 64 := route0x55Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x56Box : PLift (Pass (verifyMove false) 3584 64) := ⟨by decide +kernel⟩
private theorem route0x56 : Pass (verifyMove false) 3584 64 := route0x56Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x57Box : PLift (Pass (verifyMove false) 3648 64) := ⟨by decide +kernel⟩
private theorem route0x57 : Pass (verifyMove false) 3648 64 := route0x57Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x58Box : PLift (Pass (verifyMove false) 3712 64) := ⟨by decide +kernel⟩
private theorem route0x58 : Pass (verifyMove false) 3712 64 := route0x58Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x59Box : PLift (Pass (verifyMove false) 3776 64) := ⟨by decide +kernel⟩
private theorem route0x59 : Pass (verifyMove false) 3776 64 := route0x59Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x60Box : PLift (Pass (verifyMove false) 3840 64) := ⟨by decide +kernel⟩
private theorem route0x60 : Pass (verifyMove false) 3840 64 := route0x60Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x61Box : PLift (Pass (verifyMove false) 3904 64) := ⟨by decide +kernel⟩
private theorem route0x61 : Pass (verifyMove false) 3904 64 := route0x61Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x62Box : PLift (Pass (verifyMove false) 3968 64) := ⟨by decide +kernel⟩
private theorem route0x62 : Pass (verifyMove false) 3968 64 := route0x62Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route0x63Box : PLift (Pass (verifyMove false) 4032 64) := ⟨by decide +kernel⟩
private theorem route0x63 : Pass (verifyMove false) 4032 64 := route0x63Box.down

theorem route0xspan : Pass (verifyMove false) 0 4096 :=
  (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join route0x0 route0x1 rfl) (Pass.join route0x2 route0x3 rfl) rfl) (Pass.join (Pass.join route0x4 route0x5 rfl) (Pass.join route0x6 route0x7 rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join route0x8 route0x9 rfl) (Pass.join route0x10 route0x11 rfl) rfl) (Pass.join (Pass.join route0x12 route0x13 rfl) (Pass.join route0x14 route0x15 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join route0x16 route0x17 rfl) (Pass.join route0x18 route0x19 rfl) rfl) (Pass.join (Pass.join route0x20 route0x21 rfl) (Pass.join route0x22 route0x23 rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join route0x24 route0x25 rfl) (Pass.join route0x26 route0x27 rfl) rfl) (Pass.join (Pass.join route0x28 route0x29 rfl) (Pass.join route0x30 route0x31 rfl) rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join route0x32 route0x33 rfl) (Pass.join route0x34 route0x35 rfl) rfl) (Pass.join (Pass.join route0x36 route0x37 rfl) (Pass.join route0x38 route0x39 rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join route0x40 route0x41 rfl) (Pass.join route0x42 route0x43 rfl) rfl) (Pass.join (Pass.join route0x44 route0x45 rfl) (Pass.join route0x46 route0x47 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join route0x48 route0x49 rfl) (Pass.join route0x50 route0x51 rfl) rfl) (Pass.join (Pass.join route0x52 route0x53 rfl) (Pass.join route0x54 route0x55 rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join route0x56 route0x57 rfl) (Pass.join route0x58 route0x59 rfl) rfl) (Pass.join (Pass.join route0x60 route0x61 rfl) (Pass.join route0x62 route0x63 rfl) rfl) rfl) rfl) rfl) rfl)

end Fourteen.Signed

end

section
namespace Fourteen.Signed

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x0Box : PLift (Pass (verifyMove true) 0 64) := ⟨by decide +kernel⟩
private theorem route1x0 : Pass (verifyMove true) 0 64 := route1x0Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x1Box : PLift (Pass (verifyMove true) 64 64) := ⟨by decide +kernel⟩
private theorem route1x1 : Pass (verifyMove true) 64 64 := route1x1Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x2Box : PLift (Pass (verifyMove true) 128 64) := ⟨by decide +kernel⟩
private theorem route1x2 : Pass (verifyMove true) 128 64 := route1x2Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x3Box : PLift (Pass (verifyMove true) 192 64) := ⟨by decide +kernel⟩
private theorem route1x3 : Pass (verifyMove true) 192 64 := route1x3Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x4Box : PLift (Pass (verifyMove true) 256 64) := ⟨by decide +kernel⟩
private theorem route1x4 : Pass (verifyMove true) 256 64 := route1x4Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x5Box : PLift (Pass (verifyMove true) 320 64) := ⟨by decide +kernel⟩
private theorem route1x5 : Pass (verifyMove true) 320 64 := route1x5Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x6Box : PLift (Pass (verifyMove true) 384 64) := ⟨by decide +kernel⟩
private theorem route1x6 : Pass (verifyMove true) 384 64 := route1x6Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x7Box : PLift (Pass (verifyMove true) 448 64) := ⟨by decide +kernel⟩
private theorem route1x7 : Pass (verifyMove true) 448 64 := route1x7Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x8Box : PLift (Pass (verifyMove true) 512 64) := ⟨by decide +kernel⟩
private theorem route1x8 : Pass (verifyMove true) 512 64 := route1x8Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x9Box : PLift (Pass (verifyMove true) 576 64) := ⟨by decide +kernel⟩
private theorem route1x9 : Pass (verifyMove true) 576 64 := route1x9Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x10Box : PLift (Pass (verifyMove true) 640 64) := ⟨by decide +kernel⟩
private theorem route1x10 : Pass (verifyMove true) 640 64 := route1x10Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x11Box : PLift (Pass (verifyMove true) 704 64) := ⟨by decide +kernel⟩
private theorem route1x11 : Pass (verifyMove true) 704 64 := route1x11Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x12Box : PLift (Pass (verifyMove true) 768 64) := ⟨by decide +kernel⟩
private theorem route1x12 : Pass (verifyMove true) 768 64 := route1x12Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x13Box : PLift (Pass (verifyMove true) 832 64) := ⟨by decide +kernel⟩
private theorem route1x13 : Pass (verifyMove true) 832 64 := route1x13Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x14Box : PLift (Pass (verifyMove true) 896 64) := ⟨by decide +kernel⟩
private theorem route1x14 : Pass (verifyMove true) 896 64 := route1x14Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x15Box : PLift (Pass (verifyMove true) 960 64) := ⟨by decide +kernel⟩
private theorem route1x15 : Pass (verifyMove true) 960 64 := route1x15Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x16Box : PLift (Pass (verifyMove true) 1024 64) := ⟨by decide +kernel⟩
private theorem route1x16 : Pass (verifyMove true) 1024 64 := route1x16Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x17Box : PLift (Pass (verifyMove true) 1088 64) := ⟨by decide +kernel⟩
private theorem route1x17 : Pass (verifyMove true) 1088 64 := route1x17Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x18Box : PLift (Pass (verifyMove true) 1152 64) := ⟨by decide +kernel⟩
private theorem route1x18 : Pass (verifyMove true) 1152 64 := route1x18Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x19Box : PLift (Pass (verifyMove true) 1216 64) := ⟨by decide +kernel⟩
private theorem route1x19 : Pass (verifyMove true) 1216 64 := route1x19Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x20Box : PLift (Pass (verifyMove true) 1280 64) := ⟨by decide +kernel⟩
private theorem route1x20 : Pass (verifyMove true) 1280 64 := route1x20Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x21Box : PLift (Pass (verifyMove true) 1344 64) := ⟨by decide +kernel⟩
private theorem route1x21 : Pass (verifyMove true) 1344 64 := route1x21Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x22Box : PLift (Pass (verifyMove true) 1408 64) := ⟨by decide +kernel⟩
private theorem route1x22 : Pass (verifyMove true) 1408 64 := route1x22Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x23Box : PLift (Pass (verifyMove true) 1472 64) := ⟨by decide +kernel⟩
private theorem route1x23 : Pass (verifyMove true) 1472 64 := route1x23Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x24Box : PLift (Pass (verifyMove true) 1536 64) := ⟨by decide +kernel⟩
private theorem route1x24 : Pass (verifyMove true) 1536 64 := route1x24Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x25Box : PLift (Pass (verifyMove true) 1600 64) := ⟨by decide +kernel⟩
private theorem route1x25 : Pass (verifyMove true) 1600 64 := route1x25Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x26Box : PLift (Pass (verifyMove true) 1664 64) := ⟨by decide +kernel⟩
private theorem route1x26 : Pass (verifyMove true) 1664 64 := route1x26Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x27Box : PLift (Pass (verifyMove true) 1728 64) := ⟨by decide +kernel⟩
private theorem route1x27 : Pass (verifyMove true) 1728 64 := route1x27Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x28Box : PLift (Pass (verifyMove true) 1792 64) := ⟨by decide +kernel⟩
private theorem route1x28 : Pass (verifyMove true) 1792 64 := route1x28Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x29Box : PLift (Pass (verifyMove true) 1856 64) := ⟨by decide +kernel⟩
private theorem route1x29 : Pass (verifyMove true) 1856 64 := route1x29Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x30Box : PLift (Pass (verifyMove true) 1920 64) := ⟨by decide +kernel⟩
private theorem route1x30 : Pass (verifyMove true) 1920 64 := route1x30Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x31Box : PLift (Pass (verifyMove true) 1984 64) := ⟨by decide +kernel⟩
private theorem route1x31 : Pass (verifyMove true) 1984 64 := route1x31Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x32Box : PLift (Pass (verifyMove true) 2048 64) := ⟨by decide +kernel⟩
private theorem route1x32 : Pass (verifyMove true) 2048 64 := route1x32Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x33Box : PLift (Pass (verifyMove true) 2112 64) := ⟨by decide +kernel⟩
private theorem route1x33 : Pass (verifyMove true) 2112 64 := route1x33Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x34Box : PLift (Pass (verifyMove true) 2176 64) := ⟨by decide +kernel⟩
private theorem route1x34 : Pass (verifyMove true) 2176 64 := route1x34Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x35Box : PLift (Pass (verifyMove true) 2240 64) := ⟨by decide +kernel⟩
private theorem route1x35 : Pass (verifyMove true) 2240 64 := route1x35Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x36Box : PLift (Pass (verifyMove true) 2304 64) := ⟨by decide +kernel⟩
private theorem route1x36 : Pass (verifyMove true) 2304 64 := route1x36Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x37Box : PLift (Pass (verifyMove true) 2368 64) := ⟨by decide +kernel⟩
private theorem route1x37 : Pass (verifyMove true) 2368 64 := route1x37Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x38Box : PLift (Pass (verifyMove true) 2432 64) := ⟨by decide +kernel⟩
private theorem route1x38 : Pass (verifyMove true) 2432 64 := route1x38Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x39Box : PLift (Pass (verifyMove true) 2496 64) := ⟨by decide +kernel⟩
private theorem route1x39 : Pass (verifyMove true) 2496 64 := route1x39Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x40Box : PLift (Pass (verifyMove true) 2560 64) := ⟨by decide +kernel⟩
private theorem route1x40 : Pass (verifyMove true) 2560 64 := route1x40Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x41Box : PLift (Pass (verifyMove true) 2624 64) := ⟨by decide +kernel⟩
private theorem route1x41 : Pass (verifyMove true) 2624 64 := route1x41Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x42Box : PLift (Pass (verifyMove true) 2688 64) := ⟨by decide +kernel⟩
private theorem route1x42 : Pass (verifyMove true) 2688 64 := route1x42Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x43Box : PLift (Pass (verifyMove true) 2752 64) := ⟨by decide +kernel⟩
private theorem route1x43 : Pass (verifyMove true) 2752 64 := route1x43Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x44Box : PLift (Pass (verifyMove true) 2816 64) := ⟨by decide +kernel⟩
private theorem route1x44 : Pass (verifyMove true) 2816 64 := route1x44Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x45Box : PLift (Pass (verifyMove true) 2880 64) := ⟨by decide +kernel⟩
private theorem route1x45 : Pass (verifyMove true) 2880 64 := route1x45Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x46Box : PLift (Pass (verifyMove true) 2944 64) := ⟨by decide +kernel⟩
private theorem route1x46 : Pass (verifyMove true) 2944 64 := route1x46Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x47Box : PLift (Pass (verifyMove true) 3008 64) := ⟨by decide +kernel⟩
private theorem route1x47 : Pass (verifyMove true) 3008 64 := route1x47Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x48Box : PLift (Pass (verifyMove true) 3072 64) := ⟨by decide +kernel⟩
private theorem route1x48 : Pass (verifyMove true) 3072 64 := route1x48Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x49Box : PLift (Pass (verifyMove true) 3136 64) := ⟨by decide +kernel⟩
private theorem route1x49 : Pass (verifyMove true) 3136 64 := route1x49Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x50Box : PLift (Pass (verifyMove true) 3200 64) := ⟨by decide +kernel⟩
private theorem route1x50 : Pass (verifyMove true) 3200 64 := route1x50Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x51Box : PLift (Pass (verifyMove true) 3264 64) := ⟨by decide +kernel⟩
private theorem route1x51 : Pass (verifyMove true) 3264 64 := route1x51Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x52Box : PLift (Pass (verifyMove true) 3328 64) := ⟨by decide +kernel⟩
private theorem route1x52 : Pass (verifyMove true) 3328 64 := route1x52Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x53Box : PLift (Pass (verifyMove true) 3392 64) := ⟨by decide +kernel⟩
private theorem route1x53 : Pass (verifyMove true) 3392 64 := route1x53Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x54Box : PLift (Pass (verifyMove true) 3456 64) := ⟨by decide +kernel⟩
private theorem route1x54 : Pass (verifyMove true) 3456 64 := route1x54Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x55Box : PLift (Pass (verifyMove true) 3520 64) := ⟨by decide +kernel⟩
private theorem route1x55 : Pass (verifyMove true) 3520 64 := route1x55Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x56Box : PLift (Pass (verifyMove true) 3584 64) := ⟨by decide +kernel⟩
private theorem route1x56 : Pass (verifyMove true) 3584 64 := route1x56Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x57Box : PLift (Pass (verifyMove true) 3648 64) := ⟨by decide +kernel⟩
private theorem route1x57 : Pass (verifyMove true) 3648 64 := route1x57Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x58Box : PLift (Pass (verifyMove true) 3712 64) := ⟨by decide +kernel⟩
private theorem route1x58 : Pass (verifyMove true) 3712 64 := route1x58Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x59Box : PLift (Pass (verifyMove true) 3776 64) := ⟨by decide +kernel⟩
private theorem route1x59 : Pass (verifyMove true) 3776 64 := route1x59Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x60Box : PLift (Pass (verifyMove true) 3840 64) := ⟨by decide +kernel⟩
private theorem route1x60 : Pass (verifyMove true) 3840 64 := route1x60Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x61Box : PLift (Pass (verifyMove true) 3904 64) := ⟨by decide +kernel⟩
private theorem route1x61 : Pass (verifyMove true) 3904 64 := route1x61Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x62Box : PLift (Pass (verifyMove true) 3968 64) := ⟨by decide +kernel⟩
private theorem route1x62 : Pass (verifyMove true) 3968 64 := route1x62Box.down
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private def route1x63Box : PLift (Pass (verifyMove true) 4032 64) := ⟨by decide +kernel⟩
private theorem route1x63 : Pass (verifyMove true) 4032 64 := route1x63Box.down

theorem route1xspan : Pass (verifyMove true) 0 4096 :=
  (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join route1x0 route1x1 rfl) (Pass.join route1x2 route1x3 rfl) rfl) (Pass.join (Pass.join route1x4 route1x5 rfl) (Pass.join route1x6 route1x7 rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join route1x8 route1x9 rfl) (Pass.join route1x10 route1x11 rfl) rfl) (Pass.join (Pass.join route1x12 route1x13 rfl) (Pass.join route1x14 route1x15 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join route1x16 route1x17 rfl) (Pass.join route1x18 route1x19 rfl) rfl) (Pass.join (Pass.join route1x20 route1x21 rfl) (Pass.join route1x22 route1x23 rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join route1x24 route1x25 rfl) (Pass.join route1x26 route1x27 rfl) rfl) (Pass.join (Pass.join route1x28 route1x29 rfl) (Pass.join route1x30 route1x31 rfl) rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join (Pass.join route1x32 route1x33 rfl) (Pass.join route1x34 route1x35 rfl) rfl) (Pass.join (Pass.join route1x36 route1x37 rfl) (Pass.join route1x38 route1x39 rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join route1x40 route1x41 rfl) (Pass.join route1x42 route1x43 rfl) rfl) (Pass.join (Pass.join route1x44 route1x45 rfl) (Pass.join route1x46 route1x47 rfl) rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join (Pass.join route1x48 route1x49 rfl) (Pass.join route1x50 route1x51 rfl) rfl) (Pass.join (Pass.join route1x52 route1x53 rfl) (Pass.join route1x54 route1x55 rfl) rfl) rfl) (Pass.join (Pass.join (Pass.join route1x56 route1x57 rfl) (Pass.join route1x58 route1x59 rfl) rfl) (Pass.join (Pass.join route1x60 route1x61 rfl) (Pass.join route1x62 route1x63 rfl) rfl) rfl) rfl) rfl) rfl)

end Fourteen.Signed

end

section
namespace Fourteen.Signed
theorem orbitall : ∀ i, i < 1280 → verifyRep i = true :=
  Pass.all (Pass.join (Pass.join orbit0xspan orbit1xspan rfl)
    (Pass.join orbit2xspan orbit3xspan rfl) rfl)

theorem moveall (k : Bool) : ∀ n, n < 4096 → verifyMove k n = true := by
  cases k
  · exact Pass.all route0xspan
  · exact Pass.all route1xspan

end Fourteen.Signed

end

section
/-
# Frame actions and signed relations

Reversal, rotation, change of frame, concatenation, and cancellation
preserve the assertion that the word acts by the recorded sign.
-/
namespace Fourteen.Signed
open Labels Function SimpleGraph

variable {V F : Type} {G : SimpleGraph V}
variable {k s t : Bool} {p : F → V} {D : F → F} {f : Letter → F → F}
variable {w u v : Trace}

def sw (D : F → F) (s : Bool) (x : F) := if s then D x else x

structure Cover (G : SimpleGraph V) (k : Bool) (p : F → V) (D : F → F)
    (f : Letter → F → F) : Prop where
  invol : ∀ x, D (D x) = x
  sep : ∀ x, D x ≠ x
  proj : ∀ x, p (D x) = p x
  fibers : ∀ x y, p x = p y → x = y ∨ x = D y
  inj : ∀ x, Injective (fun i => p (f i x))
  adj : ∀ x i, G.Adj (p x) (p (f i x))
  opp : ∀ i x, f (back true i) (D x) = D (f i x)
  inv : ∀ i x, f (back true i) (f i x) = sw D (cross k i) x
  trans : ∀ x y, ∃ g : F → F, g x = y ∧ (∀ z, g (D z) = D (g z)) ∧
    ∀ i z, g (f i z) = f i (g z)

def Holds (D : F → F) (f : Letter → F → F) (w : Trace) :=
  ∀ x, follow f w.1 x = sw D w.2 x

namespace Cover
variable (C : Cover G k p D f)
include C

lemma mul (s t : Bool) (x : F) :
    sw D s (sw D t x) = sw D (s ^^ t) x := by
  cases s <;> cases t <;> first | rfl | exact C.invol x

lemma cancel (s : Bool) (x : F) : sw D s (sw D s x) = x := by
  cases s
  · rfl
  · exact C.invol x

lemma project (s : Bool) (x : F) : p (sw D s x) = p x := by
  cases s
  · rfl
  · exact C.proj x

lemma switch (s : Bool) (i : Letter) (x : F) :
    f (flip s i) (sw D s x) = sw D s (f i x) := by
  cases s
  · rfl
  · exact C.opp _ _

lemma twist_action (s : Bool) (a : Word) (x : F) :
    follow f (twist s a) (sw D s x) = sw D s (follow f a x) := by
  induction a generalizing x with
  | nil => cases s <;> rfl
  | cons i u ih =>
    have ht : twist s (i::u) = flip s i :: twist s u := by cases s <;> rfl
    rw [ht,follow,C.switch,ih,follow]

lemma twist_right (s : Bool) (a : Word) (x : F) :
    follow f (twist s a) x = sw D s (follow f a (sw D s x)) := by
  rw [← C.twist_action,C.cancel]

lemma injective (a : Word) : Injective (follow f a) := by
  induction a with
  | nil => exact fun _ _ e => e
  | cons i u ih =>
    intro x y e
    rw [follow,follow] at e
    have h := congrArg (f (back true i)) (ih e)
    rw [C.inv,C.inv] at h
    simpa only [C.cancel] using congrArg (sw D (cross k i)) h

lemma transport (x : F) (e : follow f w.1 x = sw D w.2 x) : Holds D f w := by
  intro y
  obtain ⟨g,rfl,hD,hf⟩ := C.trans x y
  have comm (a : Word) (z : F) : g (follow f a z) = follow f a (g z) := by
    induction a generalizing z with
    | nil => rfl
    | cons i u ih => simp only [follow,ih,hf]
  rw [← comm,e]
  cases w.2
  · rfl
  · exact hD _

lemma signed (x : F) {a : Word} (e : p (follow f a x) = p x) :
    ∃ s : Bool, Holds D f (a,s) := by
  rcases C.fibers _ _ e with h|h
  · exact ⟨false,C.transport x h⟩
  · exact ⟨true,C.transport x h⟩

lemma push_action (i : Letter) (w : Trace) (x : F) :
    sw D (push k i w).2 (follow f (push k i w).1 x) = sw D w.2 (follow f w.1 (f i x)) := by
  rcases w with ⟨a,s⟩
  cases a with
  | nil => rfl
  | cons j a =>
    by_cases e : back true i = j
    · subst j
      simp only [push,if_true,follow,C.inv]
      rw [← C.mul,C.twist_right,C.cancel]
    · simp only [push,if_neg e,follow]

lemma free_action (a : Word) (x : F) :
    sw D (Signed.free k a).2 (follow f (Signed.free k a).1 x) = follow f a x := by
  induction a generalizing x with
  | nil => rfl
  | cons i u ih => rw [Signed.free,C.push_action,ih,follow]

lemma simplified (hw : Holds D f w) : Holds D f (simplify k w) := by
  intro x
  simp only [simplify]
  have h := congrArg (sw D (Signed.free k w.1).2) ((C.free_action w.1 x).trans (hw x))
  rwa [C.cancel,C.mul,Bool.xor_comm] at h

lemma paired (hu : Holds D f u) (hv : Holds D f v) : Holds D f (pair k u v) := by
  apply C.simplified
  intro x
  simp only [follow_append,hu x,hv _,C.mul]
  rw [Bool.xor_comm]

lemma reversed_action (a : Word) (x : F) :
    follow f (invAux k a).1 (follow f a x) = sw D (invAux k a).2 x := by
  induction a generalizing x with
  | nil => rfl
  | cons i u ih =>
    simp only [invAux,follow_append,follow,ih,C.switch,C.inv,C.mul]

lemma inverted (hw : Holds D f w) : Holds D f (invert k w) := by
  intro x
  have h := C.reversed_action w.1 (sw D w.2 x)
  rw [hw,C.cancel,C.mul,Bool.xor_comm] at h
  exact h

lemma rotated (hw : Holds D f w) (i : ℕ) : Holds D f (rotate w i) := by
  have h (x : F) : follow f (w.1.drop i) (follow f (w.1.take i) x) = sw D w.2 x := by
    rw [← follow_append,List.take_append_drop,hw]
  intro x
  simp only [rotate,follow_append,C.twist_right]
  apply congrArg (sw D w.2)
  apply C.injective (w.1.drop i)
  rw [h,C.cancel]

lemma mirrored (hw : Holds D f w) (s : Bool) : Holds D f (mirror w s) := by
  intro x
  simp only [mirror,C.twist_right,hw _]
  cases s <;> cases w.2 <;> simp [sw,C.invol]

lemma operated (hw : Holds D f w) (h : ℕ) : Holds D f (op k w h) := by
  apply C.mirrored
  apply C.rotated
  split
  · exact C.inverted hw
  · exact hw

lemma stepped (hw : Holds D f w) (hu : Holds D f u) (z : ℕ) :
    Holds D f (Signed.step k w u z) := by
  unfold Signed.step
  split
  · exact hu
  · exact C.paired (C.operated hu _) (C.operated hw _)

lemma calculated (hw : Holds D f w) (z : ℕ) : Holds D f (Signed.result k w z) :=
  C.stepped hw (C.stepped hw (C.stepped hw hw _) _) _

lemma rejected (hw : Holds D f w) (hu : Holds D f u) (z : ℕ) :
    Holds D f (Signed.reject k w u z) := by
  unfold Signed.reject
  split
  · exact C.simplified (C.rotated hu _)
  · apply C.paired (C.inverted (C.rotated hu _))
    apply C.operated
    split
    · exact hw
    · exact hu

end Cover
end Fourteen.Signed

end

section
/-
# Projecting a straight frame walk

A signed relation gives a closed walk after projection. At length 32
it remains to rule out a return fourteen steps later. Either frame
above such a return gives one of the two signed cut relations.
-/
namespace Fourteen.Signed
open Labels Function SimpleGraph

variable {V F : Type} {G : SimpleGraph V}
variable {k : Bool} {p : F → V} {D : F → F} {f : Letter → F → F}
variable {w u : Trace}

def trail (p : F → V) (f : Letter → F → F) (a : Word) (x : F) (i : ℕ) :=
  p (seq f a x i)

def extra (w : Trace) := w.1 ++ twist w.2 (w.1.take 1)

lemma twist_take (s : Bool) (a : Word) (i : ℕ) :
    (twist s a).take i = twist s (a.take i) := by
  cases s <;> simp [twist]

lemma twist_len (s : Bool) (a : Word) : (twist s a).length = a.length := by
  cases s <;> simp [twist]

namespace Cover
variable (C : Cover G k p D f)
include C

lemma path (x : F) {a : Word} (hs : straight true a = true) :
    Path G (trail p f a x) a.length := by
  constructor
  · intro i hi
    unfold trail
    rw [seq_succ f x i hi]
    exact C.adj _ _
  · intro i hi he
    apply straight_pair hs i hi
    apply C.inj (seq f a x (i+1))
    change p (f _ _) = p (f _ _)
    rw [← seq_succ f x (i+1) hi,seq_succ f x i (by omega),C.inv,C.project]
    exact he

lemma closing (x : F) (hw : Holds D f w) {n : ℕ}
    (hl : w.1.length=n) (hn : 1 ≤ n) (hc : Signed.closed w=true) :
    Path G (trail p f (extra w) x) (n+1) ∧
    trail p f (extra w) x n = trail p f (extra w) x 0 ∧
    trail p f (extra w) x (n+1) = trail p f (extra w) x 1 := by
  have hlen : (extra w).length = n+1 := by
    simp [extra,twist_len,hl,hn]
  refine ⟨hlen ▸ C.path x (a:=extra w) hc,?_,?_⟩
  · simp only [trail,seq,extra,← hl,List.take_left,List.take_zero,follow,hw x,C.project]
  · simp only [trail,seq,← hlen,List.take_length,extra,follow_append,hw x,
      C.twist_action,C.project,List.take_append_of_le_length (show 1 ≤ w.1.length by omega)]

lemma impossible (hg : Girth G) (h16 : ¬ cycleGraph 16 ⊑ G)
    (x : F) (hw : Holds D f w) : Signed.bad w ≠ true := by
  intro h
  unfold Signed.bad at h
  split at h
  next h16' =>
    obtain ⟨hp,h0,h1⟩ := C.closing x hw h16' (by decide) h
    exact h16 (cycle_of_sixteen hg hp h0 h1)
  split at h
  next h0 =>
    have hx := hw x
    rw [List.length_eq_zero_iff.mp h0,h] at hx
    exact C.sep x hx.symm
  next hne =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    apply (C.path x h.2).ne hg (by omega) h.1
    simp only [trail,seq,List.take_zero,List.take_length,follow,hw x,C.project]

lemma around (hw : Holds D f w) (hl : w.1.length=32) (x : F)
    (i : ℕ) (hi : i < 64) :
    trail p f (doubled w) x i = trail p f (extra w) x (i%32) := by
  unfold trail seq doubled extra
  rw [List.take_append_of_le_length (show i%32 ≤ w.1.length by omega)]
  by_cases h : i < 32
  · rw [Nat.mod_eq_of_lt h,List.take_append_of_le_length (show i ≤ w.1.length by omega)]
  have hh : (w.1 ++ twist w.2 w.1).take i = w.1 ++ twist w.2 (w.1.take (i-32)) := by
    have eq := List.take_length_add_append (l₁:=w.1) (l₂:=twist w.2 w.1) (i-32)
    rwa [hl,show 32+(i-32)=i by omega,twist_take] at eq
  rw [hh,follow_append,hw x,C.twist_action,C.project,show i%32=i-32 by omega]

lemma thirtytwo (hg : Girth G) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G) (x : F) (hw : Holds D f w) (hu : Holds D f u)
    (hl : u.1.length=32) (hc : Signed.closed u = true)
    (rejects : ∀ i : Fin 64, ∃ z, Signed.bad (Signed.reject k w (cut u i.val) z) = true) :
    cycleGraph 32 ⊑ G := by
  let a := trail p f (extra u) x
  obtain ⟨hp,h0,h1⟩ := C.closing x hu hl (by decide) hc
  let c : Fin 32 → V := fun i => a i.val
  have reduce (i : ℕ) (hi : i < 34) : a (i%32) = a i := by
    by_cases h : i < 32
    · rw [Nat.mod_eq_of_lt h]
    rcases (show i=32 ∨ i=33 by omega) with rfl|rfl
    · exact h0.symm
    · exact h1.symm
  have hs (i : Fin 32) : G.Adj (c i) (c (i+1)) := by
    dsimp only [c]
    rw [Fin.val_add,show (1 : Fin 32).val = 1 by rfl,reduce _ (by omega)]
    exact hp.step i.val (by omega)
  have hn (i : Fin 32) : c i ≠ c (i+2) := by
    dsimp only [c]
    rw [Fin.val_add,show (2 : Fin 32).val = 2 by rfl,reduce _ (by omega)]
    exact hp.nb i.val (by omega)
  refine makeCycle c (unique32 hg odd h16 c hs hn ?_) hs
  intro i he
  have eq : p (follow f (((doubled u).drop i.val).take 14)
      (seq f (doubled u) x i.val)) = p (seq f (doubled u) x i.val) := by
    unfold seq
    rw [← follow_append,← List.take_add]
    change trail p f (doubled u) x (i.val+14) = trail p f (doubled u) x i.val
    rw [C.around hu hl x _ (by omega),C.around hu hl x i.val (by omega),Nat.mod_eq_of_lt i.isLt]
    dsimp only [c,a] at he
    rw [Fin.val_add,show (14:Fin 32).val=14 by rfl] at he
    exact he.symm
  obtain ⟨s,hcut⟩ := C.signed _ eq
  obtain ⟨j,hj⟩ : ∃ j : Fin 64, cut u j.val = (((doubled u).drop i.val).take 14,s) := by
    cases s
    · refine ⟨⟨2*i.val,by omega⟩,?_⟩
      simp only [cut,show 2*i.val/2=i.val by omega,show 2*i.val%2=0 by omega]
      rfl
    · refine ⟨⟨2*i.val+1,by omega⟩,?_⟩
      simp only [cut,show (2*i.val+1)/2=i.val by omega,show (2*i.val+1)%2=1 by omega]
      rfl
  obtain ⟨z,hz⟩ := rejects j
  rw [hj] at hz
  exact C.impossible hg h16 x (C.rejected hw hcut z) hz

lemma no_tests (hg : Girth G) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G) (h32 : ¬ cycleGraph 32 ⊑ G)
    (x : F) (hw : Holds D f w) (hu : Holds D f u) (z : ℕ) : Signed.tests k w u z ≠ true := by
  intro h
  rw [Signed.tests,Bool.or_eq_true] at h
  rcases h with h|h
  · exact C.impossible hg h16 x hu h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact h32 (C.thirtytwo hg odd h16 x hw hu h.1.1 h.1.2 (fun i => ⟨_,h.2 i⟩))

end Cover
end Fourteen.Signed

end

section
namespace Fourteen.Signed
open Labels SimpleGraph

variable {V F : Type} {G : SimpleGraph V}
variable {k : Bool} {p : F → V} {D : F → F} {f : Letter → F → F}
namespace Cover
variable (C : Cover G k p D f)
include C

lemma no_repr (hg : Girth G) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G) (h32 : ¬ cycleGraph 32 ⊑ G) (x : F)
    (i : ℕ) (hi : i < 1280) (hk : Signed.kind i = k) :
    ¬ Holds D f (decode (record i % 4096)) := by
  subst k
  intro hw
  exact C.no_tests hg odd h16 h32 x hw (C.calculated hw (record i >>> 12))
    (cutdata (record i)) (orbitall i hi)

lemma no_seed (hg : Girth G) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G) (h32 : ¬ cycleGraph 32 ⊑ G) (x : F)
    (n : ℕ) (hn : n < 4096) (hc : Signed.closed (decode n) = true) :
    ¬ Holds D f (decode n) := by
  intro hw
  have hz := moveall k n hn
  simp only [verifyMove,checkMove,hc,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq] at hz
  apply C.no_repr hg odd h16 h32 x _ hz.1.1 hz.1.2
  rw [← hz.2]
  exact C.operated hw _

theorem no_word (hg : Girth G) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G) (h32 : ¬ cycleGraph 32 ⊑ G) (x : F)
    (w : Word) (s : Bool) (hl : w.length = 11) (hs : straight true (1::w) = true)
    (hc : straight true (1::(w++[0])) = true) : ¬ Holds D f (0::1::1::w,s) := by
  obtain ⟨j,hj,hspell⟩ := spelled 1 w hs
  rw [hl] at hj hspell
  obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, n < 4096 ∧ decode n = (0::1::1::w,s) := by
    change j < 2048 at hj
    cases s
    · refine ⟨j,by omega,?_⟩
      simp only [decode,Nat.mod_eq_of_lt hj,hspell,decide_eq_false (show ¬ j ≥ 2048 by omega)]
    · refine ⟨j+2048,by omega,?_⟩
      simp only [decode,show (j+2048)%2048=j by omega,hspell,
        decide_eq_true (show j+2048 ≥ 2048 by omega)]
  rw [← hn']
  apply C.no_seed hg odd h16 h32 x _ hn
  rw [hn']
  have e : twist s [0] = [0] := by cases s <;> rfl
  change straight true ((0::1::1::w) ++ twist s [0]) = true
  rw [e,List.cons_append,List.cons_append,List.cons_append,straight,
    Bool.and_eq_true,decide_eq_true_eq,straight,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by decide,by decide,hc⟩

end Cover
end Fourteen.Signed

end

section
/-
# Lifting a mixed window

Suppose a matching edge is followed by two nonmatching edges.
Choose the initial frame so that the next letter is 1. Thereafter
nonbacktracking forces the third letter to be 1 as well. The final
edge into the initial vertex must be nonmatching.
-/
namespace Fourteen.Signed
open Labels Function SimpleGraph
open Fin.NatCast
variable {V F : Type} {G : SimpleGraph V} {M : V → V}
variable {k : Bool} {p : F → V} {D : F → F} {f : Letter → F → F}
variable [Fintype V] [DecidableRel G.Adj]

namespace Cover
variable (C : Cover G k p D f)
include C

lemma neighbor (hd : ∀ y, G.degree y = 3) (x : F) {v : V} (e : G.Adj (p x) v) :
    ∃ i, p (f i x) = v := by
  rcases three hd (C.adj x 0) (C.adj x 1) (C.adj x 2) e
      ((C.inj x).ne (by decide)) ((C.inj x).ne (by decide)) ((C.inj x).ne (by decide))
    with h|h|h
  · exact ⟨0,h.symm⟩
  · exact ⟨1,h.symm⟩
  · exact ⟨2,h.symm⟩

lemma lift_tail (hd : ∀ y, G.degree y = 3) (hm : ∀ y, p (f 0 y)=M (p y))
    (n : ℕ) (a : ℕ → V) (ha : Path G a (n+2)) (hend : a (n+2) = M (a (n+1)))
    (x : F) (i : Letter) (h0 : p x = a 0) (h1 : p (f i x) = a 1) :
    ∃ w : Word, w.length=n ∧ straight true (i::w)=true ∧
      straight true (i::(w++[0]))=true ∧ p (follow f (i::w) x) = a (n+1) := by
  induction n generalizing a x i with
  | zero =>
    have e : back true i ≠ 0 := by
      intro he
      apply ha.nb 0 (by decide)
      rw [hend,← h1,← hm,← he,C.inv,C.project,h0]
    refine ⟨[],rfl,rfl,?_,h1⟩
    simp [straight,e]
  | succ n ih =>
    obtain ⟨j,hj⟩ := C.neighbor hd (f i x) (v:=a 2)
      (by rw [h1]; exact ha.step 1 (by omega))
    have e : back true i ≠ j := by
      intro he
      apply ha.nb 0 (by omega)
      rw [← hj,← he,C.inv,C.project,h0]
    have hb : Path G (fun r => a (r+1)) (n+2) := by
      exact ⟨fun r hr => ha.step (r+1) (by omega),fun r hr => ha.nb (r+1) (by omega)⟩
    obtain ⟨w,hl,hs,hc,hw⟩ := ih _ hb hend (f i x) j h1 hj
    refine ⟨j::w,by simp [hl],?_,?_,hw⟩
    · rw [straight,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨e,hs⟩
    · rw [List.cons_append,straight,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨e,hc⟩

theorem no_window (hd : ∀ y, G.degree y = 3) (hm : ∀ y, p (f 0 y)=M (p y))
    (hg : Girth G) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G) (h32 : ¬ cycleGraph 32 ⊑ G)
    {a : Ring V} (ha : Good G a) (h1 : a 1 = M (a 0))
    (h2 : a 2 ≠ M (a 1)) (h3 : a 3 ≠ M (a 2)) (y : F) (hy : p y = a 0) : False := by
  have hy1 : p (f 0 y) = a 1 := by rw [hm,hy,h1]
  obtain ⟨j,hj⟩ := C.neighbor hd (f 0 y) (v:=a 2) (by rw [hy1]; exact ha.step 1)
  have hn : j ≠ 0 := by
    rintro rfl
    exact h2 (by rw [← hj,hm,hy1])
  obtain ⟨x,hx,hx2⟩ : ∃ x, p x = a 0 ∧ p (f 1 (f 0 x)) = a 2 := by
    rcases (by decide : ∀ i : Letter, i ≠ 0 → i=1 ∨ i=2) j hn with rfl|rfl
    · exact ⟨y,hy,hj⟩
    · refine ⟨D y,(C.proj y).trans hy,?_⟩
      rw [show f 0 (D y)=D (f 0 y) from C.opp 0 y,
        show f 1 (D (f 0 y))=D (f 2 (f 0 y)) from C.opp 2 _,C.proj,hj]
  have hx1 : p (f 0 x) = a 1 := by rw [hm,hx,h1]
  obtain ⟨j,hj⟩ := C.neighbor hd (f 1 (f 0 x)) (v:=a 3) (by rw [hx2]; exact ha.step 2)
  have hj0 : j ≠ 0 := by
    intro e
    exact h3 (by rw [← hj,e,hm,hx2])
  have hj2 : j ≠ 2 := by
    intro e
    apply ha.inj.ne (show (1:Fin 14) ≠ 3 by decide)
    rw [← hj,e,show f 2 (f 1 (f 0 x))=f 0 x by simpa [cross,sw,back] using C.inv 1 (f 0 x),hx1]
  have hj1 := (by decide : ∀ i : Letter, i ≠ 0 → i ≠ 2 → i=1) j hj0 hj2
  subst j
  let b := fun i : ℕ => a ((i+2 : ℕ) : Fin 14)
  have hb : Path G b 13 :=
    ⟨fun i hi => (ha.path 15).step (i+2) (by omega),
      fun i hi => (ha.path 15).nb (i+2) (by omega)⟩
  obtain ⟨w,hl,hs,hc,hw⟩ := C.lift_tail hd hm 11 b hb h1 (f 1 (f 0 x)) 1 hx2 hj
  have ret : p (follow f (0::1::1::w) x) = p x := hw.trans hx.symm
  obtain ⟨s,h⟩ := C.signed x ret
  exact C.no_word hg odd h16 h32 x w s hl hs hc h

end Cover
end Fourteen.Signed

end

section
/-
# Two frames above a vertex

A frame points along a nonmatching edge. There are exactly two choices,
interchanged by the involution D. Reversing the distinguished edge
before or after applying D gives the two ways of moving along the
nonmatching line.
-/
namespace Fourteen.Ports
open SimpleGraph Function

variable {V : Type} {G : SimpleGraph V} {M : V → V}

structure Frame (G : SimpleGraph V) (M : V → V) where
  x : V
  u : V
  adj : G.Adj x u
  ne : u ≠ M x

lemma Frame.ext {a b : Frame G M} (h : a.x=b.x) (k : a.u=b.u) : a=b := by
  cases a
  cases b
  congr

variable [Fintype V] [DecidableRel G.Adj]
namespace Action

variable (S : Action G M)

def reverse (a : Frame G M) : Frame G M :=
  ⟨a.u,a.x,a.adj.symm,S.flip_non a.ne⟩

def act (g : G ≃g G) (a : Frame G M) : Frame G M :=
  ⟨g a.x,g a.u,g.map_rel_iff.mpr a.adj,by rw [S.equiv]; exact g.injective.ne a.ne⟩

include S

lemma move (a b : Frame G M) : ∃ g : G ≃g G, S.act g a = b := by
  obtain ⟨g,h,k⟩ := S.nt _ _ _ _ a.adj a.ne b.adj b.ne
  exact ⟨g,Frame.ext h k⟩

lemma pair_exists (a : Frame G M) : ∃ b : Frame G M, b.x = a.x ∧ b ≠ a := by
  obtain ⟨v,hv,h1,h2⟩ := fourth S.hd (S.ma _) a.adj a.ne.symm
  exact ⟨⟨_,v,hv,h1.symm⟩,rfl,fun e => h2 (congrArg Frame.u e.symm)⟩

noncomputable def D (a : Frame G M) := Classical.choose (S.pair_exists a)

lemma D_x (a : Frame G M) : (S.D a).x = a.x := (Classical.choose_spec (S.pair_exists a)).1
lemma D_ne (a : Frame G M) : S.D a ≠ a := (Classical.choose_spec (S.pair_exists a)).2
lemma D_u (a : Frame G M) : (S.D a).u ≠ a.u := fun h => S.D_ne a (Frame.ext (S.D_x a) h)

lemma two (a b : Frame G M) (he : a.x = b.x) : a=b ∨ a=S.D b := by
  by_cases e : b.u=a.u
  · exact Or.inl (Frame.ext he e.symm)
  have hd : G.Adj b.x (S.D b).u := by simpa only [S.D_x] using (S.D b).adj
  have hdn : (S.D b).u ≠ M b.x := by simpa only [S.D_x] using (S.D b).ne
  have ha : G.Adj b.x a.u := by rw [← he]; exact a.adj
  have han : a.u ≠ M b.x := by rw [← he]; exact a.ne
  exact Or.inr (Frame.ext (he.trans (S.D_x b).symm)
    (S.other b.adj b.ne hd hdn ha han (S.D_u b).symm e))

lemma D_invol (a : Frame G M) : S.D (S.D a) = a :=
  (S.two (S.D (S.D a)) a ((S.D_x _).trans (S.D_x _))).resolve_right (S.D_ne _)

lemma act_D (g : G ≃g G) (a : Frame G M) : S.act g (S.D a) = S.D (S.act g a) := by
  apply (S.two _ _ (show (S.act g (S.D a)).x = (S.act g a).x from congrArg g (S.D_x _))).resolve_left
  intro e
  exact S.D_u a (g.injective (congrArg Frame.u e))

lemma act_reverse (g : G ≃g G) (a : Frame G M) :
    S.act g (S.reverse a) = S.reverse (S.act g a) := rfl

lemma reverse_twice (a : Frame G M) : S.reverse (S.reverse a) = a := rfl

end Action
end Fourteen.Ports

end

section
/-
# Matching transport

Choose a single frame on either side of a matching edge. Coupling says
that the stabilizer of the first frame fixes the second. Transport by
automorphisms therefore defines a well-defined map of frames over M.
It is equivariant and surjective. In particular it commutes with the
interchange D, and its square is uniformly either the identity or D.
-/
namespace Fourteen.Ports.Action
open SimpleGraph Function

variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable [Fintype V] [DecidableRel G.Adj]
variable (S : Action G M)
include S

lemma transport_unique (paired : Coupled G M) {a b : Frame G M} (hb : b.x = M a.x)
    {g h : G ≃g G} (e : S.act g a = S.act h a) : S.act g b = S.act h b := by
  have ex : g a.x = h a.x := congrArg Frame.x e
  have eu : g a.u = h a.u := congrArg Frame.u e
  have hx : G.Adj (M a.x) b.u := by rw [← hb]; exact b.adj
  have hn : b.u ≠ a.x := by simpa only [hb,S.inv] using b.ne
  have hu := paired a.x a.u b.u a.adj a.ne hx hn (g.trans h.symm)
    (by change h.symm (g a.x)=a.x; rw [ex]; simp)
    (by change h.symm (g a.u)=a.u; rw [eu]; simp)
  apply Frame.ext
  · change g b.x = h b.x
    rw [hb,← S.equiv,← S.equiv,ex]
  · change g b.u = h b.u
    change h.symm (g b.u) = b.u at hu
    simpa using congrArg h hu

lemma transport_exists (paired : Coupled G M) (a : Frame G M) :
    ∃ A : Frame G M → Frame G M, (∀ z, (A z).x = M z.x) ∧
      ∀ g : G ≃g G, ∀ z, A (S.act g z) = S.act g (A z) := by
  have base : ∃ y : Frame G M, y.x = M a.x := by
    have : ∃ v, G.Adj (M a.x) v ∧ v ≠ a.x := by
      by_contra! hn
      have sub : G.neighborFinset (M a.x) ⊆ ({a.x} : Finset V) := by
        intro z hz
        exact Finset.mem_singleton.mpr (hn z ((G.mem_neighborFinset _ _).mp hz))
      have hh := Finset.card_le_card sub
      rw [G.card_neighborFinset_eq_degree,S.hd,Finset.card_singleton] at hh
      omega
    obtain ⟨v,hv,hn⟩ := this
    exact ⟨⟨_,v,hv,by rwa [S.inv]⟩,rfl⟩
  obtain ⟨y,hy⟩ := base
  choose t ht using S.move a
  let A := fun z => S.act (t z) y
  refine ⟨A,?_,?_⟩
  · intro z
    change t z y.x = M z.x
    rw [hy,← S.equiv,show t z a.x=z.x from congrArg Frame.x (ht z)]
  · intro j z
    change S.act (t (S.act j z)) y = S.act ((t z).trans j) y
    apply S.transport_unique paired hy
    rw [ht]
    exact congrArg (S.act j) (ht z).symm

variable {A : Frame G M → Frame G M}

lemma surj (he : ∀ g : G ≃g G, ∀ z, A (S.act g z) = S.act g (A z)) : Surjective A := by
  intro a
  obtain ⟨g,hg⟩ := S.move (A a) a
  exact ⟨S.act g a,(he _ _).trans hg⟩

lemma transport_D (hx : ∀ z, (A z).x = M z.x)
    (he : ∀ g : G ≃g G, ∀ z, A (S.act g z) = S.act g (A z)) (a : Frame G M) :
    A (S.D a) = S.D (A a) := by
  apply (S.two _ _ (show (A (S.D a)).x = (A a).x by rw [hx,hx,S.D_x])).resolve_left
  intro hn
  obtain ⟨z,hz⟩ := S.surj he (S.D (A a))
  have h : M z.x = M a.x := by rw [← hx,← hx,hz,S.D_x]
  have eq : z.x = a.x := by simpa only [S.inv] using congrArg M h
  apply S.D_ne (A a)
  rw [← hz]
  rcases S.two z a eq with rfl|e
  · rfl
  · rw [e,hn]

lemma transport_square (hx : ∀ z, (A z).x = M z.x)
    (he : ∀ g : G ≃g G, ∀ z, A (S.act g z) = S.act g (A z)) (a : Frame G M) :
    ∃ k : Bool, ∀ z, A (A z) = Signed.sw S.D k z := by
  have eq : (A (A a)).x = a.x := by rw [hx,hx,S.inv]
  rcases S.two (A (A a)) a eq with e|e
  · refine ⟨false,fun z => ?_⟩
    obtain ⟨g,rfl⟩ := S.move a z
    rw [he,he,e]
    rfl
  · refine ⟨true,fun z => ?_⟩
    obtain ⟨g,rfl⟩ := S.move a z
    rw [he,he,e,S.act_D]
    rfl

end Fourteen.Ports.Action

end

section
namespace Fourteen.Ports.Action
open SimpleGraph Function Labels

variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable [Fintype V] [DecidableRel G.Adj]
variable (S : Action G M)
include S

noncomputable def nav (A : Frame G M → Frame G M) (i : Letter) (a : Frame G M) :=
  if i = 0 then A a else if i = 1 then S.D (S.reverse a) else S.reverse (S.D a)

lemma cover (paired : Coupled G M) (a : Frame G M) :
    ∃ (k : Bool) (f : Letter → Frame G M → Frame G M),
      Signed.Cover G k Frame.x S.D f ∧ ∀ x, (f 0 x).x = M x.x := by
  obtain ⟨A,hx,he⟩ := S.transport_exists paired a
  obtain ⟨k,hk⟩ := S.transport_square hx he a
  have p0 (x) : (S.nav A 0 x).x = M x.x := hx x
  have p1 (x) : (S.nav A 1 x).x = x.u := S.D_x (S.reverse x)
  have p2 (x) : (S.nav A 2 x).x = (S.D x).u := rfl
  refine ⟨k,S.nav A,⟨S.D_invol,S.D_ne,S.D_x,S.two,?_,?_,?_,?_,?_⟩,p0⟩
  · intro x i j e
    have h01 : (S.nav A 0 x).x ≠ (S.nav A 1 x).x := by rw [p0,p1]; exact x.ne.symm
    have h02 : (S.nav A 0 x).x ≠ (S.nav A 2 x).x := by
      rw [p0,p2]
      simpa only [S.D_x] using (S.D x).ne.symm
    have h12 : (S.nav A 1 x).x ≠ (S.nav A 2 x).x := by rw [p1,p2]; exact (S.D_u x).symm
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (h01 e).elim | exact (h01.symm e).elim | exact (h02 e).elim |
        exact (h02.symm e).elim | exact (h12 e).elim | exact (h12.symm e).elim
  · intro x i
    fin_cases i
    · change G.Adj x.x (S.nav A 0 x).x
      rw [p0]
      exact S.ma x.x
    · change G.Adj x.x (S.nav A 1 x).x
      rw [p1]
      exact x.adj
    · change G.Adj x.x (S.D x).u
      simpa only [S.D_x] using (S.D x).adj
  · intro i x
    fin_cases i
    · exact S.transport_D hx he x
    · change S.reverse (S.D (S.D x)) = S.D (S.D (S.reverse x))
      rw [S.D_invol,S.D_invol]
    · rfl
  · intro i x
    fin_cases i
    · change A (A x) = Signed.sw S.D (Signed.cross k 0) x
      simpa [Signed.cross] using hk x
    · change S.reverse (S.D (S.D (S.reverse x))) = Signed.sw S.D (Signed.cross k 1) x
      rw [S.D_invol,S.reverse_twice]
      simp [Signed.sw,Signed.cross]
    · change S.D (S.reverse (S.reverse (S.D x))) = Signed.sw S.D (Signed.cross k 2) x
      rw [S.reverse_twice,S.D_invol]
      simp [Signed.sw,Signed.cross]
  · intro x y
    obtain ⟨g,hg⟩ := S.move x y
    refine ⟨S.act g,hg,S.act_D g,?_⟩
    intro i z
    fin_cases i
    · exact (he _ _).symm
    · exact S.act_D g (S.reverse z)
    · exact congrArg S.reverse (S.act_D g z)

end Fourteen.Ports.Action

end

section
/-
# The coupled case

Whenever a 14-cycle contains two consecutive nonmatching edges,
the preceding edge is also nonmatching. Iterating around the cycle
shows that it is an entire component of the nonmatching 2-factor.
-/
namespace Fourteen.Ports.Action
open SimpleGraph Function
open Fin.NatCast

variable {V : Type} {G : SimpleGraph V} {M : V → V}
variable [Fintype V] [DecidableRel G.Adj]

theorem coupled_pure (S : Action G M) (paired : Coupled G M)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G) (h32 : ¬ cycleGraph 32 ⊑ G)
    {c : Ring V} (ha : Good G c) (h1 : c 1 ≠ M (c 0)) (h13 : c 13 ≠ M (c 0)) :
    ∀ i, c (i+1) ≠ M (c i) := by
  let N (i : Fin 14) := c (i+1) ≠ M (c i)
  have prev (i : Fin 14) (h : N (i+1)) (h' : N (i+2)) : N i := by
    intro he
    let b := fun j => c (i+j)
    have hb : Good G b := by
      refine ⟨ha.inj.comp (add_right_injective i),fun j => ?_⟩
      simpa only [b,← add_assoc] using ha.step (i+j)
    have b1 : b 1 = M (b 0) := by simpa [b] using he
    have b2 : b 2 ≠ M (b 1) := by
      simpa only [b,N,(by decide : ∀ r : Fin 14, r+1+1=r+2) i] using h
    have b3 : b 3 ≠ M (b 2) := by
      simpa only [b,N,(by decide : ∀ r : Fin 14, r+2+1=r+3) i] using h'
    have hn : b 13 ≠ M (b 0) := by rw [← b1]; exact hb.inj.ne (by decide)
    let y : Frame G M := ⟨b 0,b 13,(hb.step 13).symm,hn⟩
    obtain ⟨k,f,C,hm⟩ := S.cover paired y
    exact C.no_window S.hd hm S.hg odd h16 h32 hb b1 b2 b3 y rfl
  have run (n : ℕ) : N (-(n:Fin 14)-1) ∧ N (-(n:Fin 14)) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,neg_zero]
      exact ⟨S.flip_non h13,h1⟩
    | succ j ih =>
      rw [Nat.cast_succ,neg_add,← sub_eq_add_neg]
      refine ⟨prev _ ?_ ?_,ih.1⟩
      · rw [sub_add_cancel]
        exact ih.1
      · rw [(by decide : ∀ r : Fin 14, r-1-1+2=r) (-(j:Fin 14))]
        exact ih.2
  intro i
  change N i
  simpa using (run (-i).val).2

end Fourteen.Ports.Action

end

open SimpleGraph Fourteen in
theorem cubic_transitive_fourteen :
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x = 3) → (∀ x y, ∃ g : G ≃g G, g x = y) →
    (∀ m : ℕ, 3 ≤ m → m < 14 → ¬cycleGraph m ⊑ G) →
    (∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) →
    cycleGraph 14 ⊑ G →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  intro V G _ _ hd ht hg odd h14
  obtain ⟨C⟩ := h14
  by_cases h16 : cycleGraph 16 ⊑ G
  · exact ⟨4,by decide,h16⟩
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact ⟨5,by decide,h32⟩
  by_cases easy : (∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty) →
      ∀ x u v, (turn G x u v).card ≤ 1
  · exact Fourteen.Closure.close hd ht hg odd C easy
  obtain ⟨full,bad⟩ := Classical.not_imp.mp easy
  push Not at bad
  rcases Ports.cases hd ht hg (C 0) with ⟨f,hf,adj,hs,hi⟩|⟨M,S⟩|arc
  · obtain ⟨x,u,v,h⟩ := bad
    exact (not_lt_of_ge (Fourteen.Labels.turn_le_one hd f hf adj hs hi hg odd h16 h32 x u v) h).elim
  · apply PolygonFactor.tiled (C 0) (fun v => (hd v).ge) _ hg odd
    apply S.factor ht full
    by_cases paired : Ports.Coupled G M
    · exact fun _ ha h1 h13 => S.coupled_pure paired odd h16 h32 ha h1 h13
    · exact fun _ ha h1 h13 => S.independent_pure (S.independent paired) h32 ha h1 h13
  · have threePaths := Ports.arc_unique hd hg arc h32 full bad
    rcases Crown.short_or_crown hd hg odd (Fourteen.Closure.goodCopy C) threePaths with h|h|h
    · exact (h16 h).elim
    · exact (h32 h).elim
    · exact ⟨6,by decide,h⟩

#print axioms cubic_transitive_fourteen
