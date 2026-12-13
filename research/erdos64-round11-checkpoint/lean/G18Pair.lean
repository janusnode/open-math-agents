import Mathlib
import Wide18Dyadic

/-!
# Erdős 64, reduction for vertex-transitive cubic graphs of girth eighteen

By @janusnode, round 11. The graph has no odd cycle. If a turn is missing,
or no turn is repeated, the graph contains a cycle of power-of-two length.
See Eighteen.reduce_full_repeated for the exact remaining hypothesis.

The separate arithmetic module Wide18Dyadic is imported to limit kernel
memory usage. Both modules use ordinary Lean verification with Mathlib.
-/

section
/- # A spanning factor of octadecagons suffices for Erdős 64

By @janusnode. The mixed-turn selection, vertex-counted segment
calculus and cyclic chain arithmetic are adapted from @qtyan0721
in lefttosolve2/open-math-agents PR 260883 at
cdbb89c1fa87dd9cd1783c502385d53302fe5869 (Apache 2.0).

Only a chosen partition into 18-cycles is required. Additional
18-cycles may intersect these polygons arbitrarily. A longest
disjoint chain of polygons connected using turns 1, 2, 4 forces
both exits of its last polygon to lead back into the chain.
The one exceptional return ends at the same antipodal vertex
for either sign. Taking both exits would violate the girth. -/

namespace Octadecagon
open SimpleGraph Function Fin.NatCast
variable {V : Type} {G : SimpleGraph V}

/-- Each complete triple of turns permits gains of 16, fourteen and 10 edges. -/
lemma fill {t z : ℕ} (ht : 3 ≤ t) (lo : 12 ≤ z) (hi : z + 12 ≤ 20*t) :
    ∃ i j k : ℕ, i ≤ t ∧ j ≤ t ∧ k ≤ t ∧ z = 8*i + 7*j + 5*k := by
  induction t, ht using Nat.le_induction generalizing z with
  | base =>
    have check : ∀ a : Fin 49, 12 ≤ a.val → ∃ i j k : Fin 4,
        a.val = 8*i.val + 7*j.val + 5*k.val := by decide +kernel
    obtain ⟨i,j,k,h⟩ := check ⟨z,by omega⟩ lo
    exact ⟨i.val,j.val,k.val,by omega,by omega,by omega,h⟩
  | succ t h ih =>
    by_cases fit : z+12 ≤ 20*t
    · obtain ⟨i,j,k,a,b,c,e⟩ := ih lo fit
      exact ⟨i,j,k,by omega,by omega,by omega,e⟩
    · obtain ⟨i,j,k,a,b,c,e⟩ := ih (z := z-20) (by omega) (by omega)
      exact ⟨i+1,j+1,k+1,by omega,by omega,by omega,by omega⟩

/- The closing polygon has cyclic separation d, possibly zero. The internal
turn counts differ by at most one. The lone exceptional profile is recorded explicitly. -/
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
lemma select_length (a b c d : ℕ) (hd : d ≤ 9)
    (h1 : a ≤ b+1) (h2 : a ≤ c+1) (h3 : b ≤ a+1) (h4 : b ≤ c+1)
    (h5 : c ≤ a+1) (h6 : c ≤ b+1) (ok : ¬ (a=1 ∧ b=1 ∧ c=1 ∧ d=9))
    (lo : 18 ≤ 2*a+3*b+5*c+(d+1)) (ev : (2*a+3*b+5*c+(d+1)) % 2 = 0) :
    ∃ i j k l e : ℕ, i ≤ a ∧ j ≤ b ∧ k ≤ c ∧
     (l = d+1 ∨ (0 < d ∧ l = 19-d)) ∧ 2 ≤ e ∧
      2*a+3*b+5*c+16*i+14*j+10*k+l = 2^e := by
  let t := min a (min b c)
  by_cases ht : 3 ≤ t
  · let u := 2*a+3*b+5*c+(d+1)
    have ub : u ≤ 10*t+20 := by unfold u t; omega
    obtain ⟨e,pe,qe⟩ := exists_nat_pow_near (by omega : 1 ≤ u+23) (by decide : 1 < (2:ℕ))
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
  · have finite_check : ∀ a b c : Fin 4, ∀ d : Fin 10,
        a.val ≤ b.val+1 → a.val ≤ c.val+1 → b.val ≤ a.val+1 → b.val ≤ c.val+1 →
        c.val ≤ a.val+1 → c.val ≤ b.val+1 → (¬ (a.val=1 ∧ b.val=1 ∧ c.val=1 ∧ d.val=9)) →
        18 ≤ 2*a.val+3*b.val+5*c.val+(d.val+1) →
        (2*a.val+3*b.val+5*c.val+(d.val+1)) % 2 = 0 →
        ∃ i j k : Fin 4, i.val ≤ a.val ∧ j.val ≤ b.val ∧ k.val ≤ c.val ∧
          (let u := 2*a.val+3*b.val+5*c.val+16*i.val+14*j.val+10*k.val
           u+(d.val+1) = 32 ∨ u+(d.val+1) = 64 ∨
           (0 < d.val ∧ (u+(19-d.val) = 32 ∨ u+(19-d.val) = 64))) := by decide +kernel
    unfold t at ht
    obtain ⟨i,j,k,hi,hj,hk,h⟩ := finite_check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
      ⟨d,by omega⟩ h1 h2 h3 h4 h5 h6 ok lo ev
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
lemma forward (c : (cycleGraph 18).Copy G) (i : Fin 18) (d : ℕ) (hd : d < 18) :
    Segment (Set.range c) (c i) (c (i+(d : Fin 18))) (d+1) := by
  apply (spec _ _ _ _).mpr
  refine ⟨by omega, fun j => c (i+(j : Fin 18)), by simp, by simp, fun j _ => ⟨_, rfl⟩, ?_, ?_⟩
  · intro j k hj hk e
    have eq := congrArg Fin.val (add_left_cancel (c.injective e))
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : j < 18),
      Nat.mod_eq_of_lt (by omega : k < 18)] using eq
  · intro j hj
    apply c.toHom.map_adj
    rw [cycleGraph_adj]
    right
    push_cast
    rw [← add_assoc, add_sub_cancel_left]

lemma backward (c : (cycleGraph 18).Copy G) (i : Fin 18) (d : ℕ) (hd : d < 18) :
    Segment (Set.range c) (c i) (c (i-(d : Fin 18))) (d+1) := by
  apply (spec _ _ _ _).mpr
  refine ⟨by omega, fun j => c (i-(j : Fin 18)), by simp, by simp, fun j _ => ⟨_, rfl⟩, ?_, ?_⟩
  · intro j k hj hk e
    have eq := congrArg Fin.val (sub_right_inj.mp (c.injective e))
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : j < 18),
      Nat.mod_eq_of_lt (by omega : k < 18)] using eq
  · intro j hj
    apply c.toHom.map_adj
    rw [cycleGraph_adj]
    left
    push_cast
    rw [← sub_sub, sub_sub_cancel]

lemma leave [Fintype V] [DecidableRel G.Adj] (c : (cycleGraph 18).Copy G)
    (deg : ∀ x, 3 ≤ G.degree x)
    (short : ∀ j, 3 ≤ j → j ≤ 17 → j ≠ 18 → ¬ cycleGraph j ⊑ G)
    (i : Fin 18) : ∃ y, G.Adj (c i) y ∧ y ∉ Set.range c := by
  classical
  have lt : ({c (i-1), c (i+1)} : Finset V).card < (G.neighborFinset (c i)).card := by
    rw [card_neighborFinset_eq_degree]
    exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp; exact deg _)
  obtain ⟨y,hy,h⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have a := (G.mem_neighborFinset _ _).mp hy
  refine ⟨y, a, ?_⟩
  rintro ⟨j,rfl⟩
  have hn : ¬ (cycleGraph 18).Adj i j := by
    intro adj
    apply h
    have hij : j ∈ (cycleGraph 18).neighborSet i := adj
    rw [cycleGraph_neighborSet] at hij
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact (show j = i-1 ∨ j = i+1 from hij).imp (congrArg c) (congrArg c)
  have far : ∀ i j : Fin 18, i ≠ j → ¬ (cycleGraph 18).Adj i j →
      ∃ r : Fin 10, 2 ≤ r.val ∧ (i + (r.val : Fin 18) = j ∨ i - (r.val : Fin 18) = j) := by decide
  obtain ⟨r,hr,hh⟩ := far i j (fun e => a.ne (congrArg c e)) hn
  have pp : Segment (Set.range c) (c i) (c j) (r.val+1) := by
    rcases hh with e|e
    · rw [← e]
      exact forward spec c i _ (by omega)
    · rw [← e]
      exact backward spec c i _ (by omega)
  exact short _ (by omega) (by omega) (by omega) ⟨(finishSegment spec pp (by omega) a.symm).choose⟩

lemma turn (c : (cycleGraph 18).Copy G) (i : Fin 18) (r : ℕ) (hr : 1 ≤ r) (h : r ≤ 4)
    (hi : i = (r : Fin 18) ∨ i = -(r : Fin 18)) (l : ℕ) (hl : l = r+1 ∨ l = 19-r) :
    Segment (Set.range c) (c 0) (c i) l := by
  have f := forward spec c 0 r (by omega)
  have b := backward spec c 0 r (by omega)
  have f' := forward spec c 0 (18-r) (by omega)
  have b' := backward spec c 0 (18-r) (by omega)
  have eq : ((18-r : ℕ) : Fin 18) = -(r : Fin 18) := by
    rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl|rfl|rfl|rfl <;> decide
  rw [eq, zero_add] at f'
  rw [eq, zero_sub, neg_neg] at b'
  rw [zero_add] at f
  rw [zero_sub] at b
  rcases hi with rfl|rfl <;> rcases hl with rfl|rfl
  · exact f
  · rw [show 19-r = 18-r+1 by omega]
    exact b'
  · exact b
  · rw [show 19-r = 18-r+1 by omega]
    exact f'

/- Extend the initial arc through n complete turns, prescribing how many turns
of each residue use the longer arc. Vertex counts add across the joining edges. -/
set_option maxHeartbeats 3000000 in
lemma chain (C : ℕ → (cycleGraph 18).Copy G) (I : ℕ → Fin 18)
    (dir : ∀ n : ℕ, I n = ((n%3+1+n%3/2 : ℕ) : Fin 18) ∨ I n = -((n%3+1+n%3/2 : ℕ) : Fin 18))
    (s n l : ℕ) (adj : ∀ i, i < s+n → G.Adj (C i (I i)) (C (i+1) 0)) (start : Segment (Set.range (C s)) x (C s (I s)) l)
    (sep : ∀ i j, s ≤ i → i < j → j ≤ s+n → Disjoint (Set.range (C i)) (Set.range (C j)))
    (a b c : ℕ) (ha : a + (s+3)/3 = (s+n+3)/3) (hb : b + (s+2)/3 = (s+n+2)/3)
    (hc : c + (s+1)/3 = (s+n+1)/3)
    (i j k : ℕ) (hi : i ≤ a) (hj : j ≤ b) (hk : k ≤ c) :
    ∃ S : Set V, (∀ v ∈ S, ∃ m, s ≤ m ∧ m ≤ s+n ∧ v ∈ Set.range (C m)) ∧
      Segment S x (C (s+n) (I (s+n))) (2*a+3*b+5*c+16*i+14*j+10*k+l) := by
  induction n generalizing a b c i j k with
  | zero =>
    have he : 2*a+3*b+5*c+16*i+14*j+10*k+l = l := by omega
    rw [he, add_zero]
    exact ⟨_,fun v hv => ⟨s,le_rfl,le_rfl,hv⟩,start⟩
  | succ n ih =>
    have add (a' b' c' i' j' k' d : ℕ)
        (ha' : a' + (s+3)/3 = (s+n+3)/3) (hb' : b' + (s+2)/3 = (s+n+2)/3)
        (hc' : c' + (s+1)/3 = (s+n+1)/3)
        (hi' : i' ≤ a') (hj' : j' ≤ b') (hk' : k' ≤ c')
        (hd : d = (s+n+1)%3+1+(s+n+1)%3/2+1 ∨ d = 19-((s+n+1)%3+1+(s+n+1)%3/2))
        (hlen : 2*a+3*b+5*c+16*i+14*j+10*k+l = 2*a'+3*b'+5*c'+16*i'+14*j'+10*k'+l+d) :
        ∃ S : Set V, (∀ v ∈ S, ∃ m, s ≤ m ∧ m ≤ s+n.succ ∧ v ∈ Set.range (C m)) ∧
          Segment S x (C (s+n.succ) (I (s+n.succ))) (2*a+3*b+5*c+16*i+14*j+10*k+l) := by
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
      · apply add (a-1) b c (i-1) j k 18 <;> omega
    · by_cases z : j = 0
      · apply add a (b-1) c i j k 3 <;> omega
      · apply add a (b-1) c i (j-1) k 17 <;> omega
    · by_cases z : k = 0
      · apply add a b (c-1) i j k 5 <;> omega
      · apply add a b (c-1) i j (k-1) 15 <;> omega


end Segments
end Octadecagon
end

section
open SimpleGraph Function Fin.NatCast
namespace Octadecagon
variable {V : Type} {G : SimpleGraph V}

abbrev Tile (G : SimpleGraph V) := (cycleGraph 18).Copy G
abbrev Port := Fin 18

def Near (i j : Port) (d : ℕ) : Prop :=
  i + (d : Fin 18) = j ∨ i - (d : Fin 18) = j

lemma near (i j : Port) : ∃ d : ℕ, d ≤ 9 ∧ Near i j d := by
  obtain ⟨d,h⟩ := (show ∀ i j : Fin 18, ∃ d : Fin 10,
    i + (d.val : Fin 18) = j ∨ i - (d.val : Fin 18) = j by decide) i j
  exact ⟨d.val,by omega,h⟩

def sign (i : Port) (r : ℕ) : Prop := i = (r : Fin 18) ∨ i = -(r : Fin 18)

def hit (C : ℕ → Tile G) (I : ℕ → Port) (m : ℕ) (u : V) : Prop :=
  ∃ s j, m=s+3 ∧ u = C s j ∧ Near j (I s) 9

/-- A chain of m edges connecting m+1 disjoint chosen polygons.
The sign of the final turn is still free. -/
structure Prefix (C : ℕ → Tile G) (I : ℕ → Port) (m : ℕ) : Prop where
  dir : ∀ n, sign (I n) (n%3+1+n%3/2)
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
    refine ⟨fun _ => C₀,fun n => ((n%3+1+n%3/2 : ℕ) : Fin 18),⟨fun _ => Or.inl rfl,?_,?_⟩,fun _ => hc⟩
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
    {i : Port} (dir : sign i (m%3+1+m%3/2)) {y : V} (edge : G.Adj (C m i) y)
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

end Octadecagon
end

section
open SimpleGraph Function Fin.NatCast
namespace Octadecagon
variable {V : Type} {G : SimpleGraph V}
lemma enough (a b c d : ℕ) (h : 1 ≤ a+b+c) : 3 ≤ 2*a+3*b+5*c+(d+1) := by omega
lemma ample (a b c i j k l : ℕ) (h : 1 ≤ a+b+c) (hl : 0 < l) :
    3 ≤ 2*a+3*b+5*c+16*i+14*j+10*k+l := by omega

lemma is_even (L : ℕ) (copy : cycleGraph L ⊑ G) (lo : 18 ≤ L)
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

lemma near_segments (c : Tile G) {i j : Port} {d : ℕ} (hd : d ≤ 9) (h : Near i j d) :
    Segment (Set.range c) (c i) (c j) (d+1) ∧
      (0 < d → Segment (Set.range c) (c i) (c j) (19-d)) := by
  have h' : ((18-d : ℕ) : Fin 18) = -(d : Fin 18) := by
    exact (by decide : ∀ t : Fin 10, ((18-t.val : ℕ) : Fin 18) = -(t.val : Fin 18)) ⟨d,by omega⟩
  rcases h with rfl|rfl
  · refine ⟨forward spec c i d (by omega),fun pos => ?_⟩
    rw [show 19-d = 18-d+1 by omega]
    simpa only [h',sub_neg_eq_add] using backward spec c i (18-d) (by omega)
  · refine ⟨backward spec c i d (by omega),fun pos => ?_⟩
    rw [show 19-d = 18-d+1 by omega]
    simpa only [h',sub_eq_add_neg] using forward spec c i (18-d) (by omega)

set_option maxHeartbeats 1000000 in
lemma profile {C : ℕ → Tile G} {I : ℕ → Port} {s n : ℕ}
    (T : Prefix C I (s+n)) {u : V} (back : u ∈ Set.range (C s))
    (e : G.Adj (C (s+n) (I (s+n))) u)
    (g : ∀ t, 3 ≤ t → t < 18 → ¬ cycleGraph t ⊑ G)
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
  let L := 2*a+3*b+5*c+(d+1)
  have size := enough a b c d (total.symm ▸ hn)
  have copy : cycleGraph L ⊑ G := ⟨(finishSegment spec path size e).choose⟩
  have lo : 18 ≤ L := le_of_not_gt fun h => g L size h copy
  have ev := is_even L copy lo odd
  by_cases bad : (a=1 ∧ b=1 ∧ c=1 ∧ d=9)
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := bad
    exact ⟨s,z,by omega,rfl,dz⟩
  obtain ⟨i,j,k,l,E,hi,hj,hk,hl,he,len⟩ := select_length a b c d hd bal.1 bal.2.1 bal.2.2.1
    bal.2.2.2.1 bal.2.2.2.2.1 bal.2.2.2.2.2 bad lo ev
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
    {i : Port} (dir : sign i (m%3+1+m%3/2)) (e : G.Adj (C m i) u)
    (g : ∀ t, 3 ≤ t → t < 18 → ¬ cycleGraph t ⊑ G)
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
  obtain ⟨a,j,eq,hu,hj⟩ := h
  exact ⟨a,j,eq,hu,by simpa [J,show a≠s+n by omega] using hj⟩
end Segments
end Octadecagon
end

section
open SimpleGraph Function Fin.NatCast
namespace Octadecagon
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
    {r : ℕ} (hr : r ≤ 4) {a b : Port}
    (e : G.Adj (C (r : Fin 18)) (B a)) (f : G.Adj (C (-(r : Fin 18))) (B b))
    {d : ℕ} (hd : d ≤ 9) (h : Near a b d) (lo : 0 < r)
    (len : 2*r+d ≤ 15) (g : ∀ t, 3 ≤ t → t < 18 → ¬ cycleGraph t ⊑ G) : False := by
  have u := forward spec C (-(r : Fin 18)) (2*r) (by omega)
  rw [two_mul, Nat.cast_add, ← add_assoc, neg_add_cancel, zero_add] at u
  have v := (near_segments spec B hd h).1
  have p := joinSegments spec u v sep e
  exact g _ (by omega) (by omega) ⟨(finishSegment spec p (by omega) f.symm).choose⟩

lemma obstruction {C : ℕ → Tile G} {I : ℕ → Port}
    (T : Prefix C I m) {u v : V}
    (e : G.Adj (C m ((m%3+1+m%3/2 : ℕ) : Fin 18)) u)
    (f : G.Adj (C m (-((m%3+1+m%3/2 : ℕ) : Fin 18))) v)
    (g : ∀ t, 3 ≤ t → t < 18 → ¬ cycleGraph t ⊑ G)
    (h : hit C I m u) (k : hit C I m v) :
    False := by
  obtain ⟨s,i,hs,rfl,hi⟩ := h
  obtain ⟨t,j,ht,rfl,hj⟩ := k
  have eq : s=t := by omega
  subst t
  have ij : i=j := by
    have a : ∀ x y z : Fin 18, (x+9=z ∨ x-9=z) → (y+9=z ∨ y-9=z) → x=y := by decide
    exact a i j (I s) hi hj
  exact one_target spec (T.sep s m (by omega) le_rfl).symm (by omega) e f
    (d:=0) (by decide) (Or.inl (by simp [ij])) (by omega) (by omega) g

lemma solve [Fintype V] [DecidableRel G.Adj] (x : V)
    (deg : ∀ x, 3 ≤ G.degree x)
    {F : Set (Tile G)} (cover : ∀ y, ∃ D ∈ F, D 0 = y)
    (apart : ∀ A ∈ F, ∀ B ∈ F, ∀ y, y ∈ Set.range A → y ∈ Set.range B →
      Set.range A = Set.range B)
    (g : ∀ t, 3 ≤ t → t < 18 → ¬ cycleGraph t ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_contra no
  obtain ⟨D,hD,_⟩ := cover x
  obtain ⟨m,C,I,T,tiles,last⟩ := maximal F D hD
  have short (j : ℕ) (hj : 3 ≤ j) (hu : j ≤ 17) (_ : j ≠ 18) : ¬ cycleGraph j ⊑ G :=
    g j hj (by omega)
  have exit (i : Port) (dir : sign i (m%3+1+m%3/2)) :
      ∃ z, G.Adj (C m i) z ∧ hit C I m z := by
    obtain ⟨z,e,out⟩ := leave spec (C m) deg short i
    obtain ⟨s,lt,h⟩ := return_to cover apart T tiles last dir e out
    exact ⟨z,e,hit_of_return spec T lt h dir e g odd no⟩
  obtain ⟨u,e,h⟩ := exit _ (Or.inl rfl)
  obtain ⟨v,f,k⟩ := exit _ (Or.inr rfl)
  exact obstruction spec T e f g h k
end Segments

/-- It is enough to choose a disjoint spanning family. Other 18-cycles are unrestricted.
The graph need not be vertex-transitive or cubic. -/
theorem tiled [Fintype V] [DecidableRel G.Adj] (x : V)
    (deg : ∀ x, 3 ≤ G.degree x)
    (cover : ∃ F : Set ((cycleGraph 18).Copy G), (∀ y, ∃ D ∈ F, D 0 = y) ∧
      ∀ A ∈ F, ∀ B ∈ F, ∀ y, y ∈ Set.range A → y ∈ Set.range B →
        Set.range A = Set.range B)
    (g : ∀ t, 3 ≤ t → t < 18 → ¬ cycleGraph t ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨F,c,h⟩ := cover
  apply solve (Segment := fun S x y n =>
    0 < n ∧ ∃ f : ℕ → V, f 0 = x ∧ f (n-1) = y ∧
      (∀ i, i < n → f i ∈ S) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j) ∧
      ∀ i, i+1 < n → G.Adj (f i) (f (i+1))) _ x deg c h g odd
  exact fun _ _ _ _ => Iff.rfl

end Octadecagon
end
/-
# Girth 18 with exactly one face on every turn

By @janusnode, Erdős 64, round 11. In a finite cubic graph without odd
cycles, if each two-edge path lies on exactly one 18-cycle and the girth
is 18, then there is a 64-cycle. No transitivity is used in this part.

Around a central 18-cycle choose the other face on each of the edges at
positions 0, 1, 3. The first two share an exterior edge. The last meets
neither, since a contact would give a short circuit contradicting girth,
parity or uniqueness. Removing the four shared edges leaves a perimeter
of length 4·18−2·4 = 64. The exact-overlap lemma is independent of turn
uniqueness and of parity.
-/

section
/-
# Eighteen geometry, incidence and transport

Adapted for 18-cycles by @janusnode from the dodecagon code by @longvvy.
Source: https://github.com/lefttosolve2/open-math-agents/pull/272625
Original head 0895210aa5ccb06d2943a73f623c0ea1ba27fa75. Apache 2.0.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Eighteen
variable {V : Type} {G : SimpleGraph V}

abbrev Ring (V : Type) := Fin 18 → V

structure Good (G : SimpleGraph V) (c : Ring V) : Prop where
  inj : Injective c
  step : ∀ i, G.Adj (c i) (c (i+1))

def Girth (G : SimpleGraph V) := ∀ n : ℕ, 3 ≤ n → n < 18 → ¬cycleGraph n ⊑ G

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
    (hn : 0 < n) (h : n < 18) : p 0 ≠ p n := by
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
    (hd : p 1 ≠ q 1) (hm : 0 < m) (hn : 0 < n) (hl : m+n < 18) : p m ≠ q n := by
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
  simpa [Eighteen.flip, neg_add, add_comm, add_left_comm, add_assoc] using (h.step (-(i+1))).symm
lemma Good.shift {c : Ring V} (h : Good G c) : Good G (shift c) :=
  ⟨h.inj.comp (add_left_injective 1), fun i => h.step (i+1)⟩
lemma Good.rev {c : Ring V} (h : Good G c) : Good G (rev c) := by
  unfold Eighteen.rev
  simp_rw [sub_eq_neg_add]
  exact h.shift.flip
lemma Good.path {c : Ring V} (h : Good G c) (n : ℕ) :
    Path G (fun i => c (i : Fin 18)) n := by
  constructor
  · intro i _
    simpa using h.step (i : Fin 18)
  · intro i _ he
    have := h.inj he
    simp at this

variable {a b c : Ring V}

lemma Good.apart (ha : Good G a) (hb : Good G b) (hg : Girth G)
    (h0 : a 0 = b 0) (h1 : a 1 ≠ b 1) (i j : Fin 18)
    (hi : i ≠ 0) (hj : j ≠ 0) (hl : i.val+j.val < 18) : a i ≠ b j := by
  have h := Path.fork hg (ha.path i.val) (hb.path j.val) (by simpa) (by simpa)
    (by omega) (by omega) hl
  simpa using h

lemma Good.separate (ha : Good G a) (hb : Good G b) (hg : Girth G)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 ≠ b 2) (h9 : a 17 ≠ b 17)
    (i j : Fin 18) (he : a i = b j) : i = 0 ∨ i = 1 := by
  by_contra! hi
  have hj : j ≠ 0 ∧ j ≠ 1 := by
    constructor
    · rintro rfl
      exact hi.1 (ha.inj (he.trans h0.symm))
    · rintro rfl
      exact hi.2 (ha.inj (he.trans h1.symm))
  by_cases h : i.val + j.val < 20
  · have hh : ∀ i j : Fin 18, i ≠ 0 → i ≠ 1 → j ≠ 0 → j ≠ 1 → i.val+j.val < 20 →
        i-1 ≠ 0 ∧ j-1 ≠ 0 ∧ (i-1).val+(j-1).val < 18 := by decide
    obtain ⟨h3,h4,h5⟩ := hh i j hi.1 hi.2 hj.1 hj.2 h
    exact ha.shift.apart hb.shift hg h1 h2 (i-1) (j-1) h3 h4 h5 (by simpa [Eighteen.shift] using he)
  · have hh : ∀ i j : Fin 18, i ≠ 0 → j ≠ 0 → 20 ≤ i.val+j.val →
        -i ≠ 0 ∧ -j ≠ 0 ∧ (-i).val+(-j).val < 18 := by decide
    obtain ⟨h3,h4,h5⟩ := hh i j hi.1 hj.1 (by omega)
    exact ha.flip.apart hb.flip hg h0 h9 (-i) (-j) h3 h4 h5 (by simpa [Eighteen.flip] using he)

lemma shortRing {n : ℕ} [NeZero n] (hg : Girth G) (f : Fin n → V)
    (hs : ∀ i, G.Adj (f i) (f (i+1))) (ht : ∀ i, f i ≠ f (i+2))
    (hl : ∀ i j : Fin n, i ≠ j → (j-i).val < 18 ∨ (i-j).val < 18) : Injective f := by
  have aux (i j : Fin n) (hne : i ≠ j) (h : (j-i).val < 18) : f i ≠ f j := by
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

-- Oriented 18-cycles based at x, with successively one and two ports fixed.
variable (G) in
noncomputable def base (x : V) : Finset (Ring V) :=
  univ.filter fun c => Good G c ∧ c 0 = x
variable (G) in
noncomputable def side (x u : V) := (base G x).filter fun c => c 1 = u
variable (G) in
noncomputable def turn (x u v : V) := (side G x u).filter fun c => c 17 = v

variable {x y u v w : V}
lemma mb : c ∈ base G x ↔ Good G c ∧ c 0 = x := by simp [base]
lemma ms : c ∈ side G x u ↔ Good G c ∧ c 0 = x ∧ c 1 = u := by
  simp [side,mb,and_assoc]
lemma mt : c ∈ turn G x u v ↔ Good G c ∧ c 0 = x ∧ c 1 = u ∧ c 17 = v := by
  simp [turn,ms,and_assoc]


structure Setup (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop where
  hd : ∀ x, G.degree x = 3
  hg : Girth G
  odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G
  full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty
  uniq : ∀ x u v, (turn G x u v).card ≤ 1

end Eighteen
end

section
open SimpleGraph
open Fin.NatCast
namespace Eighteen

variable {V : Type} {G : SimpleGraph V}

/-- If two 18-cycles share a two-edge path and diverge at both ends, their
remaining arcs form a nonbacktracking closed 32-step walk. It is simple by
girth, since the shorter of the arcs between any two positions has at most
16 edges. -/
theorem Good.hover {c d : Ring V} (gc : Good G c) (gd : Good G d)
    (hg : Girth G) (h32 : ¬ cycleGraph 32 ⊑ G)
    (h0 : c 0 = d 0) (_h1 : c 1 = d 1) (h2 : c 2 = d 2) :
    c 3 = d 3 ∨ c 17 = d 17 := by
  by_contra! h
  apply h32
  let f : Fin 32 → V := ![c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9, c 10, c 11, c 12, c 13, c 14, c 15, c 16, c 17,
    d 0, d 17, d 16, d 15, d 14, d 13, d 12, d 11, d 10, d 9, d 8, d 7, d 6, d 5, d 4, d 3]
  have hs (i : Fin 32) : G.Adj (f i) (f (i+1)) := by
    fin_cases i
    · exact gc.step 2
    · exact gc.step 3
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
    · change G.Adj (c 17) (d 0)
      rw [← h0]
      exact gc.step 17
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
    · exact (gd.step 4).symm
    · exact (gd.step 3).symm
    · change G.Adj (d 3) (c 2)
      rw [h2]
      exact (gd.step 2).symm
  have ht (i : Fin 32) : f i ≠ f (i+2) := by
    fin_cases i
    · exact gc.inj.ne (by decide : (2 : Fin 18) ≠ 4)
    · exact gc.inj.ne (by decide : (3 : Fin 18) ≠ 5)
    · exact gc.inj.ne (by decide : (4 : Fin 18) ≠ 6)
    · exact gc.inj.ne (by decide : (5 : Fin 18) ≠ 7)
    · exact gc.inj.ne (by decide : (6 : Fin 18) ≠ 8)
    · exact gc.inj.ne (by decide : (7 : Fin 18) ≠ 9)
    · exact gc.inj.ne (by decide : (8 : Fin 18) ≠ 10)
    · exact gc.inj.ne (by decide : (9 : Fin 18) ≠ 11)
    · exact gc.inj.ne (by decide : (10 : Fin 18) ≠ 12)
    · exact gc.inj.ne (by decide : (11 : Fin 18) ≠ 13)
    · exact gc.inj.ne (by decide : (12 : Fin 18) ≠ 14)
    · exact gc.inj.ne (by decide : (13 : Fin 18) ≠ 15)
    · exact gc.inj.ne (by decide : (14 : Fin 18) ≠ 16)
    · exact gc.inj.ne (by decide : (15 : Fin 18) ≠ 17)
    · change c 16 ≠ d 0
      rw [← h0]
      exact gc.inj.ne (by decide)
    · exact h.2
    · exact gd.inj.ne (by decide : (0 : Fin 18) ≠ 16)
    · exact gd.inj.ne (by decide : (17 : Fin 18) ≠ 15)
    · exact gd.inj.ne (by decide : (16 : Fin 18) ≠ 14)
    · exact gd.inj.ne (by decide : (15 : Fin 18) ≠ 13)
    · exact gd.inj.ne (by decide : (14 : Fin 18) ≠ 12)
    · exact gd.inj.ne (by decide : (13 : Fin 18) ≠ 11)
    · exact gd.inj.ne (by decide : (12 : Fin 18) ≠ 10)
    · exact gd.inj.ne (by decide : (11 : Fin 18) ≠ 9)
    · exact gd.inj.ne (by decide : (10 : Fin 18) ≠ 8)
    · exact gd.inj.ne (by decide : (9 : Fin 18) ≠ 7)
    · exact gd.inj.ne (by decide : (8 : Fin 18) ≠ 6)
    · exact gd.inj.ne (by decide : (7 : Fin 18) ≠ 5)
    · exact gd.inj.ne (by decide : (6 : Fin 18) ≠ 4)
    · exact gd.inj.ne (by decide : (5 : Fin 18) ≠ 3)
    · change d 4 ≠ c 2
      rw [h2]
      exact gd.inj.ne (by decide)
    · exact h.1.symm
  have hi := shortRing hg f hs ht (by decide)
  exact makeCycle f hi hs

lemma goodCopy (C : (cycleGraph 18).Copy G) : Good G C :=
  ⟨C.injective,fun i => C.toHom.map_rel'
    ((by decide : ∀ i : Fin 18, (cycleGraph 18).Adj i (i+1)) i)⟩

theorem hover_of_no32 (hg : Girth G) (h32 : ¬ cycleGraph 32 ⊑ G)
    (c d : (cycleGraph 18).Copy G) (h0 : c 0 = d 0) (h1 : c 1 = d 1) (h2 : c 2 = d 2) :
    c 3 = d 3 ∨ c 17 = d 17 :=
  (goodCopy c).hover (goodCopy d) hg h32 h0 h1 h2

end Eighteen
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Eighteen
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

def rot (a : Ring V) (i : Fin 18) : Ring V := fun j => a (i+j)

lemma Good.rot {a : Ring V} (h : Good G a) (i : Fin 18) : Good G (rot a i) := by
  refine ⟨h.inj.comp (add_right_injective i), fun j => ?_⟩
  simpa [Eighteen.rot, add_assoc] using h.step (i+j)

def Good.arc {a : Ring V} (h : Good G a) (m : ℕ) (hm : m ≤ 17) (U : Set V)
    (hu : ∀ i : Fin 18, 1 ≤ i.val → i.val ≤ m → a i ∈ U) :
    Trail G (a 0) (a m) m U where
  f i := a i
  src := by simp
  dst := rfl
  step i _ := by simpa using h.step (i : Fin 18)
  inj i j _ hij hj he := by
    have ht := congrArg Fin.val (h.inj he)
    simp [Fin.val_natCast,Nat.mod_eq_of_lt (show i < 18 by omega),
      Nat.mod_eq_of_lt (show j < 18 by omega), hij.ne] at ht
  mem i hi hi' := by
    exact hu _ (by simpa [Fin.val_natCast,Nat.mod_eq_of_lt (show i < 18 by omega)])
      (by simpa [Fin.val_natCast,Nat.mod_eq_of_lt (show i < 18 by omega)])

end Eighteen
end

section
open SimpleGraph Function
open Fin.NatCast
namespace Eighteen
variable {V : Type} {G : SimpleGraph V}

def free (a : Ring V) (i : Fin 18) : Set V :=
  {x | ∃ k, k ≠ i ∧ k ≠ i+1 ∧ a k = x}

structure Link (a b : Ring V) (i j : Fin 18) : Prop where
  edge : (a i=b j ∧ a (i+1)=b (j+1)) ∨ (a i=b (j+1) ∧ a (i+1)=b j)
  sep : Disjoint (Set.range a) (free b j)
  back : Disjoint (Set.range b) (free a i)

def Apart (a b : Ring V) := Disjoint (Set.range a) (Set.range b)

structure Fan (G : SimpleGraph V) (c : Ring V) (A : Fin 18 → Ring V) : Prop where
  gc : Good G c
  ga : ∀ i, Good G (A i)
  a0 : ∀ i, A i 0=c i
  a1 : ∀ i, A i 1=c (i+1)
  a2 : ∀ i, A i 2=A (i+1) 17
  ca : ∀ i, Link c (A i) i 0
  aa : ∀ i, Link (A i) (A (i+1)) 1 17

end Eighteen
end

section
open SimpleGraph Function Finset
open Fin.NatCast
namespace Eighteen
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {i j k l : Fin 18}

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
  have aux : ∀ i : Fin 18, ¬(i+2=i ∨ i+2=i+1) := by decide
  exact aux i (h.hit (he ⟨i+2,rfl⟩))

lemma range_rot (a : Ring V) (i : Fin 18) : Set.range (rot a i) = Set.range a := by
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
    (h0 : a 0=b 0) (h1 : a 1=b 1) (h13 : a 17=b 17) : a=b :=
  card_le_one.mp (S.uniq (b 0) (b 1) (b 17))
    _ (mt.mpr ⟨ha,h0,h1,h13⟩) _ (mt.mpr ⟨hb,rfl,rfl,rfl⟩)

lemma Setup.align (S : Setup G) (ha : Good G a) (hb : Good G b)
    (h0 : a 0=b 0) (h1 : a 1=b 1) (hne : a ≠ b) : Link a b 0 0 := by
  have h13 : a 17 ≠ b 17 := fun he => hne (S.byturn ha hb h0 h1 he)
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
  have ne : ∀ x : Fin 18, x+1 ≠ x-1 := by decide
  rcases three S.hd (ha.step i) g t (show G.Adj (a i) (a (i-1)) by simpa using
    (ha.step (i-1)).symm) h₁ h₂ (hb.inj.ne (ne _)) with f|f|f
  · exact (ha.inj.ne (ne i).symm f).elim
  · exact ⟨i-1,j,S.ofEdge ha hb hne (.inr ⟨f,by simpa using e.symm⟩)⟩
  · exact ⟨i-1,j-1,S.ofEdge ha hb hne (.inl ⟨f,by simpa using e.symm⟩)⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma Link.incomparable (ab : Link a b i j) (ac : Link a c k l) (h : i ≠ k) :
    ¬Set.range b ⊆ Set.range c := by
  intro he
  have h₁ := ac.hit (he ab.lmem)
  have h₂ := ac.hit (he ab.rmem)
  exact (by decide : ∀ i k : Fin 18, i ≠ k → (i=k ∨ i=k+1) →
    (i+1=k ∨ i+1=k+1) → False) i k h h₁ h₂

lemma Setup.outside (S : Setup G) (ga : Good G a) (i : Fin 18) :
    ∃ b, Good G b ∧ b 0=a i ∧ b 1=a (i+1) ∧ Link a b i 0 := by
  let r := rot a i
  have gr := ga.rot i
  obtain ⟨z,hz,h1,h13⟩ := fourth S.hd (gr.step 0) (gr.step 17).symm (gr.inj.ne (by decide))
  obtain ⟨b,hb⟩ := S.full _ _ _ (gr.step 0) hz h1
  obtain ⟨gb,b0,b1,b13⟩ := mt.mp hb
  have l := S.align gr gb b0.symm b1.symm (by intro he;exact h13 (he ▸ b13))
  have ne : ¬Set.range a ⊆ Set.range b := by simpa [range_rot] using l.ne
  have g0 : b 0=a i := by simpa [rot] using b0
  exact ⟨b,gb,g0,b1,S.ofEdge ga gb ne (.inl ⟨g0.symm,b1.symm⟩)⟩

lemma Setup.fan (S : Setup G) (gc : Good G c) : ∃ A, Fan G c A := by
  choose A ga a0 a1 ca using S.outside gc
  have a2 (i : Fin 18) : A i 2=A (i+1) 17 := by
    have e : G.Adj (c (i+1)) (A i 2) := by rw [← a1];exact (ga i).step 1
    have f : G.Adj (c (i+1)) (A (i+1) 17) := by rw [← a0];exact ((ga _).step 17).symm
    have h (i j : Fin 18) (t : j ≠ 0) (u : j ≠ 1) (k : Fin 18) : c k ≠ A i j :=
      fun he => (ca i).symm.hit (show A i j ∈ Set.range c from ⟨k,he⟩) |>.elim t u
    rcases three S.hd (gc.step i).symm (gc.step (i+1)) e f
        (gc.inj.ne ((by decide : ∀ i : Fin 18, i ≠ i+1+1) i))
        (h i 2 (by decide) (by decide) _) (h i 2 (by decide) (by decide) _) with he|he|he
    · exact (h _ 17 (by decide) (by decide) _ he.symm).elim
    · exact (h _ 17 (by decide) (by decide) _ he.symm).elim
    · exact he.symm
  refine ⟨A,gc,ga,a0,a1,a2,ca,fun i => ?_⟩
  · exact S.ofEdge (ga _) (ga _) ((ca i).incomparable (ca (i+1))
      ((by decide : ∀ i : Fin 18, i ≠ i+1) _))
      (.inr ⟨(a1 i).trans (a0 _).symm,a2 i⟩)

end Eighteen
end

section
/-
# Two arms cannot meet too early

Adapted from the decagon fork argument by @janusnode. If a path branches
off an 18-cycle, an 18-edge return following two edges of that face
would violate turn uniqueness. An odd return of length 19 is impossible.
-/

namespace Eighteen.Extension
open SimpleGraph Function Finset
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
variable {a : Ring V}

/-- A closed nonbacktracking path of length from 18 through 19 cannot
agree with a face on its initial turn and differ on its closing edge. -/
private theorem closed (S : Setup G) (ha : Good G a) {n : ℕ} {f : ℕ → V}
    (hp : Path G f n) (he : f n=f 0) (hl : 18 ≤ n) (hu : n ≤ 19)
    (h0 : f 0=a 0) (h1 : f 1=a 1) (h2 : f 2=a 2) (hd : f (n-1)≠a 17)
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
  rcases (show n=18 ∨ n=19 by omega) with rfl|rfl
  · have hc : Good G c := ⟨hi,hs⟩
    have heq : shift c = shift a :=
      card_le_one.mp (S.uniq (a 1) (a 2) (a 0))
        _ (mt.mpr ⟨hc.shift,h1,h2,h0⟩) _ (mt.mpr ⟨ha.shift,rfl,rfl,rfl⟩)
    exact hd (congrFun heq 16)
  · exact S.odd 9 (by decide) (makeCycle _ hi hs)

private theorem distinct (S : Setup G) (ha : Good G a) {q : ℕ → V} {n m : ℕ}
    (hq : Path G q n) (h0 : q 0=a 0) (h1 : q 1≠a 1) (h13 : q 1≠a 17)
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hl : m+n ≤ 19)
    (hd : a ((m-1 : ℕ) : Fin 18) ≠ q (n-1)) : a (m : Fin 18) ≠ q n := by
  intro he
  have hp := ha.path m
  have hor : a (↑(0 : ℕ) : Fin 18) = q 0 := by simpa using h0.symm
  have hdir : a (↑(1 : ℕ) : Fin 18) ≠ q 1 := by simpa using h1.symm
  have hbig : 18 ≤ m+n := by
    by_contra! h
    exact Path.fork S.hg hp hq hor hdir (by omega) hn h he
  let f := fun k => if k ≤ m then a (k : Fin 18) else q (m+n-k)
  have left (k : ℕ) (hk : k ≤ m) : f k=a (k : Fin 18) := if_pos hk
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

theorem fork19 (S : Setup G) (ha : Good G a) {q : ℕ → V} {n m : ℕ}
    (hq : Path G q n) (h0 : q 0=a 0) (h1 : q 1≠a 1) (h13 : q 1≠a 17)
    (hm : 3 ≤ m) (hn : 2 ≤ n) (hl : m+n ≤ 19) : a (m : Fin 18) ≠ q n := by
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

end Eighteen.Extension
end

section
/-
# Spacing of the exterior 18-cycles

With exactly one face on each turn, every extra contact between two
faces would produce a very short circuit. For spokes separated by one
or two central edges, reaching the same off-center edge takes at most
eight steps on one spoke and nine on the other. The short return either
violates girth, turns out to be odd, or repeats a turn of an 18-cycle.
-/
open SimpleGraph Function Finset
open Fin.NatCast
namespace Eighteen
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {d : ℕ}

/-- Follow d central edges, then an arbitrary initial arc of the last spoke. -/
lemma connector (gc : Good G c) (gb : Good G b) (hd : 1 ≤ d)
    (hb : b 0=c (d : Fin 18)) (off : c ((d-1 : ℕ) : Fin 18) ∉ Set.range b)
    (n : ℕ) :
    ∃ q : ℕ → V, Path G q (d+n) ∧ q 0=c 0 ∧ q 1=c 1 ∧ q (d+n)=b (n : Fin 18) := by
  let q : ℕ → V := fun t => if t ≤ d then c t else b (t-d : ℕ)
  have left (t : ℕ) (ht : t ≤ d) : q t = c t := if_pos ht
  have right (t : ℕ) (ht : d ≤ t) : q t = b (t-d : ℕ) := by
    rcases ht.eq_or_lt with rfl|h
    · simp [q,hb]
    · exact if_neg (not_le.mpr h)
  refine ⟨q,⟨?_,?_⟩,by simp [q],by simp [q,hd],by rw [right _ (by omega),Nat.add_sub_cancel_left]⟩
  · intro t ht
    by_cases h : t < d
    · rw [left _ h.le,left _ h]
      exact (gc.path d).step _ h
    rw [right _ (by omega),right _ (by omega),show t+1-d=t-d+1 by omega]
    exact (gb.path n).step _ (by omega)
  · intro t ht
    by_cases h : t+2 ≤ d
    · rw [left _ (by omega),left _ h]
      exact (gc.path d).nb _ (by omega)
    by_cases h' : d ≤ t
    · rw [right _ h',right _ (by omega),show t+2-d=t-d+2 by omega]
      exact (gb.path n).nb _ (by omega)
    rw [left _ (by omega),right _ (by omega),show t=d-1 by omega]
    exact fun e => off ⟨_,e.symm⟩

/-- Travel to a point in at most nine steps, or eight for any point
other than the antipode. -/
lemma Good.turnTo (ga : Good G a) (i : Fin 18) :
    ∃ u : Ring V, ∃ m : ℕ, Good G u ∧ Set.range u = Set.range a ∧ u 0=a 0 ∧
      u (m : Fin 18) = a i ∧ m ≤ 9 ∧ (i ≠ 9 → m ≤ 8) := by
  by_cases h : i.val ≤ 9
  · exact ⟨a,i.val,ga,rfl,rfl,by simp,h,fun ne => by omega⟩
  refine ⟨Eighteen.flip a,(-i).val,ga.flip,?_,by simp [Eighteen.flip],by simp [Eighteen.flip],?_⟩
  · ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨-j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨-j,by simp [Eighteen.flip]⟩
  · exact (by decide : ∀ t : Fin 18, ¬ t.val ≤ 9 →
      (-t).val ≤ 9 ∧ (t ≠ 9 → (-t).val ≤ 8)) i h

variable [Fintype V] [DecidableRel G.Adj]

lemma Setup.no_bridge (S : Setup G) (gc : Good G c) (ga : Good G a) (gb : Good G b)
    (hd : 1 ≤ d) (hu : d ≤ 2) (ha : a 0=c 0) (hb : b 0=c (d : Fin 18))
    (offA : c 1 ∉ Set.range a) (offB : c ((d-1 : ℕ) : Fin 18) ∉ Set.range b)
    {m n : ℕ} (hm : m ≤ 8) (hn : n ≤ 9) :
    a (m : Fin 18) ≠ b (n : Fin 18) := by
  obtain ⟨q,hq,q0,q1,qe⟩ := connector gc gb hd hb offB n
  rw [← qe]
  have start := q0.trans ha.symm
  have diff (j : Fin 18) : q 1 ≠ a j := fun e => offA ⟨j,e.symm.trans q1⟩
  by_cases m0 : m=0
  · rw [m0,Nat.cast_zero,← start]
    exact hq.ne S.hg (by omega) (by omega)
  by_cases small : m+(d+n) < 18
  · exact Path.fork S.hg (ga.path m) hq (by simpa using start.symm)
      (by simpa using (diff 1).symm) (by omega) (by omega) small
  exact Extension.fork19 S ga hq start (diff 1) (diff 17) (by omega) (by omega) (by omega)

lemma Setup.separated (S : Setup G) (gc : Good G c) (ga : Good G a) (gb : Good G b)
    (hd : 1 ≤ d) (hu : d ≤ 2) (ha : a 0=c 0) (hb : b 0=c (d : Fin 18))
    (offA : c 1 ∉ Set.range a) (offB : c ((d-1 : ℕ) : Fin 18) ∉ Set.range b)
    (ne : ¬ Set.range a ⊆ Set.range b) : Apart a b := by
  by_contra h
  obtain ⟨i,j,e⟩ := S.contact ga gb ne h
  obtain ⟨t,nt,s,he⟩ : ∃ t : Fin 18, t ≠ 9 ∧ a t ∈ Set.range b := by
    by_cases t : i=9
    · subst i
      exact ⟨9+1,by decide,e.rmem⟩
    exact ⟨i,t,e.lmem⟩
  obtain ⟨u,m,gu,ru,u0,um,_,hm⟩ := ga.turnTo t
  obtain ⟨v,n,gv,rv,v0,vn,hn,_⟩ := gb.turnTo s
  exact S.no_bridge gc gu gv hd hu (u0.trans ha) (v0.trans hb)
    (by rwa [ru]) (by rwa [rv]) (hm nt) hn (um.trans (he.symm.trans vn.symm))

variable {A : Fin 18 → Ring V}

/-- The spoke at central edge 3 is disjoint from both spokes at edges 0 and 1. -/
lemma Fan.third (F : Fan G c A) (S : Setup G) (i : Fin 18) (hi : i=0 ∨ i=1) :
    Apart (A i) (A 3) := by
  let d := 2-i.val
  have h1 : 1 ≤ d := by rcases hi with rfl|rfl <;> decide
  have h2 : d ≤ 2 := by unfold d; omega
  have diff : i ≠ 3 := by rcases hi with rfl|rfl <;> decide
  have natural : i+1+(d : Fin 18)=3 := by rcases hi with rfl|rfl <;> decide
  have next : i+1+((d-1 : ℕ) : Fin 18)=2 := by rcases hi with rfl|rfl <;> decide
  have start : rot (A i) 1 0 = rot c (i+1) 0 := by simp [rot,F.a1]
  have stop : A 3 0 = rot c (i+1) (d : Fin 18) := by simp [rot,F.a0,natural]
  have ne : ¬ Set.range (rot (A i) 1) ⊆ Set.range (A 3) := by
    rw [range_rot]
    exact (F.ca i).incomparable (F.ca 3) diff
  have offA : rot c (i+1) 1 ∉ Set.range (rot (A i) 1) := by
    rw [range_rot]
    intro e
    exact (by decide : ∀ i : Fin 18, ¬(i+1+1=i ∨ i+1+1=i+1)) i
      ((F.ca i).hit (k:=i+1+1) e)
  have offB : rot c (i+1) ((d-1 : ℕ) : Fin 18) ∉ Set.range (A 3) := by
    unfold rot
    rw [next]
    intro e
    exact (by decide : ¬ ((2:Fin 18)=3 ∨ (2:Fin 18)=3+1)) ((F.ca 3).hit e)
  simpa [Apart,range_rot] using S.separated (F.gc.rot (i+1)) ((F.ga i).rot 1)
    (F.ga 3) h1 h2 start stop offA offB ne

end Eighteen
end

section
/-
# Boundary of four 18-cycles

Take two adjacent exterior faces and one more, one edge away. Four
shared edges disappear. The resulting simple perimeter has length 64.
-/
open SimpleGraph Function
open Fin.NatCast
namespace Eighteen
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V} {x y : V}
variable {i j : Fin 18} {U W : Set (Fin 18)}

lemma Link.disj (h : Link a b i j) (hi : i ∉ U) (hj : i+1 ∉ U) :
    Disjoint (a '' U) (b '' W) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨k,hk,rfl⟩ ⟨l,_,hl⟩
  rcases h.hit ⟨_,hl⟩ with rfl|rfl
  · exact hi hk
  · exact hj hk

lemma Apart.disj (h : Apart a b) : Disjoint (a '' U) (b '' W) :=
  Disjoint.mono (Set.image_subset_range _ _) (Set.image_subset_range _ _) h

lemma Good.backward (ga : Good G a) (i : Fin 18) (m : ℕ) (hu : m ≤ 17)
    (U : Set (Fin 18)) (ok : ∀ k : Fin 18, 1 ≤ k.val → k.val ≤ m → i-k ∈ U)
    (src : a i=x) (dst : a (i-m)=y) :
    Nonempty (Trail G x y m (a '' U)) := by
  subst x y
  have h : ∀ k : Fin 18, 1 ≤ k.val → k.val ≤ m → Eighteen.flip (Eighteen.rot a i) k ∈ a '' U :=
    fun k h t => ⟨i-k,ok k h t,by simp [Eighteen.flip,Eighteen.rot,sub_eq_add_neg]⟩
  simpa only [Eighteen.flip,Eighteen.rot,neg_zero,add_zero,sub_eq_add_neg] using
    (show Nonempty (Trail G _ _ m (a '' U)) from ⟨(ga.rot i).flip.arc m hu (a '' U) h⟩)

lemma Good.forward (ga : Good G a) (i : Fin 18) (m : ℕ) (hu : m ≤ 17)
    (U : Set (Fin 18)) (ok : ∀ k : Fin 18, 1 ≤ k.val → k.val ≤ m → i+k ∈ U)
    (src : a i=x) (dst : a (i+m)=y) :
    Nonempty (Trail G x y m (a '' U)) := by
  subst x y
  have h : ∀ k : Fin 18, 1 ≤ k.val → k.val ≤ m → Eighteen.rot a i k ∈ a '' U :=
    fun k h t => ⟨i+k,ok k h t,rfl⟩
  simpa only [Eighteen.rot,add_zero] using
    (show Nonempty (Trail G _ _ m (a '' U)) from ⟨(ga.rot i).arc m hu (a '' U) h⟩)

namespace Boundary
def first : Set (Fin 18) := {k | 2 ≤ k.val}
def second : Set (Fin 18) := {k | k ≠ 0 ∧ k ≠ 17}
def bridge : Set (Fin 18) := {k | k = 3}
def third : Set (Fin 18) := {k | k ≠ 0}
def last : Set (Fin 18) := {k | k=0 ∨ 5 ≤ k.val}

lemma perimeter {A : Fin 18 → Ring V} (F : Fan G c A)
    (z : Apart (A 0) (A 3)) (w : Apart (A 1) (A 3)) :
    cycleGraph 64 ⊑ G := by
  obtain ⟨a⟩ := (F.ga 0).backward 0 16 (by decide) first
    (by unfold first;decide) (F.a0 0) (show A 0 (0-(16:ℕ))=A 1 17 from F.a2 0)
  obtain ⟨b⟩ := (F.ga 1).backward 17 16 (by decide) second
    (by unfold second;decide) rfl (show A 1 (17-(16:ℕ))=c 2 from F.a1 1)
  obtain ⟨d⟩ := F.gc.forward 2 1 (by decide) bridge
    (by unfold bridge;decide) rfl (show c (2+(1:ℕ))=c 3 from rfl)
  obtain ⟨e⟩ := (F.ga 3).backward 0 17 (by decide) third
    (by unfold third;decide) (F.a0 3) (show A 3 (0-(17:ℕ))=c 4 from F.a1 3)
  obtain ⟨f⟩ := F.gc.forward 4 14 (by decide) last
    (by unfold last;decide) rfl (show c (4+(14:ℕ))=c 0 from rfl)
  have ab : Disjoint (A 0 '' first) (A 1 '' second) :=
    ((F.aa 0).symm.disj (by unfold second;decide) (by unfold second;decide)).symm
  have abc := (a.join b ab).join d (Set.disjoint_union_left.mpr
    ⟨((F.ca 0).disj (by unfold bridge;decide) (by unfold bridge;decide)).symm,
     ((F.ca 1).disj (by unfold bridge;decide) (by unfold bridge;decide)).symm⟩)
  have de : Disjoint (c '' bridge) (A 3 '' third) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨k,hk,rfl⟩ ⟨l,hl,e⟩
    change k=3 at hk
    subst k
    exact hl ((F.ga 3).inj (e.trans (F.a0 3).symm))
  have abcd := abc.join e (Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_left.mpr ⟨z.disj,w.disj⟩,de⟩)
  have df : Disjoint (c '' bridge) (c '' last) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨k,hk,rfl⟩ ⟨l,hl,e⟩
    change k=3 at hk
    exact (by unfold last;decide : (3 : Fin 18) ∉ last)
      (((F.gc.inj e).trans hk) ▸ hl)
  have all := abcd.join f (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_left.mpr
      ⟨(F.ca 0).symm.disj (by unfold first;decide) (by unfold first;decide),
       ((F.ca 1).disj (by unfold last;decide) (by unfold last;decide)).symm⟩,df⟩,
       ((F.ca 3).disj (by unfold last;decide) (by unfold last;decide)).symm⟩)
  exact all.copy (by decide)
end Boundary

variable [Fintype V] [DecidableRel G.Adj]

theorem Setup.sixtyFour (S : Setup G) (gc : Good G c) : cycleGraph 64 ⊑ G := by
  obtain ⟨A,F⟩ := S.fan gc
  exact Boundary.perimeter F (F.third S 0 (.inl rfl)) (F.third S 1 (.inr rfl))

theorem dyadic (hd : ∀ v, G.degree v=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty)
    (uniq : ∀ x u v, (turn G x u v).card ≤ 1) (C : (cycleGraph 18).Copy G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  have S : Setup G := ⟨hd,hg,odd,full,uniq⟩
  exact ⟨6,by decide,S.sixtyFour (goodCopy C)⟩

end Eighteen
end

section
/-
# A missing turn determines an invariant perfect matching

In a cubic vertex-transitive graph with an 18-cycle on every edge, an
uncovered two-edge path determines a distinguished edge at every vertex.
These edges form a perfect matching. Every 18-cycle alternates between
matching edges and the two remaining neighbors.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Eighteen
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {x y u v w : V}

def atIndex (c : Ring V) (i : Fin 18) : Ring V := fun j => c (j+i)

lemma Good.atIndex (h : Good G c) (i : Fin 18) : Good G (Eighteen.atIndex c i) :=
  ⟨h.inj.comp (add_left_injective i), fun j => by
    simpa only [Eighteen.atIndex, add_right_comm j 1 i] using h.step (j+i)⟩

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
      have adj : G.Adj x (c 17) := by rw [← h0]; exact (hc.step 17).symm
      rcases three hd h.e h.f h.g adj h.ne1 h.ne2 h.ne3 with hy|hu|hv
      · exact (hc.inj.ne (by decide : (17 : Fin 18) ≠ 1) (hy.trans h1.symm)).elim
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
    (h0 : c 0 = x) : c 1 = y ∨ c 17 = y := by
  by_contra! hn
  have hs : Star G x y (c 1) (c 17) :=
    ⟨h.1, by rw [← h0]; exact hc.step 0, by rw [← h0]; exact (hc.step 17).symm,
      hn.1.symm,hn.2.symm,hc.inj.ne (by decide)⟩
  have he := h.miss S hs
  have hp := card_pos.mpr (show (turn G x (c 1) (c 17)).Nonempty from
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
    Forced G (c 0) (c 1) ∨ Forced G (c 0) (c 17) := by
  obtain ⟨w,hw⟩ := S.exists_forced (c 0)
  rcases hw.contains S hc rfl with h1|h9
  · exact Or.inl (h1.symm ▸ hw)
  · exact Or.inr (h9.symm ▸ hw)

lemma Setup.not_next (S : Setup G) (hc : Good G c) (h : Forced G (c 0) (c 1)) :
    ¬ Forced G (c 1) (c 2) := fun hh =>
  hc.inj.ne (by decide : (0 : Fin 18) ≠ 2) ((h.symm S).unique S hh)

lemma Setup.next (S : Setup G) (hc : Good G c) (h : ¬ Forced G (c 0) (c 1)) :
    Forced G (c 1) (c 2) := by
  rcases S.either hc.shift with hh|hh
  · exact hh
  · exact (h (hh.symm S)).elim

lemma Setup.two (S : Setup G) (hc : Good G c) (h : Forced G (c 0) (c 1)) :
    Forced G (c 2) (c 3) := S.next hc.shift (S.not_next hc h)

lemma Setup.alternating (S : Setup G) (hc : Good G c) (h : Forced G (c 0) (c 1)) :
    ∀ i : Fin 18, Forced G (c i) (c (i+1)) ↔ i.val % 2 = 0 := by
  have h2 := S.two hc h
  have h4 : Forced G (c 4) (c 5) := S.two (hc.atIndex 2) h2
  have h6 : Forced G (c 6) (c 7) := S.two (hc.atIndex 4) h4
  have h8 : Forced G (c 8) (c 9) := S.two (hc.atIndex 6) h6
  have h10 : Forced G (c 10) (c 11) := S.two (hc.atIndex 8) h8
  have h12 : Forced G (c 12) (c 13) := S.two (hc.atIndex 10) h10
  have h14 : Forced G (c 14) (c 15) := S.two (hc.atIndex 12) h12
  have h16 : Forced G (c 16) (c 17) := S.two (hc.atIndex 14) h14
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
  · exact iff_of_true h14 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 14) h14) (by decide)
  · exact iff_of_true h16 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 16) h16) (by decide)

end Missing
end Eighteen
end

section
/- Adapted from the girth-twelve propagation theorem by @janusnode, round 11. -/
open SimpleGraph Finset
open Fin.NatCast
namespace Eighteen.Closure
variable {V : Type} {G : SimpleGraph V}

/-- The edges incident to a vertex on an 18-cycle are used in both
directions. Here the directions are based at the given vertex. -/
lemma along [Fintype V] (C : (cycleGraph 18).Copy G) (i : Fin 18) :
    (side G (C i) (C (i + 1))).Nonempty ∧
    (side G (C i) (C (i + 17))).Nonempty := by
  let a := fun j : Fin 18 => C (j + i)
  have ha : Good G a := by
    refine ⟨C.injective.comp (add_left_injective i), fun j => ?_⟩
    simpa only [a, add_right_comm j 1 i] using (goodCopy C).step (j + i)
  constructor
  · exact ⟨a, ms.mpr ⟨ha, by simp [a], by simp [a, add_comm]⟩⟩
  · refine ⟨Eighteen.flip a, ms.mpr ⟨ha.flip, ?_, ?_⟩⟩
    · simp [Eighteen.flip, a]
    · change C (17 + i) = C (i + 17)
      rw [add_comm]

variable [Fintype V] [DecidableRel G.Adj]

/-- At a vertex with an unused edge, any used edge must stay on
the specified 18-cycle. -/
lemma stay (hd : ∀ v, G.degree v = 3)
    (miss : ∀ x, ∃ y, G.Adj x y ∧ ¬ (side G x y).Nonempty)
    (C : (cycleGraph 18).Copy G) {x z : V} (hx : x ∈ Set.range C)
    (hz : G.Adj x z) (used : (side G x z).Nonempty) : z ∈ Set.range C := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨y,hy,hny⟩ := miss (C i)
  obtain ⟨hp,hm⟩ := along C i
  have ep := (goodCopy C).step i
  have em : G.Adj (C i) (C (i+17)) := by
    have e := (goodCopy C).step (i+17)
    rw [show i+17+1 = i from (by decide : ∀ j : Fin 18, j+17+1=j) i] at e
    exact e.symm
  have hdiff : C (i+1) ≠ C (i+17) :=
    C.injective.ne ((by decide : ∀ j : Fin 18, j+1 ≠ j+17) i)
  have hpy : C (i+1) ≠ y := fun e => hny (e ▸ hp)
  have hmy : C (i+17) ≠ y := fun e => hny (e ▸ hm)
  rcases three hd ep em hy hz hdiff hpy hmy with h|h|h
  · exact ⟨_,h.symm⟩
  · exact ⟨_,h.symm⟩
  · exact (hny (h ▸ used)).elim

/-- Once an 18-cycle touches a second one, it cannot leave it. -/
lemma propagate (hd : ∀ v, G.degree v = 3)
    (miss : ∀ x, ∃ y, G.Adj x y ∧ ¬ (side G x y).Nonempty)
    (C D : (cycleGraph 18).Copy G) (v : V)
    (hv : v ∈ Set.range C) (hw : v ∈ Set.range D) :
    Set.range C ⊆ Set.range D := by
  obtain ⟨i,rfl⟩ := hv
  have travel (n : ℕ) : C (i + (n : Fin 18)) ∈ Set.range D := by
    induction n with
    | zero => simpa using hw
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact stay hd miss D ih ((goodCopy C).step _) (along C _).1
  rintro _ ⟨j,rfl⟩
  simpa using travel (j-i).val

/-- A missed directed edge propagates by symmetry, forcing a partition
by 18-cycle supports. This step needs neither a girth nor a parity bound. -/
lemma unique_of_missed (hd : ∀ v, G.degree v = 3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (h : ¬ ∀ x y, G.Adj x y → (side G x y).Nonempty) : ∀ (C D : (cycleGraph 18).Copy G) (v : V),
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


/-- A missed edge makes every girth cycle part of a spanning family. -/
theorem missed (hd : ∀ x, G.degree x=3) (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hg : Girth G) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (C : (cycleGraph 18).Copy G)
    (h : ¬ ∀ x y, G.Adj x y → (side G x y).Nonempty) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  have cover (v : V) : ∃ D : (cycleGraph 18).Copy G, D 0 = v := by
    obtain ⟨g,hg⟩ := ht (C 0) v
    exact ⟨g.toCopy.comp C,hg⟩
  refine Octadecagon.tiled (C 0) (fun v => (hd v).ge) ⟨Set.univ,?_,?_⟩ hg odd
  · intro v
    obtain ⟨D,hD⟩ := cover v
    exact ⟨D,Set.mem_univ _,hD⟩
  · exact fun A _ B _ => unique_of_missed hd ht h A B

end Eighteen.Closure
end

section
/-
# A selected family of 18-cycles covering all turns exactly once

It is enough to have a subfamily with unique turns, provided a shared
path of six edges determines any 18-cycle. The short obstruction circuit
in the spacing lemma automatically shares six edges with a spoke.
-/
open SimpleGraph Function Finset
open Fin.NatCast
namespace Eighteen
variable {V : Type} {G : SimpleGraph V} {P : Ring V → Prop}
variable {a b c : Ring V} {i j : Fin 18} [Fintype V] [DecidableRel G.Adj]

structure Choice (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (P : Ring V → Prop) : Prop where
  hd : ∀ v, G.degree v=3
  hg : Girth G
  odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G
  hr : ∀ c, P c → ∀ i, P (rot c i)
  hf : ∀ c, P c → P (flip c)
  full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v →
      ∃ c, Good G c ∧ P c ∧ c 0=x ∧ c 1=u ∧ c 17=v
  uniq : ∀ a b : Ring V, Good G a → Good G b → P a → P b → a 0=b 0 → a 1=b 1 → a 17=b 17 → a=b
  thin : ∀ a b : Ring V, Good G a → Good G b → (∀ i : Fin 18, i.val ≤ 6 → a i=b i) → a=b

lemma Choice.r (S : Choice G P) (pa : P a) : P (rev a) := by
  have h : rev a = flip (rot a 1) := by
    ext i
    simp [rev,flip,rot,sub_eq_add_neg]
  rw [h]
  exact S.hf _ (S.hr a pa 1)

lemma Choice.align (S : Choice G P) (ha : Good G a) (hb : Good G b) (pa : P a) (pb : P b)
    (h0 : a 0=b 0) (h1 : a 1=b 1) (hne : a ≠ b) : Link a b 0 0 := by
  have h13 : a 17 ≠ b 17 := fun he => hne (S.uniq a b ha hb pa pb h0 h1 he)
  have h2 : a 2 ≠ b 2 := by
    intro he
    have hh := S.uniq _ _ ha.rev hb.rev (S.r pa) (S.r pb) h1 h0 he
    exact h13 (congrFun hh 2)
  refine ⟨.inl ⟨h0,h1⟩,Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_⟩
  · rintro _ ⟨i,rfl⟩ ⟨j,hj,hj',e⟩
    exact (hb.separate ha S.hg h0.symm h1.symm h2.symm h13.symm j i e).elim hj hj'
  · rintro _ ⟨i,rfl⟩ ⟨j,hj,hj',e⟩
    exact (ha.separate hb S.hg h0 h1 h2 h13 j i e).elim hj hj'

lemma Choice.ofEdge (S : Choice G P) (ha : Good G a) (hb : Good G b) (pa : P a) (pb : P b)
    (hne : ¬ Set.range a ⊆ Set.range b)
    (he : (a i=b j ∧ a (i+1)=b (j+1)) ∨ (a i=b (j+1) ∧ a (i+1)=b j)) :
    Link a b i j := by
  apply Link.unrot
  rcases he with ⟨e,f⟩ | ⟨e,f⟩
  · refine S.align (ha.rot i) (hb.rot j) (S.hr _ pa i) (S.hr _ pb j) (by simpa [rot]) f (fun h => hne ?_)
    rw [← range_rot a i, h,range_rot]
  · have h := S.align (ha.rot i) (hb.rot j).rev (S.hr _ pa i) (S.r (S.hr _ pb j)) (by simpa [rot,rev]) (by simpa [rot,rev])
      (fun h => hne (by rw [← range_rot a i,h,range_rev,range_rot]))
    refine ⟨.inr ⟨by simpa [rot],by simpa [rot]⟩,Set.disjoint_left.mpr ?_,by simpa [range_rev] using h.back⟩
    rintro _ hk ⟨l,hl,hl',rfl⟩
    exact Set.disjoint_left.mp h.sep hk
      ⟨1-l,sub_ne_zero.mpr (Ne.symm hl'),fun f => hl (by simpa using f),by simp [rev]⟩

lemma Choice.contact (S : Choice G P) (ha : Good G a) (hb : Good G b) (pa : P a) (pb : P b)
    (hne : ¬ Set.range a ⊆ Set.range b) (h : ¬ Apart a b) : ∃ i j, Link a b i j := by
  unfold Apart at h
  rw [Set.not_disjoint_iff] at h
  obtain ⟨_,⟨i,rfl⟩,⟨j,e⟩⟩ := h
  have g : G.Adj (a i) (b (j+1)) := e ▸ hb.step j
  have t : G.Adj (a i) (b (j-1)) := by rw [← e];simpa using (hb.step (j-1)).symm
  by_cases h₁ : a (i+1) = b (j+1)
  · exact ⟨i,j,S.ofEdge ha hb pa pb hne (.inl ⟨e.symm,h₁⟩)⟩
  by_cases h₂ : a (i+1) = b (j-1)
  · exact ⟨i,j-1,S.ofEdge ha hb pa pb hne (.inr ⟨by simpa using e.symm,h₂⟩)⟩
  have ne : ∀ x : Fin 18, x+1 ≠ x-1 := by decide
  rcases three S.hd (ha.step i) g t (show G.Adj (a i) (a (i-1)) by simpa using
    (ha.step (i-1)).symm) h₁ h₂ (hb.inj.ne (ne _)) with f|f|f
  · exact (ha.inj.ne (ne i).symm f).elim
  · exact ⟨i-1,j,S.ofEdge ha hb pa pb hne (.inr ⟨f,by simpa using e.symm⟩)⟩
  · exact ⟨i-1,j-1,S.ofEdge ha hb pa pb hne (.inl ⟨f,by simpa using e.symm⟩)⟩

lemma Choice.outside (S : Choice G P) (ga : Good G a) (pa : P a) (i : Fin 18) :
    ∃ b, Good G b ∧ P b ∧ b 0=a i ∧ b 1=a (i+1) ∧ Link a b i 0 := by
  let r := rot a i
  have gr := ga.rot i
  obtain ⟨z,hz,h1,h13⟩ := fourth S.hd (gr.step 0) (gr.step 17).symm (gr.inj.ne (by decide))
  obtain ⟨b,gb,pb,b0,b1,b13⟩ := S.full _ _ _ (gr.step 0) hz h1
  have l := S.align gr gb (S.hr _ pa i) pb b0.symm b1.symm (by intro he;exact h13 (he ▸ b13))
  have ne : ¬Set.range a ⊆ Set.range b := by simpa [range_rot] using l.ne
  have g0 : b 0=a i := by simpa [rot] using b0
  exact ⟨b,gb,pb,g0,b1,S.ofEdge ga gb pa pb ne (.inl ⟨g0.symm,b1.symm⟩)⟩

lemma Choice.fan (S : Choice G P) (gc : Good G c) (pc : P c) : ∃ A, (∀ i, P (A i)) ∧ Fan G c A := by
  choose A ga pa a0 a1 ca using S.outside gc pc
  have a2 (i : Fin 18) : A i 2=A (i+1) 17 := by
    have e : G.Adj (c (i+1)) (A i 2) := by rw [← a1];exact (ga i).step 1
    have f : G.Adj (c (i+1)) (A (i+1) 17) := by rw [← a0];exact ((ga _).step 17).symm
    have h (i j : Fin 18) (t : j ≠ 0) (u : j ≠ 1) (k : Fin 18) : c k ≠ A i j :=
      fun he => (ca i).symm.hit (show A i j ∈ Set.range c from ⟨k,he⟩) |>.elim t u
    rcases three S.hd (gc.step i).symm (gc.step (i+1)) e f
        (gc.inj.ne ((by decide : ∀ i : Fin 18, i ≠ i+1+1) i))
        (h i 2 (by decide) (by decide) _) (h i 2 (by decide) (by decide) _) with he|he|he
    · exact (h _ 17 (by decide) (by decide) _ he.symm).elim
    · exact (h _ 17 (by decide) (by decide) _ he.symm).elim
    · exact he.symm
  refine ⟨A,pa,gc,ga,a0,a1,a2,ca,fun i => ?_⟩
  · exact S.ofEdge (ga _) (ga _) (pa _) (pa _) ((ca i).incomparable (ca (i+1))
      ((by decide : ∀ i : Fin 18, i ≠ i+1) _))
      (.inr ⟨(a1 i).trans (a0 _).symm,a2 i⟩)

end Eighteen
end

section
namespace Eighteen.Choice
open SimpleGraph Function Finset
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
variable {a : Ring V} {P : Ring V → Prop}

private theorem closed (S : Choice G P) (ha : Good G a) {n : ℕ} {f : ℕ → V}
    (hp : Path G f n) (he : f n=f 0) (hl : 18 ≤ n) (hu : n ≤ 19)
    (agree : ∀ i : ℕ, i ≤ 6 → f i=a i) (hd : f (n-1)≠a 17)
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
  rcases (show n=18 ∨ n=19 by omega) with rfl|rfl
  · have hc : Good G c := ⟨hi,hs⟩
    have heq : c = a := S.thin c a hc ha (fun i hi => by simpa [c] using agree i.val hi)
    exact hd (congrFun heq 17)
  · exact S.odd 9 (by decide) (makeCycle _ hi hs)

private theorem distinct (S : Choice G P) (ha : Good G a) {q : ℕ → V} {n m : ℕ}
    (hq : Path G q n) (h0 : q 0=a 0) (h1 : q 1≠a 1) (h13 : q 1≠a 17)
    (hm : 6 ≤ m) (hn : 1 ≤ n) (hl : m+n ≤ 19)
    (hd : a ((m-1 : ℕ) : Fin 18) ≠ q (n-1)) : a (m : Fin 18) ≠ q n := by
  intro he
  have hp := ha.path m
  have hor : a (↑(0 : ℕ) : Fin 18) = q 0 := by simpa using h0.symm
  have hdir : a (↑(1 : ℕ) : Fin 18) ≠ q 1 := by simpa using h1.symm
  have hbig : 18 ≤ m+n := by
    by_contra! h
    exact Path.fork S.hg hp hq hor hdir (by omega) hn h he
  let f := fun k => if k ≤ m then a (k : Fin 18) else q (m+n-k)
  have left (k : ℕ) (hk : k ≤ m) : f k=a (k : Fin 18) := if_pos hk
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
  · exact fun i hi => left i (by omega)
  · rw [elast]; exact h13
  · rw [elast,left 1 (by omega)]; exact h1

theorem fork19 (S : Choice G P) (ha : Good G a) {q : ℕ → V} {n m : ℕ}
    (hq : Path G q n) (h0 : q 0=a 0) (h1 : q 1≠a 1) (h13 : q 1≠a 17)
    (hm : 7 ≤ m) (hn : 2 ≤ n) (hl : m+n ≤ 19) : a (m : Fin 18) ≠ q n := by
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


variable {b c : Ring V} {d : ℕ}
lemma no_bridge (S : Choice G P) (gc : Good G c) (ga : Good G a) (gb : Good G b)
    (hd : 1 ≤ d) (hu : d ≤ 2) (ha : a 0=c 0) (hb : b 0=c (d : Fin 18))
    (offA : c 1 ∉ Set.range a) (offB : c ((d-1 : ℕ) : Fin 18) ∉ Set.range b)
    {m n : ℕ} (hm : m ≤ 8) (hn : n ≤ 9) :
    a (m : Fin 18) ≠ b (n : Fin 18) := by
  obtain ⟨q,hq,q0,q1,qe⟩ := connector gc gb hd hb offB n
  rw [← qe]
  have start := q0.trans ha.symm
  have diff (j : Fin 18) : q 1 ≠ a j := fun e => offA ⟨j,e.symm.trans q1⟩
  by_cases m0 : m=0
  · rw [m0,Nat.cast_zero,← start]
    exact hq.ne S.hg (by omega) (by omega)
  by_cases small : m+(d+n) < 18
  · exact Path.fork S.hg (ga.path m) hq (by simpa using start.symm)
      (by simpa using (diff 1).symm) (by omega) (by omega) small
  exact fork19 S ga hq start (diff 1) (diff 17) (by omega) (by omega) (by omega)

lemma separated (S : Choice G P) (gc : Good G c) (ga : Good G a) (gb : Good G b)
    (hd : 1 ≤ d) (hu : d ≤ 2) (ha : a 0=c 0) (hb : b 0=c (d : Fin 18))
    (offA : c 1 ∉ Set.range a) (offB : c ((d-1 : ℕ) : Fin 18) ∉ Set.range b)
    (pa : P a) (pb : P b) (ne : ¬ Set.range a ⊆ Set.range b) : Apart a b := by
  by_contra h
  obtain ⟨i,j,e⟩ := S.contact ga gb pa pb ne h
  obtain ⟨t,nt,s,he⟩ : ∃ t : Fin 18, t ≠ 9 ∧ a t ∈ Set.range b := by
    by_cases t : i=9
    · subst i
      exact ⟨9+1,by decide,e.rmem⟩
    exact ⟨i,t,e.lmem⟩
  obtain ⟨u,m,gu,ru,u0,um,_,hm⟩ := ga.turnTo t
  obtain ⟨v,n,gv,rv,v0,vn,hn,_⟩ := gb.turnTo s
  exact S.no_bridge gc gu gv hd hu (u0.trans ha) (v0.trans hb)
    (by rwa [ru]) (by rwa [rv]) (hm nt) hn (um.trans (he.symm.trans vn.symm))

variable {A : Fin 18 → Ring V}

/-- The spoke at central edge 3 is disjoint from both spokes at edges 0 and 1. -/
lemma third (S : Choice G P) (F : Fan G c A) (pa : ∀ k, P (A k)) (i : Fin 18) (hi : i=0 ∨ i=1) :
    Apart (A i) (A 3) := by
  let d := 2-i.val
  have h1 : 1 ≤ d := by rcases hi with rfl|rfl <;> decide
  have h2 : d ≤ 2 := by unfold d; omega
  have diff : i ≠ 3 := by rcases hi with rfl|rfl <;> decide
  have natural : i+1+(d : Fin 18)=3 := by rcases hi with rfl|rfl <;> decide
  have next : i+1+((d-1 : ℕ) : Fin 18)=2 := by rcases hi with rfl|rfl <;> decide
  have start : rot (A i) 1 0 = rot c (i+1) 0 := by simp [rot,F.a1]
  have stop : A 3 0 = rot c (i+1) (d : Fin 18) := by simp [rot,F.a0,natural]
  have ne : ¬ Set.range (rot (A i) 1) ⊆ Set.range (A 3) := by
    rw [range_rot]
    exact (F.ca i).incomparable (F.ca 3) diff
  have offA : rot c (i+1) 1 ∉ Set.range (rot (A i) 1) := by
    rw [range_rot]
    intro e
    exact (by decide : ∀ i : Fin 18, ¬(i+1+1=i ∨ i+1+1=i+1)) i
      ((F.ca i).hit (k:=i+1+1) e)
  have offB : rot c (i+1) ((d-1 : ℕ) : Fin 18) ∉ Set.range (A 3) := by
    unfold rot
    rw [next]
    intro e
    exact (by decide : ¬ ((2:Fin 18)=3 ∨ (2:Fin 18)=3+1)) ((F.ca 3).hit e)
  simpa [Apart,range_rot] using S.separated (F.gc.rot (i+1)) ((F.ga i).rot 1)
    (F.ga 3) h1 h2 start stop offA offB (S.hr _ (pa i) 1) (pa 3) ne

end Eighteen.Choice

namespace Eighteen
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem selected
    (hd : ∀ v, G.degree v=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (P : Ring V → Prop) (hr : ∀ c, P c → ∀ i, P (rot c i)) (hf : ∀ c, P c → P (flip c))
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v →
      ∃ c, Good G c ∧ P c ∧ c 0=x ∧ c 1=u ∧ c 17=v)
    (uniq : ∀ a b : Ring V, Good G a → Good G b → P a → P b → a 0=b 0 → a 1=b 1 → a 17=b 17 → a=b)
    (thin : ∀ a b : Ring V, Good G a → Good G b → (∀ i : Fin 18, i.val ≤ 6 → a i=b i) → a=b)
    (x0 : V) : cycleGraph 64 ⊑ G := by
  have S : Choice G P := ⟨hd,hg,odd,hr,hf,full,uniq,thin⟩
  obtain ⟨u,hu⟩ := (G.degree_pos_iff_exists_adj x0).mp (by rw [hd]; decide)
  obtain ⟨v,hv,hne⟩ : ∃ v, G.Adj x0 v ∧ u ≠ v := by
    by_contra! h
    have small : G.neighborFinset x0 ⊆ {u} := by
      intro v hv
      exact mem_singleton.mpr (h v ((G.mem_neighborFinset x0 v).mp hv)).symm
    have := card_le_card small
    rw [card_neighborFinset_eq_degree,hd,card_singleton] at this
    omega
  obtain ⟨c,gc,pc,_⟩ := full x0 u v hu hv hne
  obtain ⟨A,pa,F⟩ := S.fan gc pc
  exact Boundary.perimeter F (S.third F pa 0 (.inl rfl)) (S.third F pa 1 (.inr rfl))

end Eighteen
end

section
/-
# A chain of octadecagons switching on a single edge

A transition through a matching edge has an opposite when another face
uses the other two private edges. If there is a blocked transition, its
incoming edge has strictly higher multiplicity than the other exit.
Transporting a face through that other exit repeatedly then gives the
desired chain, with no assumption on the private edge multiplicities.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Eighteen.Missing.Wide
variable {V : Type} {G : SimpleGraph V} [Fintype V]

lemma incoming [DecidableRel G.Adj] {x y u : V} (S : Setup G) (hf : Forced G x y) (un : u ≠ y) :
    (turn G x y u).card = (side G x u).card := by
  rw [symmetricTurn x y u]
  suffices turn G x u y = side G x u by rw [this]
  ext a
  rw [mt,ms]
  exact ⟨fun ⟨ga,e,f,_⟩ => ⟨ga,e,f⟩,fun ⟨ga,e,f⟩ =>
    ⟨ga,e,f,(hf.contains S ga e).resolve_left (by rw [f];exact un)⟩⟩

noncomputable def exits (G : SimpleGraph V) (x y v : V) :=
  (side G x y).filter fun c => c 2 = v

lemma ex {c : Ring V} {x y v : V} : c ∈ exits G x y v ↔ Good G c ∧ c 0=x ∧ c 1=y ∧ c 2=v := by
  simp [exits,ms,and_assoc]

omit [Fintype V] in
lemma rev_invol (c : Ring V) : rev (rev c) = c := by funext i; simp [rev]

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

/-- Oriented octadecagon whose first edge is in the perfect matching. -/
structure Face (G : SimpleGraph V) [Fintype V] where
  c : Ring V
  ok : Good G c
  first : Forced G (c 0) (c 1)

def Face.car (A : Face G) := Set.range A.c

lemma Face.mem (A : Face G) (i : Fin 18) : A.c i ∈ A.car := ⟨i,rfl⟩

omit [Fintype V] in
lemma rot_range (a : Ring V) (i : Fin 18) : Set.range (atIndex a i) = Set.range a := by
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

/-- The c2–c3 port becomes the next c0–c1 port, with a new exit at c3. -/
structure Next (A B : Face G) : Prop where
  h0 : A.c 2 = B.c 0
  h1 : A.c 3 = B.c 1
  h2 : A.c 4 ≠ B.c 2

  h17 : A.c 1 ≠ B.c 17


lemma Next.only {A B : Face G} (h : Next A B) (S : Setup G)
    {x : V} (ha : x ∈ A.car) (hb : x ∈ B.car) : x = A.c 2 ∨ x = A.c 3 := by
  have hcar : x ∈ Set.range (atIndex A.c 2) := by rw [rot_range];exact ha
  obtain ⟨i,rfl⟩ := hcar
  obtain ⟨j,hj⟩ := hb
  rcases (A.ok.atIndex 2).separate B.ok S.girth h.h0 h.h1 h.h2 h.h17 i j hj.symm with h|h
  · subst i; exact Or.inl rfl
  · subst i; exact Or.inr rfl

lemma Next.only' {A B : Face G} (h : Next A B) (S : Setup G)
    {x : V} (ha : x ∈ A.car) (hb : x ∈ B.car) : x = B.c 0 ∨ x = B.c 1 := by
  rw [← h.h0,← h.h1]
  exact h.only S ha hb

lemma seed (S : Setup G) : Nonempty (Face G) := by
  obtain ⟨x,_,_,_,_,_⟩ := S.missing
  obtain ⟨y,hf⟩ := S.exists_forced x
  obtain ⟨a,ha⟩ := S.used x y hf.1
  obtain ⟨ha,h0,h1⟩ := ms.mp ha
  exact ⟨a,ha,by rw [h0,h1]; exact hf⟩

lemma blocked (S : Setup G) (A : Face G) (h : ¬ ∃ B, Next A B) :
    ∃ D : Face G, D.c 0 = A.c 2 ∧ D.c 1 = A.c 3 ∧ D.c 2 ≠ A.c 4 ∧
      (side G (D.c 1) (D.c 2)).card < (side G (A.c 2) (A.c 1)).card := by
  have hf := S.two A.ok A.first
  obtain ⟨w,hw,h2w,h4w⟩ := fourth S.cubic hf.1.symm (A.ok.step 3) (A.ok.inj.ne (by decide))
  obtain ⟨d,hd⟩ := S.used _ _ hw
  obtain ⟨hd,h0,h1⟩ := ms.mp hd
  have h9 := ((hf.symm S).contains S hd h0).resolve_left (by rw [h1]; exact h2w.symm)
  have hf' : Forced G (atIndex d 17 0) (atIndex d 17 1) := by
    change Forced G (d 17) (d 0)
    rw [h9,h0]; exact hf
  refine ⟨⟨_,hd.atIndex 17,hf'⟩,h9,h0,fun he => h4w (he.symm.trans h1),?_⟩
  change (side G (d 0) (d 1)).card < _
  rw [h0,h1,← incoming S (hf.symm S) h2w.symm,← exits_card,
    ← incoming S hf (A.ok.inj.ne (by decide : (1 : Fin 18) ≠ 3))]
  apply card_lt_card
  constructor
  · intro c hc
    obtain ⟨hc,hc0,hc1,hc2⟩ := ex.mp hc
    refine mt.mpr ⟨hc,hc0,hc1,?_⟩
    by_contra he
    exact h ⟨⟨c,hc,by rw [hc0,hc1];exact hf⟩,hc0.symm,hc1.symm,
      fun e => h4w (e.trans hc2),Ne.symm he⟩
  · intro H
    have ha : atIndex A.c 2 ∈ turn G (A.c 2) (A.c 3) (A.c 1) :=
      mt.mpr ⟨A.ok.atIndex 2,rfl,rfl,rfl⟩
    exact h4w (ex.mp (H ha)).2.2.2

lemma stream_exists (S : Setup G) : ∃ f : ℕ → Face G, ∀ i, Next (f i) (f (i+1)) := by
  by_cases hall : ∀ A : Face G, ∃ B, Next A B
  · obtain ⟨A⟩ := seed S
    choose fn hn using hall
    exact ⟨fun i => Nat.rec A (fun _ B => fn B) i,fun _ => hn _⟩
  push Not at hall
  obtain ⟨A,h⟩ := hall
  have hn : ¬ ∃ B, Next A B := fun ⟨B,hB⟩ => h B hB
  obtain ⟨D,h0,h1,h2,hl⟩ := blocked S A hn
  let P := fun B : Face G => (side G (B.c 1) (B.c 2)).card = (side G (D.c 1) (D.c 2)).card
  have go (B : {C : Face G // P C}) : ∃ E : {C : Face G // P C}, Next B.val E.val := by
    let C := B.val
    obtain ⟨g,hg⟩ := S.vt (A.c 2) (C.c 2)
    have hg' : g (A.c 3) = C.c 3 := ((S.two A.ok A.first).map S g).unique S
      (by rw [hg]; exact S.two C.ok C.first)
    have low : C.c 1 ≠ g (A.c 1) := by
      intro he
      have hp : (side G (C.c 1) (C.c 2)).card = _ := B.property
      rw [symmetricSide,he,← hg,side_map] at hp
      exact hl.ne hp.symm
    have high : C.c 4 = g (A.c 4) := by
      by_contra he
      have e0 : g.symm (C.c 2) = A.c 2 := by rw [← hg];simp
      have e1 : g.symm (C.c 3) = A.c 3 := by rw [← hg'];simp
      apply h ⟨_,(C.ok.atIndex 2).map g.symm,(S.two C.ok C.first).map S g.symm⟩
      refine ⟨e0.symm,e1.symm,?_,?_⟩
      · exact fun e => he (by simpa [atIndex] using (congrArg g e).symm)
      · exact fun e => low (by simpa [atIndex] using (congrArg g e).symm)
    have eq : A.c 1 = D.c 17 := by
      by_contra he
      exact h D ⟨h0.symm,h1.symm,h2.symm,he⟩
    let E : Face G := ⟨_,D.ok.map g,D.first.map S g⟩
    refine ⟨⟨E,side_map g _ _⟩,?_,?_,?_,?_⟩
    · exact hg.symm.trans (congrArg g h0.symm)
    · exact hg'.symm.trans (congrArg g h1.symm)
    · exact fun e => h2 (g.injective (e.symm.trans high))
    · exact fun e => low (e.trans (congrArg g eq.symm))
  choose fn hn using go
  let f := fun i => Nat.rec (motive := fun _ => {C : Face G // P C}) ⟨D,rfl⟩ (fun _ B => fn B) i
  exact ⟨fun i => (f i).val,fun i => hn (f i)⟩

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

end Eighteen.Missing.Wide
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
namespace Eighteen.Missing.Wide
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

end Eighteen.Missing.Wide
end

section
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace Eighteen.Missing.Wide
variable {V : Type} {G : SimpleGraph V} [Fintype V]

structure Tile (G : SimpleGraph V) [Fintype V] where
  face : Face G
  gap : Fin 4
  d : Fin 5
  e : Fin 5
  single : d=0 ∨ e=0
  valid : 2*gap.val + d.val + e.val ≤ 7

def Tile.width (A : Tile G) : Fin 5 := if A.d=0 then A.e else A.d

def Tile.entry (A : Tile G) (x : Bool) := A.face.c (if x then 0 else ↑(1+2*A.d.val : ℕ))
def Tile.exit (A : Tile G) (x : Bool) :=
  A.face.c ↑(2+2*A.d.val+2*A.gap.val+(if x then 1+2*A.e.val else 0) : ℕ)

def turnBit (p x : Bool) := if p then !x else x

structure Join (A B : Tile G) (p : Bool) : Prop where
  align : ∀ x, A.exit x = B.entry (turnBit p x)
  only : ∀ i : Fin 18, B.face.c i ∈ A.face.car → i.val ≤ 1+2*B.d.val

def basic (A : Face G) : Tile G := ⟨A,0,0,0,Or.inl rfl,by decide⟩

structure Circuit (G : SimpleGraph V) [Fintype V] (m : ℕ) where
  F : ℕ → Tile G
  w : Fin 5
  p : Bool
  q : Bool
  t : Bool
  pos : 1 ≤ m
  left : Join (F 0) (F 1) p
  right : Join (F m) (F (m+1)) q
  close : Join (F (m+1)) (F 0) t
  inner : ∀ i, 1 ≤ i → i < m → Join (F i) (F (i+1)) true
  gap : ∀ i, 1 ≤ i → i ≤ m → (F i).gap = 0 ∧ (F i).d=0 ∧ (F i).e=0
  first : (F 0).d=w ∧ (F 0).e=0
  last : (F (m+1)).d=0 ∧ (F (m+1)).e=w
  far : ∀ i j, i+2 ≤ j → j ≤ i+m → j ≤ m+1 →
    ∀ x, x ∈ (F i).face.car → x ∉ (F j).face.car

lemma Tile.width_zero (A : Tile G) (h : A.e=0) : A.width=A.d := by
  unfold width
  split <;> simp_all

end Eighteen.Missing.Wide
end

section
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace Eighteen.Missing.Wide
variable {V : Type} {G : SimpleGraph V} [Fintype V]

def flipAt (c : Ring V) (k : Fin 18) : Ring V := fun i => c (k-i)

omit [Fintype V] in
lemma flipAt_eq (c : Ring V) (k : Fin 18) : flipAt c k = flip (atIndex c k) := by
  funext i
  simp [flipAt,flip,atIndex,sub_eq_neg_add]

def orientAt (c : Ring V) (k : Fin 18) (r : Bool) : Ring V :=
  if r then flipAt c k else c

omit [Fintype V] in
lemma orientAt_good {c : Ring V} (hc : Good G c) (k : Fin 18) (r : Bool) :
    Good G (orientAt c k r) := by
  cases r
  · exact hc
  · simpa [orientAt,flipAt_eq] using (hc.atIndex k).flip

omit [Fintype V] in
lemma orientAt_car (c : Ring V) (k : Fin 18) (r : Bool) :
    Set.range (orientAt c k r) = Set.range c := by
  cases r
  · rfl
  · simpa [orientAt,flipAt_eq] using
      (flip_range _).trans (rot_range c k)

variable [DecidableRel G.Adj]

lemma orientAt_forced (S : Setup G) (A : Face G) (k : Fin 18) (hk : k.val%2=1) (r : Bool) :
    Forced G (orientAt A.c k r 0) (orientAt A.c k r 1) := by
  cases r
  · exact A.first
  have h := (S.alternating A.ok A.first (k-1)).mpr
    ((by decide : ∀ z : Fin 18, z.val%2=1 → (z-1).val%2=0) k hk)
  rw [sub_add_cancel] at h
  simpa [orientAt,flipAt] using h.symm S

def lengthIdx (w : Fin 5) : Fin 18 := ↑(1+2*w.val : ℕ)
def endIdx (w : Fin 5) (g : Fin 4) (x : Bool) : Fin 18 :=
  ↑(2+2*w.val+2*g.val+(if x then 1+2*(0:Fin 5).val else 0):ℕ)

private lemma findGap : ∀ (w : Fin 5) (i : Fin 18), 1+2*w.val < i.val →
    ∃ (r : Bool) (g : Fin 4), 2*g.val+w.val ≤ 7 ∧
      (orientAt id (lengthIdx w) r (endIdx w g false)=i ∨
       orientAt id (lengthIdx w) r (endIdx w g true)=i) := by decide +kernel

lemma frame (S : Setup G) (A : Face G) (w : Fin 5) {u : V} (hu : u ∈ A.car)
    (hout : ∀ i : Fin 18, i.val ≤ 1+2*w.val → A.c i ≠ u) :
    ∃ L : Tile G, L.d=w ∧ L.e=0 ∧ L.face.car=A.car ∧
      (L.exit false=u ∨ L.exit true=u) ∧
      (L.entry false=A.c 0 ∧ L.entry true=A.c (lengthIdx w) ∨
       L.entry false=A.c (lengthIdx w) ∧ L.entry true=A.c 0) ∧
      ∀ i : Fin 18, L.face.c i ∈ Set.range (fun j : {j : Fin 18 // j.val ≤ 1+2*w.val} => A.c j) →
        i.val ≤ 1+2*L.d.val := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨r,g,hg,he⟩ := findGap w i (lt_of_not_ge fun hi => hout i hi rfl)
  let B : Face G := ⟨_,orientAt_good A.ok (lengthIdx w) r,orientAt_forced S A _
    ((by decide : ∀ w, (lengthIdx w).val%2=1) w) r⟩
  let L : Tile G := ⟨B,g,w,0,Or.inr rfl,by simpa⟩
  have h (j) : B.c j = A.c (orientAt id (lengthIdx w) r j) := by cases r <;> rfl
  refine ⟨L,rfl,rfl,orientAt_car _ _ _,?_,?_,?_⟩
  · change B.c (endIdx w g false) = _ ∨ B.c (endIdx w g true) = _
    rw [h,h]
    exact he.imp (congrArg _) (congrArg _)
  · change B.c (lengthIdx w) = _ ∧ B.c 0 = _ ∨ B.c (lengthIdx w) = _ ∧ B.c 0 = _
    rw [h,h]
    cases r <;> simp [orientAt,flipAt]
  · rintro j ⟨⟨k,hk⟩,he⟩
    change A.c k=B.c j at he
    rw [h] at he
    have he' := A.ok.inj he
    subst k
    exact (by decide : ∀ w r j, (orientAt id (lengthIdx w) r j).val ≤ 1+2*w.val →
      j.val ≤ 1+2*w.val) w r j hk

lemma reverse_left (S : Setup G) (A : Tile G) (he : A.e=0) :
    ∃ B : Tile G, B.d=0 ∧ B.e=A.d ∧ B.face.car=A.face.car ∧
    (∀ x, B.exit x=A.entry x) ∧ ∀ x, B.entry x=A.exit x := by
  let k := endIdx A.d A.gap true
  have hk : k.val%2=1 := (by decide : ∀ d g, (endIdx d g true).val%2=1) _ _
  let C : Face G := ⟨_,orientAt_good A.face.ok k true,orientAt_forced S A.face k hk true⟩
  have h := A.valid
  let B : Tile G := ⟨C,A.gap,0,A.d,Or.inl rfl,by simp;omega⟩
  refine ⟨B,rfl,rfl,orientAt_car A.face.c k true,?_,?_⟩
  · intro x
    apply congrArg A.face.c
    exact (by decide : ∀ d g (x : Bool), endIdx d g true -
      ↑(2+2*(0:Fin 5).val+2*g.val+(if x then 1+2*d.val else 0) : ℕ) =
      (if x then 0 else lengthIdx d)) A.d A.gap x
  · intro x
    unfold Tile.exit
    rw [he]
    apply congrArg A.face.c
    exact (by decide : ∀ d g (x : Bool), endIdx d g true - (if x then 0 else lengthIdx 0) =
      endIdx d g x) A.d A.gap x

end Eighteen.Missing.Wide
end

section
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace Eighteen.Missing.Wide
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

lemma start_common (S : Setup G) (A B : Face G) (hne : A.car ≠ B.car)
    (hm : ∃ x, x ∈ A.car ∧ x ∈ B.car) :
    ∃ C D : Face G, C.car=A.car ∧ D.car=B.car ∧ C.c 0=D.c 0 ∧ C.c 17≠D.c 17 := by
  obtain ⟨x,hx,hx'⟩ := hm
  obtain ⟨y,hf⟩ := S.exists_forced x
  obtain ⟨C,hC,h0,_⟩ := orient S A hx hf
  obtain ⟨D,hD,h1,_⟩ := orient S B hx' hf
  have h : ∃ i : ℕ, C.c (-↑i) ≠ D.c (-↑i) := by
    by_contra! he
    have hh : C.c = D.c := by
      funext j
      simpa using he (-j).val
    apply hne
    rw [← hC,← hD]
    exact congrArg Set.range hh
  let k := Nat.find h
  have he : C.c (-↑k) ≠ D.c (-↑k) := Nat.find_spec h
  have hk : k ≠ 0 := by
    intro e
    rw [e] at he
    exact he (h0.trans h1.symm)
  let i : Fin 18 := -↑(k-1)
  have hit : i.val%2=0 := by
    have hh : C.c i=D.c i := by
      by_contra hn
      exact Nat.find_min h (m:=k-1) (by change _ < k; omega) hn
    by_contra hn
    have hi : (-↑k : Fin 18) + 1 = i := by
      unfold i
      have H : (k : Fin 18) = ↑(k-1) + (1 : Fin 18) := by
        simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun n : ℕ => (n : Fin 18)) (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
      rw [H,neg_add,add_assoc,neg_add_cancel,add_zero]
    have h2 := (by decide : ∀ i : Fin 18, (i+1).val%2 ≠ 0 → i.val%2=0)
      (-↑k) (by rwa [hi])
    have hc := ((S.alternating C.ok C.first _).mpr h2).symm S
    have hd := ((S.alternating D.ok D.first _).mpr h2).symm S
    rw [hi,hh] at hc
    rw [hi] at hd
    exact he (hc.unique S hd)
  have h0' : C.c i=D.c i := by
    by_contra hdiff
    exact Nat.find_min h (m:=k-1) (by change _ < k; omega) hdiff
  have aux (E : Face G) : Forced G (atIndex E.c i 0) (atIndex E.c i 1) := by
    simpa [atIndex,add_comm] using (S.alternating E.ok E.first i).mpr hit
  refine ⟨⟨_,C.ok.atIndex i,aux C⟩,⟨_,D.ok.atIndex i,aux D⟩,
    (rot_range _ _).trans hC,(rot_range _ _).trans hD,?_,?_⟩
  · change atIndex C.c i 0 = atIndex D.c i 0
    simpa [atIndex] using h0'
  · change atIndex C.c i 17 ≠ atIndex D.c i 17
    have hi : (17 : Fin 18)+i= -↑k := by
      unfold i
      have H : (k : Fin 18) = ↑(k-1) + (1 : Fin 18) := by
        simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun n : ℕ => (n : Fin 18)) (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
      rw [H,neg_add,show (17 : Fin 18)= -1 by decide,add_comm]
    simpa only [atIndex,hi] using he

lemma overlap (S : Setup G) (A B : Face G) (hne : A.car ≠ B.car)
    (hm : ∃ x, x ∈ A.car ∧ x ∈ B.car) :
    ∃ (C D : Face G) (w : Fin 5), C.car=A.car ∧ D.car=B.car ∧
      (∀ i : Fin 18, i.val ≤ 1+2*w.val → C.c i = D.c i) ∧
      ∀ i : Fin 18, C.c i ∈ D.car → i.val ≤ 1+2*w.val := by
  obtain ⟨C,D,hC,hD,h0,h17⟩ := start_common S A B hne hm
  have h : ∃ i : ℕ, C.c ↑i ≠ D.c ↑i := by
    refine ⟨10,?_⟩
    exact C.ok.flip.apart D.ok.flip S.girth h0 h17 8 8 (by decide) (by decide) (by decide)
  let k := Nat.find h
  have he : C.c ↑k ≠ D.c ↑k := Nat.find_spec h
  have hk : 0 < k := by
    by_contra! hn
    rw [show k=0 by omega] at he
    exact he h0
  have hl : k ≤ 10 := Nat.find_min' h
    (C.ok.flip.apart D.ok.flip S.girth h0 h17 8 8 (by decide) (by decide) (by decide))
  let j : Fin 18 := ⟨k-1,by omega⟩
  have hit (i : Fin 18) (hi : i.val ≤ j.val) : C.c i=D.c i := by
    by_contra hn
    exact Nat.find_min h (m:=i.val) (by change _ < k; unfold j at hi; simp at hi; omega) (by simpa)
  have hj : j+1=(k : Fin 18) := by
    change (⟨k-1,_⟩ : Fin 18)+1=_
    apply Fin.ext
    rw [Fin.val_add,Fin.val_natCast,show (1:Fin 18).val=1 by rfl]
    simp [Nat.sub_add_cancel hk]
  have ho : j.val%2≠0 := by
    intro heven
    have hc := (S.alternating C.ok C.first j).mpr heven
    have hd := (S.alternating D.ok D.first j).mpr heven
    rw [hj,hit j le_rfl] at hc
    rw [hj] at hd
    exact he (hc.unique S hd)
  have hj' : j.val ≤ 9 := by unfold j;simp;omega
  let w : Fin 5 := ⟨j.val/2,by omega⟩
  have hw : 1+2*w.val=j.val := by unfold w;simp;omega
  refine ⟨C,D,w,hC,hD,by rw [hw];exact hit,?_⟩
  rintro i ⟨l,e⟩
  rw [hw]
  by_contra! hi
  have hll : j.val < l.val := by
    by_contra! h
    exact hi.not_ge ((C.ok.inj ((hit l h).trans e)) ▸ h)
  by_cases hh : i.val+l.val > 18
  · obtain ⟨h1,h2,h3⟩ := (by decide : ∀ i l : Fin 18, i.val+l.val > 18 →
        -i ≠ 0 ∧ -l ≠ 0 ∧ (-i).val+(-l).val < 18) i l hh
    exact C.ok.flip.apart D.ok.flip S.girth h0 h17 _ _ h1 h2 h3 (by simpa [flip] using e.symm)
  · have h1 : atIndex C.c j 1 ≠ atIndex D.c j 1 := by simpa [atIndex,add_comm 1 j,hj]
    obtain ⟨h2,h3,h4⟩ := (by decide +kernel : ∀ i l j : Fin 18, j.val < i.val →
      j.val < l.val → ¬i.val+l.val>18 → j.val%2≠0 →
      i-j≠0 ∧ l-j≠0 ∧ (i-j).val+(l-j).val<18) i l j hi hll hh ho
    apply (C.ok.atIndex j).apart (D.ok.atIndex j) S.girth
      (by simpa [atIndex] using hit j le_rfl) h1 _ _ h2 h3 h4
    simpa [atIndex] using e.symm

end Eighteen.Missing.Wide
end

section
/-
# Arcs within an alternating octadecagon

The forward arc begins 1,2 and the backward arc begins 0,17. When the
neighbor's chosen entry differs from the previous exit, simply extend
the same arc by one step across the exit matching edge.
-/
open SimpleGraph Function Wide18Dyadic
open Fin.NatCast
open scoped Classical
namespace Eighteen.Missing.Wide
variable {V : Type} {G : SimpleGraph V} [Fintype V]


private def idx (d : Fin 5) (x : Bool) (i : ℕ) : Fin 18 :=
  if x then -(i : Fin 18) else (i : Fin 18)+↑(1+2*d.val : ℕ)

private lemma idx_inj (d : Fin 5) (x : Bool) {i j : ℕ} (hi : i < 18) (hj : j < 18)
    (eq : idx d x i = idx d x j) : i = j := by
  have he : (i : Fin 18) = (j : Fin 18) := by
    cases x <;> simpa [idx] using eq
  have := congrArg Fin.val he
  simpa [Fin.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using this

private def size (d e : Fin 5) (g : Fin 4) (x y s : Bool) : ℕ :=
  ear (if d=0 then e else d) g x + (1+2*e.val)*seam s x y

set_option maxHeartbeats 2000000 in
private lemma checked : ∀ d e : Fin 5, d=0 ∨ e=0 → ∀ g : Fin 4, 2*g.val+d.val+e.val ≤ 7 →
    ∀ x y s : Bool, 1 ≤ size d e g x y s ∧ size d e g x y s < 18 ∧
      idx d x (size d e g x y s) =
        ↑(2+2*d.val+2*g.val+(if turnBit s y then 1+2*e.val else 0) : ℕ) ∧
      ∀ i : Fin 18, i.val < size d e g x y s → (idx d x i.val).val ≤ 1+2*d.val → i.val=0 := by
  decide +kernel

def Tile.trace (A : Tile G) (x y s : Bool) : Route G where
  n := ear A.width A.gap x + (1+2*A.e.val)*seam s x y
  v i := A.face.c (idx A.d x i)
  pos := (checked _ _ A.single _ A.valid x y s).1
  step i _ := by
    cases x
    · simpa [idx,atIndex] using (A.face.ok.atIndex ↑(1+2*A.d.val : ℕ)).step (i : Fin 18)
    · simpa [idx,flip] using A.face.ok.flip.step (i : Fin 18)
  inj i j hi hj he := by
    have hh := (checked _ _ A.single _ A.valid x y s).2.1
    exact idx_inj A.d x (hi.trans hh) (hj.trans hh) (A.face.ok.inj he)

lemma Tile.trace_mem (A : Tile G) {x y s : Bool} {v : V} (h : (A.trace x y s).sees v) :
    v ∈ A.face.car := by
  obtain ⟨i,_,rfl⟩ := h
  exact A.face.mem _

lemma Tile.trace_zero (A : Tile G) (x y s : Bool) : (A.trace x y s).v 0 = A.entry x := by
  cases x <;> simp [Tile.trace,Tile.entry,idx]


lemma Tile.trace_end (A : Tile G) (x y s : Bool) : ¬ (A.trace x y s).sees (A.trace x y s).last := by
  rintro ⟨i,hi,he⟩
  have hb := (checked _ _ A.single _ A.valid x y s).2.1
  exact hi.ne (idx_inj A.d x (hi.trans hb) hb (A.face.ok.inj he))

variable {A B : Tile G} {s : Bool}

lemma Join.endpoint (h : Join A B s) (x y : Bool) :
    (A.trace x y s).last = B.entry y := by
  change A.face.c (idx A.d x (size A.d A.e A.gap x y s)) = _
  rw [(checked _ _ A.single _ A.valid x y s).2.2.1]
  change A.exit (turnBit s y) = _
  rw [h.align, (by decide : ∀ p i, turnBit p (turnBit p i) = i) s y]

lemma Join.apart (h : Join A B s) (x y z t : Bool) {v : V}
    (ha : (A.trace x y s).sees v) (hb : (B.trace y z t).sees v) : False := by
  obtain ⟨i,hi,rfl⟩ := hb
  have hc := checked _ _ B.single _ B.valid y z t
  have he : i=0 := hc.2.2.2 ⟨i,hi.trans hc.2.1⟩ hi
    (h.only (idx B.d y i) (A.trace_mem ha))
  subst i
  rw [B.trace_zero,← h.endpoint x y] at ha
  exact A.trace_end x y s ha

end Eighteen.Missing.Wide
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
namespace Eighteen.Missing.Wide
open Wide18Dyadic

private def readBit (xs : List Bool) (i : ℕ) (b : Bool) : Bool := (xs[i]?).getD b

private def innerTerm (xs : List Bool) (B q : Bool) (i : ℕ) : ℕ :=
  arc 0 (readBit xs i B) +
    seam (if i+1 = xs.length then q else true) (readBit xs i B) (readBit xs (i+1) B)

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
    have h0 : innerTerm (x::y::ys) B q 0 = arc 0 x + seam true x y := by
      unfold innerTerm
      rw [if_neg (show 0+1 ≠ (x::y::ys).length by simp)]
      rfl
    rw [h0]
    omega

variable {V : Type} {G : SimpleGraph V} [Fintype V] {m : ℕ}

namespace Circuit
def next (m i : ℕ) := if i = m+1 then 0 else i+1

def sign (R : Circuit G m) (i : ℕ) :=
  if i = 0 then R.p else if i = m+1 then R.t else if i = m then R.q else true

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
      Wide18Dyadic.cost R.w (R.F 0).gap (R.F (m+1)).gap R.p R.q R.t A B xs := by
  have hm := R.pos
  have hB : choice A B xs (m+1) = B := by
    rw [choice,readBit,List.getElem?_eq_none (by omega)]
    rfl
  have hR : (R.piece (choice A B xs) (m+1)).n =
      ear R.w (R.F (m+1)).gap B + (1+2*R.w.val)*seam R.t B A := by
    simp [piece,Tile.trace,hB,next,sign,show choice A B xs 0 = A from rfl,Tile.width,R.last.1,R.last.2]
  have hmid (i : ℕ) (hi : i ∈ range m) :
      (R.piece (choice A B xs) (i+1)).n = innerTerm xs B R.q i := by
    rw [mem_range] at hi
    unfold piece
    simp only [Tile.trace]
    obtain ⟨hg,hd,he⟩ := R.gap _ (by omega) hi
    rw [hg,(R.F (i+1)).width_zero he,hd,he]
    have h0 (x : Bool) : ear 0 0 x = arc 0 x := by cases x <;> rfl
    rw [h0, show (1+2*(0:Fin 5).val) = 1 from rfl,one_mul]
    simp only [innerTerm,hl,sign,next,show i+1 ≠ m+1 by omega,Nat.succ_ne_zero,if_false,choice]
  rw [sum_range_succ,sum_range_succ',hR,sum_congr rfl hmid]
  cases xs with
  | nil => simp at hl; omega
  | cons x ys =>
    have hs := sum_spine B R.q x ys
    rw [hl] at hs
    rw [hs,Wide18Dyadic.cost]
    have hL : (R.piece (choice A B (x::ys)) 0).n = ear R.w (R.F 0).gap A + seam R.p A x := by
      simp [piece,Tile.trace,next,sign,choice,readBit,(R.F 0).width_zero R.first.2,R.first.1,R.first.2]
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
      3 ≤ P.n ∧ P.last = P.v 0 := by
  have hm := R.pos
  have hn (i : ℕ) (hi : i < m+1) : (R.piece f i).last = (R.piece f (i+1)).v 0 := by
    simpa [next,hi.ne] using R.piece_connect f i hi.le
  obtain ⟨P,hP,h0,_,hl,_⟩ := join_routes (R.piece f) (m+1) hn (R.piece_apart f)
  have low : m+2 ≤ P.n := by
    rw [hP]
    calc
      _ = ∑ _i ∈ range (m+2), (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => (R.piece f i).pos
  have h_end := R.piece_connect f (m+1) le_rfl
  rw [show next m (m+1) = 0 by simp [next]] at h_end
  exact ⟨P,hP,by omega,hl.trans (h_end.trans h0.symm)⟩

end Circuit
end Eighteen.Missing.Wide
end

section
/-
# Ring of octadecagons with an arbitrary closing contact

The closing contact is an entire common path. Its odd edge-length
is 1, 3, 5, 7 or 9. Both end frames are oriented to take a short arc
of length at most half of the remaining perimeter.
-/
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace Eighteen.Missing.Wide
variable {V : Type} {G : SimpleGraph V} [Fintype V]


variable [DecidableRel G.Adj]

lemma Tile.entry_pair (A : Tile G) (S : Setup G) (h : A.d=0) : Forced G (A.entry false) (A.entry true) := by
  unfold Tile.entry
  rw [h]
  exact A.face.first.symm S

lemma Tile.exit_pair (A : Tile G) (S : Setup G) (h : A.e=0) :
    Forced G (A.exit false) (A.exit true) := by
  unfold Tile.exit
  rw [h]
  have hh := (S.alternating A.face.ok A.face.first (endIdx A.d A.gap false)).mpr
    ((by decide : ∀ d g, (endIdx d g false).val%2=0) _ _)
  rw [(by decide : ∀ d g, endIdx d g false + 1 = endIdx d g true) A.d A.gap] at hh
  exact hh

lemma same_pair (S : Setup G) {a b c d x : V} (h : Forced G a b) (h' : Forced G c d)
    (ha : a=x ∨ b=x) (hb : c=x ∨ d=x) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact Or.inl ⟨rfl,h.unique S h'⟩
  · exact Or.inr ⟨rfl,h.unique S (h'.symm S)⟩
  · exact Or.inr ⟨(h.symm S).unique S h',rfl⟩
  · exact Or.inl ⟨(h.symm S).unique S (h'.symm S),rfl⟩


lemma join_of_point (S : Setup G) (A B : Tile G) (he : A.e=0) (hd : B.d=0)
    (x y : V) (hf : Forced G x y) (ha : A.exit false = x ∨ A.exit true = x)
    (hb : B.entry false = x ∨ B.entry true = x)
    (ho : ∀ z, z ∈ A.face.car → z ∈ B.face.car → z=x ∨ z=y) : ∃ p, Join A B p := by
  have hm : ∃ p, ∀ t, A.exit t = B.entry (turnBit p t) := by
    rcases same_pair S (A.exit_pair S he) (B.entry_pair S hd) ha hb with ⟨h0,h1⟩|⟨h0,h1⟩
    · refine ⟨false,?_⟩
      rintro (_|_) <;> assumption
    · refine ⟨true,?_⟩
      rintro (_|_) <;> assumption
  obtain ⟨p,hp⟩ := hm
  refine ⟨p,hp,?_⟩
  intro i hi
  have h := ho _ hi (B.face.mem i)
  have ht : B.face.c i = B.entry true ∨ B.face.c i = B.entry false := by
    rcases same_pair S hf (B.entry_pair S hd) (Or.inl rfl) hb with ⟨u,v⟩|⟨u,v⟩
    · rw [u,v] at h;exact h.symm
    · rw [u,v] at h;exact h
  unfold Tile.entry at ht
  rw [hd] at ht ⊢
  change B.face.c i = B.face.c 0 ∨ B.face.c i = B.face.c 1 at ht
  rcases ht with h|h <;> rw [B.face.ok.inj h] <;> decide

lemma Next.as_join {A B : Face G} (h : Next A B) (S : Setup G) :
    Join (basic A) (basic B) true := by
  constructor
  · rintro (_|_)
    · exact h.h0
    · exact h.h1
  · intro i hi
    rcases h.only' S hi (B.mem i) with e|e <;> rw [B.ok.inj e] <;> change _ ≤ 1 <;> decide

variable {f : ℕ → Face G} {m : ℕ}

lemma Chord.no_triple (h : Chord f m) (S : Setup G)
    {x : V} (hx : x ∈ (f 0).car) (hx' : x ∈ (f (m+1)).car) :
    x ∉ (f 1).car ∧ x ∉ (f m).car := by
  have hm := h.pos
  by_cases he : m = 1
  · subst m
    have hh : x ∉ (f 1).car := by
      intro h1
      rcases (h.follows 0).only' S hx h1 with h0|h0 <;>
        rcases (h.follows 1).only S h1 hx' with h2|h2 <;>
          exact (f 1).ok.inj.ne (by decide) (h0.symm.trans h2)
    exact ⟨hh,hh⟩
  exact ⟨fun h1 => h.disjoint 1 (m+1) (by omega) (by omega) x h1 hx',
    h.disjoint 0 m (by omega) (by omega) x hx⟩

lemma circuit_exists (S : Setup G) : ∃ m, Nonempty (Circuit G m) := by
  obtain ⟨f,m,h⟩ := chord_exists S
  have hm := h.pos
  have hu : (f 1).c 0 ∈ (f 0).car := by
    rw [← (h.follows 0).h0]
    exact (f 0).mem 2
  have hv : (f m).c 2 ∈ (f (m+1)).car := by
    rw [(h.follows m).h0]
    exact (f _).mem _
  have hne : (f (m+1)).car ≠ (f 0).car := by
    intro he
    exact (h.no_triple S hu (he.symm ▸ hu)).1 ((f 1).mem 0)

  obtain ⟨C,D,w,hC,hD,he,ho⟩ := overlap S (f 0) (f (m+1)) (Ne.symm hne) h.meet
  have hE : C.c 0=D.c 0 := he 0 (by simp)
  have hF : C.c (lengthIdx w)=D.c (lengthIdx w) :=
    he _ ((by decide : ∀ w, (lengthIdx w).val ≤ 1+2*w.val) w)
  obtain ⟨L,hLd,hLe,hL,hLu,hLa,hLo⟩ :=
    frame S C w (hC.symm ▸ hu : (f 1).c 0 ∈ C.car) (by
      intro i hi hbad
      have hh := h.no_triple S (x := C.c i) (by rw [← hC];exact C.mem i)
        (by rw [← hD,he i hi];exact D.mem i)
      exact hh.1 (by rw [hbad];exact (f 1).mem 0))
  obtain ⟨T,hTd,hTe,hT,hTv,hTa,_⟩ :=
    frame S D w (hD.symm ▸ hv : (f m).c 2 ∈ D.car) (by
      intro i hi hbad
      have hh := h.no_triple S (x := D.c i) (by rw [← hC,← he i hi];exact C.mem i)
        (by rw [← hD];exact D.mem i)
      exact hh.2 (by rw [hbad];exact (f m).mem 2))
  obtain ⟨R,hRd,hRe,hR,hRx,hRi⟩ := reverse_left S T hTe
  have hL := hL.trans hC
  have hR := hR.trans (hT.trans hD)
  obtain ⟨p,hp⟩ := join_of_point S L (basic (f 1)) hLe rfl _ _ (f 1).first hLu
    (Or.inr rfl) (by rw [hL];exact fun _ => (h.follows 0).only' S)
  obtain ⟨q,hq⟩ := join_of_point S (basic (f m)) R rfl hRd _ _ (S.two (f m).ok (f m).first)
    (Or.inl rfl) (by rw [hRi,hRi];exact hTv)
    (by rw [hR];exact fun _ => (h.follows m).only S)
  have halign : ∃ t, ∀ x, R.exit x = L.entry (turnBit t x) := by
    rw [hE,hF] at hLa
    rcases hLa with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases hTa with ⟨hc,hd⟩|⟨hc,hd⟩
    · exact ⟨false,fun x => by rw [hRx];cases x <;> simp [turnBit,ha,hb,hc,hd]⟩
    · exact ⟨true,fun x => by rw [hRx];cases x <;> simp [turnBit,ha,hb,hc,hd]⟩
    · exact ⟨true,fun x => by rw [hRx];cases x <;> simp [turnBit,ha,hb,hc,hd]⟩
    · exact ⟨false,fun x => by rw [hRx];cases x <;> simp [turnBit,ha,hb,hc,hd]⟩
  obtain ⟨t,halign⟩ := halign
  have ht : Join R L t := by
    refine ⟨halign,?_⟩
    intro i hi
    rw [hR,← hD] at hi
    obtain ⟨j,hj⟩ := (show L.face.c i ∈ C.car by rw [hC,← hL];exact L.face.mem i)
    exact hLo i ⟨⟨j,ho j (by rwa [hj])⟩,hj⟩
  let F := fun i => if i = 0 then L else if i = m+1 then R else basic (f i)
  have f0 : F 0 = L := by simp [F]
  have fm : F (m+1) = R := by simp [F]
  have fi (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ m) : F i = basic (f i) := by
    simp [F,show i ≠ 0 by omega,show i ≠ m+1 by omega]
  have fc (i : ℕ) (hi : i ≤ m+1) : (F i).face.car = (f i).car := by
    by_cases h0 : i = 0
    · rw [h0,f0,hL]
    by_cases he : i = m+1
    · rw [he,fm,hR]
    rw [fi i (by omega) (by omega)]; rfl
  refine ⟨m,⟨F,w,p,q,t,hm,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [f0,fi 1 le_rfl hm]
    exact hp
  · rw [fm,fi m hm le_rfl]
    exact hq
  · rw [f0,fm]
    exact ht
  · intro i hi hi'
    rw [fi i hi hi'.le,fi (i+1) (by omega) hi']
    exact (h.follows i).as_join S
  · intro i hi hi'
    rw [fi i hi hi']
    exact ⟨rfl,rfl,rfl⟩
  · rw [f0];exact ⟨hLd,hLe⟩
  · rw [fm];exact ⟨hRd,hRe.trans hTd⟩
  · intro i j hij hij' hj
    rw [fc i (by omega),fc j hj]
    exact h.disjoint i j hij hij'

end Eighteen.Missing.Wide
end

section
/-
# Missing turns at girth eighteen

Any finite cubic vertex-transitive graph without odd cycles, of girth at
least eighteen with an octadecagon on every edge and one uncovered turn,
contains a cycle of power-of-two length.
-/
open SimpleGraph
open scoped Classical
namespace Eighteen.Missing.Wide
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem Circuit.realize {m : ℕ} (R : Circuit G m) (S : Setup G)
    (A B : Bool) {xs : List Bool} (hl : xs.length = m) :
    let n := Wide18Dyadic.cost R.w (R.F 0).gap (R.F (m+1)).gap R.p R.q R.t A B xs
    18 ≤ n ∧ cycleGraph n ⊑ G := by
  obtain ⟨P,hP,h3,he⟩ := R.route (Circuit.choice A B xs)
  have hc := P.cycle he h3
  have ht : 18 ≤ P.n := by
    by_contra! h
    exact S.girth P.n h3 h hc
  have hcost := hP.trans (R.total A B hl)
  dsimp only
  rw [← hcost]
  exact ⟨ht,hc⟩

/-- The first intersection in the induced ring suffices, of whatever size. -/
theorem dyadic (S : Setup G) 
    (odd : ∀ k : ℕ, 1 ≤ k → ¬cycleGraph (2*k+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨m,⟨R⟩⟩ := circuit_exists S
  let n := Wide18Dyadic.base m R.w (R.F 0).gap (R.F (m+1)).gap R.p R.q R.t
  have he : n % 2 = 0 := by
    have h : 18 ≤ n ∧ cycleGraph n ⊑ G :=
      R.realize S false false (List.length_replicate (a := false) (n := m))
    by_contra hn
    have hh := h.1
    exact odd (n/2) (by omega) ((show n = 2*(n/2)+1 by omega) ▸ h.2)
  obtain ⟨A,B,xs,hlen,h⟩ :=
    Wide18Dyadic.select R.pos R.w (R.F 0).gap (R.F (m+1)).gap R.p R.q R.t
      (by have h := (R.F 0).valid; rw [R.first.1,R.first.2] at h; exact h)
      (by have h := (R.F (m+1)).valid; rw [R.last.1,R.last.2] at h; exact h) he
  obtain ⟨hl,hc⟩ := R.realize S A B hlen
  rcases h with hshort|⟨k,hk,hpow⟩
  · exact (hl.not_gt hshort).elim
  · exact ⟨k,hk,hpow ▸ hc⟩

end Eighteen.Missing.Wide
end

section
/-
# Reduction at girth eighteen

An ordered turn (u, x, v) is represented by x, u, v in the arguments of
`turn`. The two incident edges must be distinct. Each undirected 18-cycle
using the turn has exactly one orientation with c 0=x, c 1=u and c 17=v.
Consequently the cardinality below counts actual distinct cycles.

The only unresolved case in this reduction covers every turn, with at
least one turn on two or more 18-cycles. The graph need not be connected.
-/

open SimpleGraph Finset
namespace Eighteen
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- A missing turn suffices, regardless of how many 18-cycles use other turns. -/
theorem missing_turn (hd : ∀ x, G.degree x=3) (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hg : Girth G) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (C : (cycleGraph 18).Copy G)
    (miss : ¬ ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases used : ∀ x y, G.Adj x y → (side G x y).Nonempty
  · obtain ⟨x,hx⟩ := not_forall.mp miss
    obtain ⟨u,hu⟩ := not_forall.mp hx
    obtain ⟨v,hv⟩ := not_forall.mp hu
    obtain ⟨e,hv⟩ := Classical.not_imp.mp hv
    obtain ⟨f,hv⟩ := Classical.not_imp.mp hv
    obtain ⟨h,hv⟩ := Classical.not_imp.mp hv
    obtain ⟨y,hy,hu,hv'⟩ := fourth hd e f h
    have zero : (turn G x u v).card=0 :=
      Nat.eq_zero_of_not_pos (fun hp => hv (card_pos.mp hp))
    exact Missing.Wide.dyadic ⟨hd,ht,hg,used,⟨x,y,u,v,⟨hy,e,f,hu.symm,hv'.symm,h⟩,zero⟩⟩ odd
  exact Closure.missed hd ht hg odd C used

/-- An 18-cycle is supplied because `Girth G` alone only excludes shorter cycles.
The remaining hypothesis concerns this same graph. -/
theorem reduce_full_repeated
    (hd : ∀ x, G.degree x=3) (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hg : Girth G) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (C : (cycleGraph 18).Copy G)
    (remaining :
      (∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty) →
      (∃ x u v, G.Adj x u ∧ G.Adj x v ∧ u ≠ v ∧ 2 ≤ (turn G x u v).card) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty
  · by_cases uniq : ∀ x u v, (turn G x u v).card ≤ 1
    · exact dyadic hd hg odd full uniq C
    push Not at uniq
    obtain ⟨x,u,v,h⟩ := uniq
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (turn G x u v).card by omega)
    obtain ⟨gc,rfl,rfl,rfl⟩ := mt.mp hc
    exact remaining full ⟨c 0,c 1,c 17,gc.step 0,(gc.step 17).symm,gc.inj.ne (by decide),h⟩
  exact missing_turn hd ht hg odd C full

end Eighteen
end

/-
# Girth eighteen with invariant directed labels

By @janusnode, Erdős 64, round 11. Assume every two-edge path belongs
to an 18-cycle. For three directed labels preserved by a transitive
automorphism group, the argument below finds a dyadic cycle. This covers
the case in which every vertex stabilizer fixes its three neighbours.

In the absence of a 32-cycle, every length-18 relator has period dividing
six. We prove that using a prefix tree with local overlap, lexicographic,
and relation witnesses, checked by the kernel. The period-six orbits
yield either a spanning family of disjoint octadecagons, or a selected
family with exactly one member per turn. The latter family may coexist
with other 18-cycles. No uniqueness of all turns is assumed here.
-/

section
/-
# A finite test for eighteen-letter relators

There are three directed labels, with either three self-inverse labels
or one self-inverse label and a mutually inverse pair. The functions here
only manipulate finite lists. Their graph interpretation is proved separately.
-/

namespace Eighteen.Labels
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
  (if z < 18 then w else inverse d w).rotate (z%18)

def step (d : Bool) (seed current : Word) (z : ℕ) : Word :=
  if z = 0 then current else
    let q := z-1
    let v := if q%2 = 0 then current else inverse d current
    norm d (v.rotate (q/72) ++ variant d seed (q/2%36))

def straight (d : Bool) : Word → Bool
  | [] | [_] => true
  | i::j::t => decide (back d i ≠ j) && straight d (j::t)

def cyclic (d : Bool) (w : Word) := straight d (w ++ w.take 1)

def bad (d : Bool) (w : Word) : Bool :=
  if w.length = 32 then cyclic d w
  else decide (0 < w.length ∧ w.length < 18) && straight d w


def result (d : Bool) (w : Word) (z : ℕ) : Word :=
  let a := step d w w (z%4096)
  let b := step d w a ((z >>> 12)%4096)
  let c := step d w b ((z >>> 24)%4096)
  step d w c ((z >>> 36)%4096)

def perm (d : Bool) (r : Fin 6) (i : Letter) : Letter :=
  if d then (if r = 0 then i else back true i) else
    match r.val with
    | 0 => i
    | 1 => back true i
    | 2 => if i=0 then 1 else if i=1 then 0 else 2
    | 3 => if i=0 then 1 else if i=1 then 2 else 0
    | 4 => if i=0 then 2 else if i=1 then 0 else 1
    | _ => if i=0 then 2 else if i=1 then 1 else 0


end Eighteen.Labels
end

section
/-
# Interpreting the certificate

A label word now acts on vertices. All certificate operations preserve
the property of acting as the identity on every vertex.
-/
namespace Eighteen.Labels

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
  h.step hi (h.step hi (h.step hi (h.step hi h _) _) _) _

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

lemma back_back : ∀ (d : Bool) (i : Letter), back d (back d i) = i := by decide

end Eighteen.Labels
end

section
/-
# Forbidden relations

Straight relations shorter than the girth are impossible. A cyclically
straight relation of length thirty-two gives a simple cycle, since the
shorter of the two arcs between a repeated vertex has length at most sixteen.
-/
namespace Eighteen.Labels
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

lemma cycle_of_thirtyTwo {p : ℕ → V} (hg : Girth G) (hp : Path G p 33)
    (h0 : p 32 = p 0) (h1 : p 33 = p 1) : cycleGraph 32 ⊑ G := by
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
  exact makeCycle c (shortRing hg c hs hn (by decide)) hs

lemma no_bad (hf : ∀ x, Injective (fun i => f i x))
    (adj : ∀ x i, G.Adj x (f i x)) (hi : Inverts d f)
    (hg : Girth G) (h32 : ¬ cycleGraph 32 ⊑ G) (x : V)
    (hw : Closed f w) : bad d w ≠ true := by
  intro h
  unfold bad at h
  split at h
  next hlen =>
    have hp := path_of_straight hf adj hi x h
    have h33 : (w ++ w.take 1).length = 33 := by simp [hlen]
    rw [h33] at hp
    apply h32
    apply cycle_of_thirtyTwo hg hp
    · simp only [seq,← hlen,List.take_left,List.take_zero,follow]
      exact hw x
    · simp only [seq,← h33,List.take_length,follow_append,hw x,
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

lemma Uniform.rename (U : Uniform G d f) (r : Fin 6) :
    Uniform G d (fun i => f (perm d r i)) := by
  constructor
  · intro x i j e
    exact perm_inj d _ i j (U.inj x e)
  · exact fun x i => U.adj _ _
  · intro x y
    obtain ⟨g,he,hm⟩ := U.trans x y
    exact ⟨g,he,fun i v => hm (perm d r i) v⟩
  · intro i x
    simp only [perm_back]
    exact U.inv _ _

lemma Uniform.transport (U : Uniform G d f) (x : V) (h : follow f w x = x) : Closed f w := by
  intro y
  obtain ⟨g,rfl,hg⟩ := U.trans x y
  have comm (u : Word) (z : V) : g (follow f u z) = follow f u (g z) := by
    induction u generalizing z with
    | nil => rfl
    | cons i t ih => simp only [follow,ih,hg]
  rw [← comm,h]

end Eighteen.Labels
end

section
/-
# Tests for a partial word

Among all counterexamples we seek a lexicographically least oriented,
based and labelled example. An incomplete prefix can already reveal a
smaller representative, or two occurrences of a two-letter interval
with both neighbouring letters different. A full word also admits direct
relation checks.
-/

namespace Eighteen.Labels
open Fin.NatCast

abbrev Index := Fin 18
abbrev Line := Index → Letter

def slot (z : ℕ) (i : Index) : Index :=
  if z < 18 then (z : Index)+i else (z : Index)-i

def read (w : Word) (i : Index) := w[i.val]?.getD 0

def orient (d : Bool) (l : Line) (z : ℕ) : Line := fun i =>
  if z < 18 then l (slot z i) else back d (l (slot z i))

def earlier (d : Bool) (w : Word) (z : ℕ) (r : Fin 6) (k : Index) : Bool :=
  let v := fun i => perm d r (orient d (read w) z i)
  decide (k.val < w.length ∧ (slot z k).val < w.length ∧ v k < read w k) &&
    (List.range k.val).all fun j =>
      decide ((slot z (j : Index)).val < w.length ∧ v j = read w j)

def four (w : Word) (z : ℕ) : Bool :=
  decide ((slot z 0).val < w.length ∧ (slot z 1).val < w.length ∧
    (slot z 2).val < w.length ∧ (slot z 3).val < w.length)

def conflict (l m : Line) : Prop := l 0 ≠ m 0 ∧ l 1=m 1 ∧ l 2=m 2 ∧ l 3 ≠ m 3
instance (l m : Line) : Decidable (conflict l m) := by unfold conflict; infer_instance

def clash (d : Bool) (w : Word) (z y : ℕ) : Bool :=
  four w z && four w y && decide (conflict (orient d (read w) z) (orient d (read w) y))

def complete (d : Bool) (w : Word) (z : ℕ) : Bool :=
  decide (w.length=18) &&
    (!cyclic d w || decide (w.rotate 6=w) || bad d (result d w z))

def leaf (d : Bool) (w : Word) (q : ℕ) : Bool :=
  let z := q/4
  if q%4 = 0 then earlier d w (z%36) ⟨z/36%6, by omega⟩ ⟨z/216%18, by omega⟩
  else if q%4 = 1 then clash d w (z%36) (z/36)
  else complete d w z

def extend (d : Bool) (w : Word) (b : Bool) : Word :=
  w ++ [next d (w.getLastD 0) b]

/-- A binary tree stored as one natural number. The length field
at each fork locates the two independent subtree certificates. -/
def check (d : Bool) : ℕ → Word → ℕ → Bool
  | 0,w,q => leaf d w q
  | n+1,w,q =>
    if q%4 = 3 then
      let m := q/4%65536
      check d n (extend d w false) ((q >>> 18) % (2^m)) &&
      check d n (extend d w true) (q >>> (18+m))
    else leaf d w q

end Eighteen.Labels
end

section
/-
# Prefix certificate
Each subtree is checked separately in the kernel to limit peak memory.
The search is outside the trusted base. No evaluator assumptions enter
the tests.
-/
namespace Eighteen.Labels

private lemma graft {d : Bool} {n : ℕ} {w : Word} {q : ℕ} (h : q%4=3)
    (l : check d n (extend d w false) ((q >>> 18) % (1 <<< (q/4%65536))) = true)
    (r : check d n (extend d w true) (q >>> (18+q/4%65536)) = true) :
    check d (n+1) w q = true := by
  rw [check,if_pos h,Bool.and_eq_true]
  exact ⟨by simpa only [Nat.shiftLeft_eq,Nat.one_mul] using l,r⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree10 : PLift (check false 7 [0,1,0,1,0,1,0,1,0,1,0] 0x5401e8000ba3c2560000ec00bbba20017d401e8000ba8a0017e2d1e12ac00076005d80246013ddb2b4002f0023e9ed45a803d2b0000760067e2d8a12ac00076005d802460155dede8000bbd2b000076004fe658e9540003b0028c011700abc0317019ee9e48000bc3529dc000ec00bbba20017e34f240005ef9a750003b002bc017f0077e9e48000be69dc000ec009ba7920002f328005e007fe0d41000bc009700e2ef40005df7161000076005deb754002f0023f32deb080003b0027f16f5830001d8013e0083804bf85240005f384e00076004de1490001793000160039802877a0002ef65c0001d8013fbb240005de8000b001bc013f00b5c060f02cec1373 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree11 : PLift (check false 7 [0,1,0,1,0,1,0,1,0,1,2] 0x119240005d41918e00076005dcb1000bf18c920002ea0c8c50003b002ec018b007ae548005f4c64900017cc638001d8013719240005cd59000160045802b77463248000bbb3186000760057802fe00f980a8602d1cb18c920002ea0c8000b0022c015bc63248000bdf318a000760057802fe00efc64900017cc638001d8013719240005d45000bc00ffa7a00178064773064002f0025c0837 = true) := ⟨by decide +kernel⟩

private theorem tree9 : check false 8 [0,1,0,1,0,1,0,1,0,1] 0x23248000ba83231c000ec00bb9620017e319240005d41918a00076005d8031600f5ca9000be98c920002f98c70003b0026e3248000b9ab20002c008b0056ee8c6490001776630c000ec00af005fc01f30150c05a396319240005d419000160045802b78c64900017be6314000ec00af005fc01df8c920002f98c70003b0026e3248000ba8a0017801ff4f4002f00c8ee60c8005e004b8106f5007a0002e8f09580003b002eee88005f5007a0002ea28005f8b4784ab0001d801760091804f76cad000bc008fa7b516a00f4ac0001d8019f8b6284ab0001d801760091805577b7a0002ef4ac0001d8013f9963a550000ec00a30045c02af00c5c067ba7920002f0d4a770003b002eee88005f8d3c900017be69d4000ec00af005fc01dfa7920002f9a770003b0026e9e48000bcca0017801ff83504002f0025c038bbd000177dc5840001d80177add5000bc008fccb7ac20000ec009fc5bd60c00076004f8020e012fe14900017ce138001d8013785240005e4c0005800e600a1de8000bbd97000076004feec9000177a0002c006f004fc02d70183c0b3b04dcc201f = true :=
  graft (by decide) tree10.down tree11.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree12 : PLift (check false 8 [0,1,0,1,0,1,0,1,0,2] 0xb803d000171147a800037002de588005f47440005c25000bf16228f4c0006e005b8023e0131ca9000be740005c451ea0000dc00b7d795000ac008b83a0017defc02e8000b88a3d40001b8016f996228f480006e005b802560185806e60333cbc2800560045c1583b097e21ea0000dc00b3c59623d30001b8016e008f805177b517e0177a8000370032f32cb11e90000dc00b7004ac02af00c5c065bb59d000172e7d40001b80157af2a00158011709677a8000370026f1777a6000370026c01030095e9ece8000b9dea0000dc009ba8b1de88000dc009f0044c02a700c6c082b0224c0fa7 = true) := ⟨by decide +kernel⟩

private theorem tree8 : check false 9 [0,1,0,1,0,1,0,1,0] 0xb803d000171147a800037002de588005f47440005c25000bf16228f4c0006e005b8023e0131ca9000be740005c451ea0000dc00b7d795000ac008b83a0017defc02e8000b88a3d40001b8016f996228f480006e005b802560185806e60333cbc2800560045c1583b097e21ea0000dc00b3c59623d30001b8016e008f805177b517e0177a8000370032f32cb11e90000dc00b7004ac02af00c5c065bb59d000172e7d40001b80157af2a00158011709677a8000370026f1777a6000370026c01030095e9ece8000b9dea0000dc009ba8b1de88000dc009f0044c02a700c6c082b0224c0fa78c920002ea0c8c70003b002ee588005f8c649000175064628001d8017600c5803d72a4002fa63248000be631c000ec009b8c920002e6ac8000b0022c015bba319240005dd98c30003b002bc017f007cc05430168e58c64900017506400058011600ade319240005ef98c50003b002bc017f0077e3248000be631c000ec009b8c920002ea28005e007fd3d000bc0323b983200178012e041bd401e8000ba3c2560000ec00bbba20017d401e8000ba8a0017e2d1e12ac00076005d80246013ddb2b4002f0023e9ed45a803d2b0000760067e2d8a12ac00076005d802460155dede8000bbd2b000076004fe658e9540003b0028c011700abc0317019ee9e48000bc3529dc000ec00bbba20017e34f240005ef9a750003b002bc017f0077e9e48000be69dc000ec009ba7920002f328005e007fe0d41000bc009700e2ef40005df7161000076005deb754002f0023f32deb080003b0027f16f5830001d8013e0083804bf85240005f384e00076004de1490001793000160039802877a0002ef65c0001d8013fbb240005de8000b001bc013f00b5c060f02cec13730807c336b = true :=
  graft (by decide) tree9 tree12.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree13 : PLift (check false 9 [0,1,0,1,0,1,0,1,2] 0xeae7220015e3c648000b8d138a8001b8016e00c1803c7c4800574f1920002e344e2e0006e005bcb1000bee8f1920002e344e260006e005b8030600fb808660249f020015c3c648000be78b8001b8012fc8800578f1920002ea04e2a0006e005b8030600f1c25e78b8001b8012fc648000bcca0017801f78380800560049806472a78c900017cf17000370025f8c900017fe48000b0021c0153963c648000b973c44000dc00ab005dc01eb014ac059f0351c0da7e278c900017cf17000370025f8c900017094002f003ef0701000ac009300dee9a8bcf17000370025f8c9000171a2400058011600abdd1e3240005dd9e260006e0055802ee00f5809ae029bf23c648000ba8a0017801f78f1920002f7cf1500037002ac01770075f8c900017cf17000370025f9a1094002f002ae0e8005e0163c15000bc0707b1bc4002b0024c118b = true) := ⟨by decide +kernel⟩

private theorem tree7 : check false 10 [0,1,0,1,0,1,0,1] 0x3ab9c8800578f1920002e344e2a0006e005b8030600f1f120015d3c648000b8d138b8001b8016f2c4002fba3c648000b8d13898001b8016e00c1803ee021980927c0800570f1920002f9e2e0006e004bf220015e3c648000ba8138a8001b8016e00c1803c70979e2e0006e004bf1920002f328005e007de0e020015801260191ca9e3240005f3c5c000dc0097e3240005ff920002c00870054e58f1920002e5cf1100037002ac0177007ac052b0167c0d470369f89e3240005f3c5c000dc0097e3240005c25000bc00fbc1c04002b0024c037ba6a2f3c5c000dc0097e3240005c689000160045802af7478c900017767898001b8015600bb803d6026b80a6fc8f1920002ea28005e007de3c648000bdf3c54000dc00ab005dc01d7e3240005f3c5c000dc0097e68425000bc00ab83a00178058f054002f01c1ec6f1000ac00930462ee00f40005c451ea0000dc00b79620017d1d100017094002fc588a3d30001b8016e008f804c72a4002f9d000171147a800037002df5e54002b0022e0e8005f7bf00ba0002e228f500006e005be6588a3d20001b8016e00958061601b980ccf2f0a0015801170560ec25f887a800037002cf16588f4c0006e005b8023e0145ded45f805dea0000dc00cbccb2c47a400037002dc012b00abc03170196ed6740005cb9f500006e0055ebca800560045c259dea0000dc009bc5dde98000dc009b0040c0257a7b3a0002e77a8000370026ea2c77a2000370027c011300a9c031b020ac089303e9e3248000ba83231c000ec00bb9620017e319240005d41918a00076005d8031600f5ca9000be98c920002f98c70003b0026e3248000b9ab20002c008b0056ee8c6490001776630c000ec00af005fc01f30150c05a396319240005d419000160045802b78c64900017be6314000ec00af005fc01df8c920002f98c70003b0026e3248000ba8a0017801ff4f4002f00c8ee60c8005e004b8106f5007a0002e8f09580003b002eee88005f5007a0002ea28005f8b4784ab0001d801760091804f76cad000bc008fa7b516a00f4ac0001d8019f8b6284ab0001d801760091805577b7a0002ef4ac0001d8013f9963a550000ec00a30045c02af00c5c067ba7920002f0d4a770003b002eee88005f8d3c900017be69d4000ec00af005fc01dfa7920002f9a770003b0026e9e48000bcca0017801ff83504002f0025c038bbd000177dc5840001d80177add5000bc008fccb7ac20000ec009fc5bd60c00076004f8020e012fe14900017ce138001d8013785240005e4c0005800e600a1de8000bbd97000076004feec9000177a0002c006f004fc02d70183c0b3b04dcc201f0cdac5043 = true :=
  graft (by decide) tree8 tree13.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree15 : PLift (check false 9 [0,1,0,1,0,1,0,2,0] 0x2edbd70917bf08ccb2e45f400037002dc012b0069c020f00a2ed60ee0bf38bf00006e0059e2fb02fb0001b80166008d805074f612febf00006e004dd45f445f200037002cc0127009ec02ef018ac06930274eb6f40005f337e0000dc00a7ba20017f238b500bafb0001b801960099803476cda0015801177ee0b858bf00006e0059e2d402ebec0006e006580266014ddecfe8000bfafc0001b8012f096580be80006e005b802560165806660341c15dd00017ccdf8000370029f59d4002b0022f05fafc0001b8012f8bf5f6000370025c00ff0092e0ee01f40005fd96000076004ddf000037007bc026301d8c07d704dac13d3 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree16 : PLift (check false 9 [0,1,0,1,0,1,0,2,1] 0x6a33bd90a649597d8000dc00b7004dc01b3e24002bd805d00017b60bf00006e0059cb1000befd000aef62208000bdb05f800037002cf32ed82fa0001b801660093805de01ab80c2fc080057e5c8000bdb05f800037002cf91000aee00f40005e0a0015e2ed82fb0001b80166008d804df6cda0015801177a800576bf40005ed82fc0001b80167acea0015801172c7176c17d8000dc00b30046c018fa7bfa0002f6c17e0000dc00b3a8bb28be40006e00598024e01698068e03c980ff60711f65d000ac0087 = true) := ⟨by decide +kernel⟩

private theorem tree14 : check false 10 [0,1,0,1,0,1,0,2] 0x6a33bd90a649597d8000dc00b7004dc01b3e24002bd805d00017b60bf00006e0059cb1000befd000aef62208000bdb05f800037002cf32ed82fa0001b801660093805de01ab80c2fc080057e5c8000bdb05f800037002cf91000aee00f40005e0a0015e2ed82fb0001b80166008d804df6cda0015801177a800576bf40005ed82fc0001b80167acea0015801172c7176c17d8000dc00b30046c018fa7bfa0002f6c17e0000dc00b3a8bb28be40006e00598024e01698068e03c980ff60711f65d000ac0087bb6f5c245efc2332cb917d0000dc00b7004ac01a70083c028bb583b82fce2fc0001b801678bec0bec0006e0059802360141d3d84bfafc0001b80137517d117c8000dc00b30049c027b00bbc062b01a4c09d3adbd00017ccdf8000370029ee88005fc8e2d402ebec0006e00658026600d1db36800560045dfb82e162fc0001b801678b500bafb0001b801960099805377b3fa0002febf00006e004bc259602fa0001b8016e009580596019980d07057740005f337e0000dc00a7d675000ac008bc17ebf00006e004be2fd7d8000dc0097003fc024b83b807d00017f6580001d801377c0000dc01ef0098c076301f5c136b04f4c1e5b = true :=
  graft (by decide) tree15.down tree16.down

private theorem tree6 : check false 11 [0,1,0,1,0,1,0] 0x6a33bd90a649597d8000dc00b7004dc01b3e24002bd805d00017b60bf00006e0059cb1000befd000aef62208000bdb05f800037002cf32ed82fa0001b801660093805de01ab80c2fc080057e5c8000bdb05f800037002cf91000aee00f40005e0a0015e2ed82fb0001b80166008d804df6cda0015801177a800576bf40005ed82fc0001b80167acea0015801172c7176c17d8000dc00b30046c018fa7bfa0002f6c17e0000dc00b3a8bb28be40006e00598024e01698068e03c980ff60711f65d000ac0087bb6f5c245efc2332cb917d0000dc00b7004ac01a70083c028bb583b82fce2fc0001b801678bec0bec0006e0059802360141d3d84bfafc0001b80137517d117c8000dc00b30049c027b00bbc062b01a4c09d3adbd00017ccdf8000370029ee88005fc8e2d402ebec0006e00658026600d1db36800560045dfb82e162fc0001b801678b500bafb0001b801960099805377b3fa0002febf00006e004bc259602fa0001b8016e009580596019980d07057740005f337e0000dc00a7d675000ac008bc17ebf00006e004be2fd7d8000dc0097003fc024b83b807d00017f6580001d801377c0000dc01ef0098c076301f5c136b04f4c1e5beae7220015e3c648000b8d138a8001b8016e00c1803c7c4800574f1920002e344e2e0006e005bcb1000bee8f1920002e344e260006e005b8030600fb808660249f020015c3c648000be78b8001b8012fc8800578f1920002ea04e2a0006e005b8030600f1c25e78b8001b8012fc648000bcca0017801f78380800560049806472a78c900017cf17000370025f8c900017fe48000b0021c0153963c648000b973c44000dc00ab005dc01eb014ac059f0351c0da7e278c900017cf17000370025f8c900017094002f003ef0701000ac009300dee9a8bcf17000370025f8c9000171a2400058011600abdd1e3240005dd9e260006e0055802ee00f5809ae029bf23c648000ba8a0017801f78f1920002f7cf1500037002ac01770075f8c900017cf17000370025f9a1094002f002ae0e8005e0163c15000bc0707b1bc4002b0024c118bb803d000171147a800037002de588005f47440005c25000bf16228f4c0006e005b8023e0131ca9000be740005c451ea0000dc00b7d795000ac008b83a0017defc02e8000b88a3d40001b8016f996228f480006e005b802560185806e60333cbc2800560045c1583b097e21ea0000dc00b3c59623d30001b8016e008f805177b517e0177a8000370032f32cb11e90000dc00b7004ac02af00c5c065bb59d000172e7d40001b80157af2a00158011709677a8000370026f1777a6000370026c01030095e9ece8000b9dea0000dc009ba8b1de88000dc009f0044c02a700c6c082b0224c0fa78c920002ea0c8c70003b002ee588005f8c649000175064628001d8017600c5803d72a4002fa63248000be631c000ec009b8c920002e6ac8000b0022c015bba319240005dd98c30003b002bc017f007cc05430168e58c64900017506400058011600ade319240005ef98c50003b002bc017f0077e3248000be631c000ec009b8c920002ea28005e007fd3d000bc0323b983200178012e041bd401e8000ba3c2560000ec00bbba20017d401e8000ba8a0017e2d1e12ac00076005d80246013ddb2b4002f0023e9ed45a803d2b0000760067e2d8a12ac00076005d802460155dede8000bbd2b000076004fe658e9540003b0028c011700abc0317019ee9e48000bc3529dc000ec00bbba20017e34f240005ef9a750003b002bc017f0077e9e48000be69dc000ec009ba7920002f328005e007fe0d41000bc009700e2ef40005df7161000076005deb754002f0023f32deb080003b0027f16f5830001d8013e0083804bf85240005f384e00076004de1490001793000160039802877a0002ef65c0001d8013fbb240005de8000b001bc013f00b5c060f02cec13730807c336b1410c78cb = true :=
  graft (by decide) tree7 tree14

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree18 : PLift (check false 10 [0,1,0,1,0,1,2,0] 0x98671ad240005f1f20002c00870054f1ad240005ef9aca0006e0055802ee00ebd6920002f9ace0006e004bd86305000ac00a7bf4002b00afee7b200138011e03dbc30771ad240005cb9aca0006e0055802ee00ebd6920002f9ace0006e004bd6920002f05000ac00f7c1f08004e0047806e72a612f359c000dc0097ad240005f1f20002c00870054e58d6100037002ac03930101c0a4f02abe69ad240005f359c000dc0097ad240005e0a0015801ef074002f00c4e9a8bcd67000370025eb4900017094002f003eee8d6920002eecd6300037002ac0177007ac047b0136ec117a800560053dda0015813ff53c90009c008f = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree19 : PLift (check false 10 [0,1,0,1,0,1,2,1] 0xb4a4c20015c3e58e3e56700037002ce71000af1ad240005f1f2b28001b8016600bf803bfc4800572a6b4900017c7cace0006e0059f220015cb1ac20006e0055805be01a980f960415cb20015e6d4938800578d6920002e33caca0006e005b8030600f1cd20015d35a48000be6b38001b8012f5a48000bc8e400058010e00a9f235a48000b8c32b18001b8016e00c1803e6029980b277ee35a48000b8cf2b28001b8016e00c1803c782f359c000dc0097c5a0006f4f4002f007dee7b200138011e02b1f036ac8000be6b38001b8012f38800578d6920002f99aca0006e0053802e600e9e0bcd67000370025eb4900017994002f003ef07c200138011e018df1357c000dc00a7020dc08a705eac1807 = true) := ⟨by decide +kernel⟩

private theorem tree17 : check false 11 [0,1,0,1,0,1,2] 0x2d2930800570f9638f959c000dc00b39c4002bc6b4900017c7caca0006e0059802fe00eff120015ca9ad240005f1f2b38001b80167c8800572c6b08001b80156016f806a603e5810572c800579b524e20015e35a48000b8cf2b28001b8016e00c1803c734800574d6920002f9ace0006e004bd6920002f239000160043802a7c8d6920002e30cac60006e005b8030600f980a6602c9dfb8d6920002e33caca0006e005b8030600f1e0bcd67000370025f168001bd3d000bc01f7b9ec8004e004780ac7c0dab20002f9ace0006e004bce20015e35a48000be66b28001b8014e00b9803a782f359c000dc0097ad240005e65000bc00fbc1f08004e004780637c4d5f000370029c08370229c17ab0601e619c6b4900017c7c8000b0021c0153c6b4900017be6b28001b8015600bb803af5a48000be6b38001b8012f618c14002b0029efd000ac02bfb9ec8004e004780f6f0c1dc6b49000172e6b28001b8015600bb803af5a48000be6b38001b8012f5a48000bc14002b003df07c200138011e01b9ca984bcd67000370025eb4900017c7c8000b0021c0153963584000dc00ab00e4c04070293c0aaf9a6b4900017cd67000370025eb49000178280056007bc1d000bc0313a6a2f359c000dc0097ad240005c25000bc00fbba35a48000bbb358c000dc00ab005dc01eb011ec04dbb045ea00158014f768005604ffd4f2400270023c1e33 = true :=
  graft (by decide) tree18.down tree19.down

private theorem tree5 : check false 12 [0,1,0,1,0,1] 0x5a5261000ae1f2c71f2b38001b8016738800578d6920002f8f9594000dc00b3005fc01dfe24002b9535a48000be3e56700037002cf91000ae58d6100037002ac02df00d4c07cb020ae59000af36a49c4002bc6b490001719e56500037002dc01830078e69000ae9ad240005f359c000dc0097ad240005e4720002c00870054f91ad240005c61958c000dc00b70060c01f3014cc0593bf71ad240005c679594000dc00b70060c01e3c179ace0006e004be2d00037a7a0017803ef73d90009c008f0158f81b5640005f359c000dc00979c4002bc6b4900017ccd65000370029c01730074f05e6b38001b8012f5a48000bcca0017801f783e10009c008f00c6f89abe0006e00538106e045382f560c03cc338d6920002f8f9000160043802a78d6920002f7cd6500037002ac01770075eb4900017cd67000370025ec3182800560053dfa00158057f73d90009c008f01ede183b8d6920002e5cd6500037002ac01770075eb4900017cd67000370025eb49000178280056007be0f8400270023c03739530979ace0006e004bd6920002f8f9000160043802a72c6b08001b8015601c98080e05278155f34d6920002f9ace0006e004bd6920002f05000ac00f783a0017806274d45e6b38001b8012f5a48000b84a0017801f7746b4900017766b18001b8015600bb803d6023d809b7608bd4002b0029eed000ac09ffa9e48004e004783c67a8cef642992565f600037002dc0137006cf89000af601740005ed82fc0001b801672c4002fbf4002bbd88820002f6c17e0000dc00b3ccbb60be80006e00598024e0177806ae030bf020015f9720002f6c17e0000dc00b3e44002bb803d0001782800578bb60bec0006e0059802360137db36800560045dea0015dafd00017b60bf00006e0059eb3a800560045cb1c5db05f600037002cc011b0063e9efe8000bdb05f800037002cea2eca2f90001b801660093805a601a380f2603fd81c47d974002b0021eedbd70917bf08ccb2e45f400037002dc012b0069c020f00a2ed60ee0bf38bf00006e0059e2fb02fb0001b80166008d805074f612febf00006e004dd45f445f200037002cc0127009ec02ef018ac06930274eb6f40005f337e0000dc00a7ba20017f238b500bafb0001b801960099803476cda0015801177ee0b858bf00006e0059e2d402ebec0006e006580266014ddecfe8000bfafc0001b8012f096580be80006e005b802560165806660341c15dd00017ccdf8000370029f59d4002b0022f05fafc0001b8012f8bf5f6000370025c00ff0092e0ee01f40005fd96000076004ddf000037007bc026301d8c07d704dac13d30796fab9c8800578f1920002e344e2a0006e005b8030600f1f120015d3c648000b8d138b8001b8016f2c4002fba3c648000b8d13898001b8016e00c1803ee021980927c0800570f1920002f9e2e0006e004bf220015e3c648000ba8138a8001b8016e00c1803c70979e2e0006e004bf1920002f328005e007de0e020015801260191ca9e3240005f3c5c000dc0097e3240005ff920002c00870054e58f1920002e5cf1100037002ac0177007ac052b0167c0d470369f89e3240005f3c5c000dc0097e3240005c25000bc00fbc1c04002b0024c037ba6a2f3c5c000dc0097e3240005c689000160045802af7478c900017767898001b8015600bb803d6026b80a6fc8f1920002ea28005e007de3c648000bdf3c54000dc00ab005dc01d7e3240005f3c5c000dc0097e68425000bc00ab83a00178058f054002f01c1ec6f1000ac00930462ee00f40005c451ea0000dc00b79620017d1d100017094002fc588a3d30001b8016e008f804c72a4002f9d000171147a800037002df5e54002b0022e0e8005f7bf00ba0002e228f500006e005be6588a3d20001b8016e00958061601b980ccf2f0a0015801170560ec25f887a800037002cf16588f4c0006e005b8023e0145ded45f805dea0000dc00cbccb2c47a400037002dc012b00abc03170196ed6740005cb9f500006e0055ebca800560045c259dea0000dc009bc5dde98000dc009b0040c0257a7b3a0002e77a8000370026ea2c77a2000370027c011300a9c031b020ac089303e9e3248000ba83231c000ec00bb9620017e319240005d41918a00076005d8031600f5ca9000be98c920002f98c70003b0026e3248000b9ab20002c008b0056ee8c6490001776630c000ec00af005fc01f30150c05a396319240005d419000160045802b78c64900017be6314000ec00af005fc01df8c920002f98c70003b0026e3248000ba8a0017801ff4f4002f00c8ee60c8005e004b8106f5007a0002e8f09580003b002eee88005f5007a0002ea28005f8b4784ab0001d801760091804f76cad000bc008fa7b516a00f4ac0001d8019f8b6284ab0001d801760091805577b7a0002ef4ac0001d8013f9963a550000ec00a30045c02af00c5c067ba7920002f0d4a770003b002eee88005f8d3c900017be69d4000ec00af005fc01dfa7920002f9a770003b0026e9e48000bcca0017801ff83504002f0025c038bbd000177dc5840001d80177add5000bc008fccb7ac20000ec009fc5bd60c00076004f8020e012fe14900017ce138001d8013785240005e4c0005800e600a1de8000bbd97000076004feec9000177a0002c006f004fc02d70183c0b3b04dcc201f0cdac50431e32cb04f = true :=
  graft (by decide) tree6 tree17

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree21 : PLift (check false 11 [0,1,0,1,0,2,0] 0x7163015b84082b7ef96c80b000003b002eef80001b80347100000dc028f00c0c037f00f9c0463a59ea4e38b27013a230001b801b600a1803672a4002f9a6f6740005dd98900006e0055e0be908880006e00598024601638065e01cfcb450009c0087eac642f6a2fc42240001b8016782fa42220001b8016600918051e017b806e76bba0002e798900006e0053eb550009c0087f2c682240001b801678b3a230001b801360081804cf7ef0c02e8000b900bbd10001b8018f108000dc023700a9c07bf0209c0c4bbb67b947844800037002dee88005f38e2d1e1118000dc00b70047c018fb69a00138010fdd8cc62d8a1118000dc00b70047c019bbdbd000177a240001b8013782d29c000760045801f60147805ee02a1c3e000370292c0abb07b8c1f4b = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree22 : PLift (check false 11 [0,1,0,1,0,2,1] 0x13c4b926a13bc90a26ca20002e8d0001bc4200037005fc01ff009ec02f700dce59000aef19348005779c8000ba4c44800037002cf5aa8004e0043f740027bdf5c40005c25000bf32d1c2220001b801660093804ce016780b972d1400270021f9a0013d6cf72e79120000dc00b39c4002bba0002fca0013e2d262230001b80166008d8046f6d3400270021f89bda803d000175088900006e0059c25a640006e00558050e0177806bf056e8000ba4c5800001d8016f7c0000de8c0001bc400003700b6c034f0307c0c87052eeb350009c0083 = true) := ⟨by decide +kernel⟩

private theorem tree20 : check false 12 [0,1,0,1,0,2] 0x2789724d427792144d9440005d1a000378840006e00bf803fe013d805ee01b9cb20015de3269000aef39000174988900006e0059eb550009c0087ee8004f7beb88000b84a0017e65a3844400037002cc01270099c02cf0172e5a28004e0043f340027ad9ee5cf2240001b801673880057740005f940027c5a4c44600037002cc011b008deda68004e0043f137b5007a0002ea11120000dc00b384b4c8000dc00ab00a1c02ef00d7e0add00017498b000003b002def80001bd18000378800006e016d8069e060f8190e0a5dd66a001380107c58c056e1020adfbe5b202c00000ec00bbbe00006e00d1c400003700a3c030300dfc03e70118e967a938e2c9c04e88c0006e006d8028600d9ca9000be69bd9d00017766240001b8015782fa42220001b8016600918058e01978073f2d1400270021fab190bda8bf108900006e0059e0be908880006e0059802460147805ee01b9daee8000b9e6240001b8014fad5400270021fcb1a08900006e0059e2ce88c0006e004d802060133dfbc300ba0002e402ef440006e0063c4200037008dc02a701efc08270312eed9ee51e1120000dc00b7ba20017ce38b47844600037002dc011f0063eda68004e0043f763318b62844600037002dc011f0066ef6f40005de8900006e004de0b4a70001d80116007d8051e017b80a870f8000dc0a4b02aec1ee307d2c245f = true :=
  graft (by decide) tree21.down tree22.down

private theorem tree4 : check false 13 [0,1,0,1,0] 0x4f12e49a84ef24289b288000ba340006f108000dc017f007fc027b00bdc0373964002bbc64d20015de720002e931120000dc00b3d6aa00138010fdd0009ef7d7100017094002fccb4708880006e00598024e01338059e02e5cb450009c0087e68004f5b3dcb9e44800037002ce71000aee8000bf28004f8b49888c0006e005980236011bdb4d0009c0087e26f6a00f40005d422240001b80167096990001b801560143805de01afc15ba0002e93160000076005bdf000037a300006f100000dc02db00d3c0c1f0321c14bbacd400270020f8b180adc20415bf7cb6405800001d801777c0000dc01a38800006e01478060601bf807ce0231d2cf5271c593809d118000dc00db0050c01b39520017cd37b3a0002eecc4800037002af05f4844400037002cc012300b1c032f00e7e5a28004e0043f563217b517e21120000dc00b3c17d21110000dc00b30048c028f00bdc0373b5dd000173cc48000370029f5aa8004e0043f96341120000dc00b3c59d118000dc009b0040c0267bf78601740005c805de88000dc00c78840006e011b8054e03df8104e0625ddb3dca3c2240001b8016f744002f9c7168f088c0006e005b8023e00c7db4d0009c0087eec66316c5088c0006e005b8023e00cddede8000bbd120000dc009bc1694e0003b0022c00fb00a3c02f70150e1f0001b81496055d83dc60fa5848bf694984002b87cb1c7cace0006e0059ce20015e35a48000be3e56500037002cc017f0077f89000ae54d6920002f8f959c000dc00b3e44002b963584000dc00ab00b7c035301f2c082b964002bcda9271000af1ad240005c679594000dc00b70060c01e39a4002ba6b4900017cd67000370025eb490001791c8000b0021c0153e46b490001718656300037002dc0183007cc05330164efdc6b490001719e56500037002dc01830078f05e6b38001b8012f8b4000de9e8005e00fbdcf6400270023c0563e06d5900017cd67000370025e71000af1ad240005f33594000dc00a7005cc01d3c179ace0006e004bd6920002f328005e007de0f8400270023c031be26af8001b8014e041b8114e0bd58300f30ce35a48000be3e400058010e00a9e35a48000bdf3594000dc00ab005dc01d7ad240005f359c000dc0097b0c60a00158014f7e80056015fdcf6400270023c07b7860ee35a48000b973594000dc00ab005dc01d7ad240005f359c000dc0097ad240005e0a0015801ef83e10009c008f00dce54c25e6b38001b8012f5a48000be3e400058010e00a9cb1ac20006e00558072602038149e0557cd35a48000be6b38001b8012f5a48000bc14002b003de0e8005e0189d35179ace0006e004bd6920002e128005e007ddd1ad240005dd9ac60006e0055802ee00f5808f6026dd822f5000ac00a7bb4002b027fea79200138011e0f19ea33bd90a649597d8000dc00b7004dc01b3e24002bd805d00017b60bf00006e0059cb1000befd000aef62208000bdb05f800037002cf32ed82fa0001b801660093805de01ab80c2fc080057e5c8000bdb05f800037002cf91000aee00f40005e0a0015e2ed82fb0001b80166008d804df6cda0015801177a800576bf40005ed82fc0001b80167acea0015801172c7176c17d8000dc00b30046c018fa7bfa0002f6c17e0000dc00b3a8bb28be40006e00598024e01698068e03c980ff60711f65d000ac0087bb6f5c245efc2332cb917d0000dc00b7004ac01a70083c028bb583b82fce2fc0001b801678bec0bec0006e0059802360141d3d84bfafc0001b80137517d117c8000dc00b30049c027b00bbc062b01a4c09d3adbd00017ccdf8000370029ee88005fc8e2d402ebec0006e00658026600d1db36800560045dfb82e162fc0001b801678b500bafb0001b801960099805377b3fa0002febf00006e004bc259602fa0001b8016e009580596019980d07057740005f337e0000dc00a7d675000ac008bc17ebf00006e004be2fd7d8000dc0097003fc024b83b807d00017f6580001d801377c0000dc01ef0098c076301f5c136b04f4c1e5beae7220015e3c648000b8d138a8001b8016e00c1803c7c4800574f1920002e344e2e0006e005bcb1000bee8f1920002e344e260006e005b8030600fb808660249f020015c3c648000be78b8001b8012fc8800578f1920002ea04e2a0006e005b8030600f1c25e78b8001b8012fc648000bcca0017801f78380800560049806472a78c900017cf17000370025f8c900017fe48000b0021c0153963c648000b973c44000dc00ab005dc01eb014ac059f0351c0da7e278c900017cf17000370025f8c900017094002f003ef0701000ac009300dee9a8bcf17000370025f8c9000171a2400058011600abdd1e3240005dd9e260006e0055802ee00f5809ae029bf23c648000ba8a0017801f78f1920002f7cf1500037002ac01770075f8c900017cf17000370025f9a1094002f002ae0e8005e0163c15000bc0707b1bc4002b0024c118bb803d000171147a800037002de588005f47440005c25000bf16228f4c0006e005b8023e0131ca9000be740005c451ea0000dc00b7d795000ac008b83a0017defc02e8000b88a3d40001b8016f996228f480006e005b802560185806e60333cbc2800560045c1583b097e21ea0000dc00b3c59623d30001b8016e008f805177b517e0177a8000370032f32cb11e90000dc00b7004ac02af00c5c065bb59d000172e7d40001b80157af2a00158011709677a8000370026f1777a6000370026c01030095e9ece8000b9dea0000dc009ba8b1de88000dc009f0044c02a700c6c082b0224c0fa78c920002ea0c8c70003b002ee588005f8c649000175064628001d8017600c5803d72a4002fa63248000be631c000ec009b8c920002e6ac8000b0022c015bba319240005dd98c30003b002bc017f007cc05430168e58c64900017506400058011600ade319240005ef98c50003b002bc017f0077e3248000be631c000ec009b8c920002ea28005e007fd3d000bc0323b983200178012e041bd401e8000ba3c2560000ec00bbba20017d401e8000ba8a0017e2d1e12ac00076005d80246013ddb2b4002f0023e9ed45a803d2b0000760067e2d8a12ac00076005d802460155dede8000bbd2b000076004fe658e9540003b0028c011700abc0317019ee9e48000bc3529dc000ec00bbba20017e34f240005ef9a750003b002bc017f0077e9e48000be69dc000ec009ba7920002f328005e007fe0d41000bc009700e2ef40005df7161000076005deb754002f0023f32deb080003b0027f16f5830001d8013e0083804bf85240005f384e00076004de1490001793000160039802877a0002ef65c0001d8013fbb240005de8000b001bc013f00b5c060f02cec13730807c336b1410c78cb2c13cf0df = true :=
  graft (by decide) tree5 tree20

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree23 : PLift (check false 13 [0,1,0,1,2] 0x1f99310009e3fb9410009e1feca88004f8f7240005f153b500033002bc01770075fcbcf6e000660049c7d00037e2b8200118012e012bcd3d88001980146031f80d3fd5a6a2f3db8001980127dc9000172548000b0021c014f8b00006e018b806ef1e4000de6ad880046004b80a772cf5a00066005181bd60723ce693dc900017cf6e000660049fb079400270027f8ae080046004b806374f23dc9000175b48000b0021c014fba3d9800198014e015580617ea1d50009c009f9ab6200118012e044be6f5a705e7b7000330024fb920002eb690001600438029fc8f66000660051806fe01efd47b920002eb690001600438029f8f7240005f33da800198014600b580397eb1dd0009c009fbeb7200118012e02c5f03d780019801460583816c7e81c50009c009fa568400230024c1667 = true) := ⟨by decide +kernel⟩

private theorem tree3 : check false 14 [0,1,0,1] 0x3f32620013c7f72820013c3fd9510009f1ee48000be2a76a000660057802ee00ebf979edc000cc00938fa0006fc570400230025c02579a7b1000330028c063f01a7fab4d45e7b7000330024fb920002e4a90001600438029f160000dc031700dde3c8001bcd5b10008c0097014ee59eb4000cc00a3037ac0e479cd27b920002f9edc000cc0093f60f28004e004ff15c10008c009700c6e9e47b920002eb690001600438029f747b3000330029c02ab00c2fd43aa00138013f356c400230025c0897cdeb4e0bcf6e000660049f7240005d6d20002c00870053f91ecc000cc00a300dfc03dfa8f7240005d6d20002c00870053f1ee48000be67b5000330028c016b0072fd63ba00138013f7d6e400230025c058be07af000330028c0b0702d8fd038a00138013f4ad080046004982ccf3c4b926a13bc90a26ca20002e8d0001bc4200037005fc01ff009ec02f700dce59000aef19348005779c8000ba4c44800037002cf5aa8004e0043f740027bdf5c40005c25000bf32d1c2220001b801660093804ce016780b972d1400270021f9a0013d6cf72e79120000dc00b39c4002bba0002fca0013e2d262230001b80166008d8046f6d3400270021f89bda803d000175088900006e0059c25a640006e00558050e0177806bf056e8000ba4c5800001d8016f7c0000de8c0001bc400003700b6c034f0307c0c87052eeb350009c0083e2c602b7081056fdf2d90160000076005ddf0000370068e200001b8051e0181806fe01f3808c74b3d49c7164e027446000370036c0143006ce548005f34dece8000bbb3120000dc00abc17d21110000dc00b30048c02c700cbc039f968a00138010fd58c85ed45f8844800037002cf05f4844400037002cc012300a3c02f700dced7740005cf3120000dc00a7d6aa00138010fe58d044800037002cf167446000370026c01030099efde1805d0001720177a2000370031e210001b8046e015380f7e04138189776cf728f08900006e005bdd1000be71c5a3c2230001b8016e008f8031f6d3400270021fbb198c5b142230001b8016e008f803377b7a0002ef448000370026f05a538000ec008b003ec028f00bdc054387c0006e0525815760f7183e96122fda5261000ae1f2c71f2b38001b8016738800578d6920002f8f9594000dc00b3005fc01dfe24002b9535a48000be3e56700037002cf91000ae58d6100037002ac02df00d4c07cb020ae59000af36a49c4002bc6b490001719e56500037002dc01830078e69000ae9ad240005f359c000dc0097ad240005e4720002c00870054f91ad240005c61958c000dc00b70060c01f3014cc0593bf71ad240005c679594000dc00b70060c01e3c179ace0006e004be2d00037a7a0017803ef73d90009c008f0158f81b5640005f359c000dc00979c4002bc6b4900017ccd65000370029c01730074f05e6b38001b8012f5a48000bcca0017801f783e10009c008f00c6f89abe0006e00538106e045382f560c03cc338d6920002f8f9000160043802a78d6920002f7cd6500037002ac01770075eb4900017cd67000370025ec3182800560053dfa00158057f73d90009c008f01ede183b8d6920002e5cd6500037002ac01770075eb4900017cd67000370025eb49000178280056007be0f8400270023c03739530979ace0006e004bd6920002f8f9000160043802a72c6b08001b8015601c98080e05278155f34d6920002f9ace0006e004bd6920002f05000ac00f783a0017806274d45e6b38001b8012f5a48000b84a0017801f7746b4900017766b18001b8015600bb803d6023d809b7608bd4002b0029eed000ac09ffa9e48004e004783c67a8cef642992565f600037002dc0137006cf89000af601740005ed82fc0001b801672c4002fbf4002bbd88820002f6c17e0000dc00b3ccbb60be80006e00598024e0177806ae030bf020015f9720002f6c17e0000dc00b3e44002bb803d0001782800578bb60bec0006e0059802360137db36800560045dea0015dafd00017b60bf00006e0059eb3a800560045cb1c5db05f600037002cc011b0063e9efe8000bdb05f800037002cea2eca2f90001b801660093805a601a380f2603fd81c47d974002b0021eedbd70917bf08ccb2e45f400037002dc012b0069c020f00a2ed60ee0bf38bf00006e0059e2fb02fb0001b80166008d805074f612febf00006e004dd45f445f200037002cc0127009ec02ef018ac06930274eb6f40005f337e0000dc00a7ba20017f238b500bafb0001b801960099803476cda0015801177ee0b858bf00006e0059e2d402ebec0006e006580266014ddecfe8000bfafc0001b8012f096580be80006e005b802560165806660341c15dd00017ccdf8000370029f59d4002b0022f05fafc0001b8012f8bf5f6000370025c00ff0092e0ee01f40005fd96000076004ddf000037007bc026301d8c07d704dac13d30796fab9c8800578f1920002e344e2a0006e005b8030600f1f120015d3c648000b8d138b8001b8016f2c4002fba3c648000b8d13898001b8016e00c1803ee021980927c0800570f1920002f9e2e0006e004bf220015e3c648000ba8138a8001b8016e00c1803c70979e2e0006e004bf1920002f328005e007de0e020015801260191ca9e3240005f3c5c000dc0097e3240005ff920002c00870054e58f1920002e5cf1100037002ac0177007ac052b0167c0d470369f89e3240005f3c5c000dc0097e3240005c25000bc00fbc1c04002b0024c037ba6a2f3c5c000dc0097e3240005c689000160045802af7478c900017767898001b8015600bb803d6026b80a6fc8f1920002ea28005e007de3c648000bdf3c54000dc00ab005dc01d7e3240005f3c5c000dc0097e68425000bc00ab83a00178058f054002f01c1ec6f1000ac00930462ee00f40005c451ea0000dc00b79620017d1d100017094002fc588a3d30001b8016e008f804c72a4002f9d000171147a800037002df5e54002b0022e0e8005f7bf00ba0002e228f500006e005be6588a3d20001b8016e00958061601b980ccf2f0a0015801170560ec25f887a800037002cf16588f4c0006e005b8023e0145ded45f805dea0000dc00cbccb2c47a400037002dc012b00abc03170196ed6740005cb9f500006e0055ebca800560045c259dea0000dc009bc5dde98000dc009b0040c0257a7b3a0002e77a8000370026ea2c77a2000370027c011300a9c031b020ac089303e9e3248000ba83231c000ec00bb9620017e319240005d41918a00076005d8031600f5ca9000be98c920002f98c70003b0026e3248000b9ab20002c008b0056ee8c6490001776630c000ec00af005fc01f30150c05a396319240005d419000160045802b78c64900017be6314000ec00af005fc01df8c920002f98c70003b0026e3248000ba8a0017801ff4f4002f00c8ee60c8005e004b8106f5007a0002e8f09580003b002eee88005f5007a0002ea28005f8b4784ab0001d801760091804f76cad000bc008fa7b516a00f4ac0001d8019f8b6284ab0001d801760091805577b7a0002ef4ac0001d8013f9963a550000ec00a30045c02af00c5c067ba7920002f0d4a770003b002eee88005f8d3c900017be69d4000ec00af005fc01dfa7920002f9a770003b0026e9e48000bcca0017801ff83504002f0025c038bbd000177dc5840001d80177add5000bc008fccb7ac20000ec009fc5bd60c00076004f8020e012fe14900017ce138001d8013785240005e4c0005800e600a1de8000bbd97000076004feec9000177a0002c006f004fc02d70183c0b3b04dcc201f0cdac50431e32cb04f3c37d2fef = true :=
  graft (by decide) tree4 tree23.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree28 : PLift (check false 10 [0,1,0,2,0,1,0,1] 0xa30 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree30 : PLift (check false 9 [0,1,0,2,0,1,0,2,0] 0x1838c84a8370900017a800360071d705c240005c5014b000198016600bd803e748003601f7d17242e120002f50006c00e3a8dc240005c3f14b000198016600bd803cfa51000171485be000660059d726740005800e60075d2600066019180dde03ade8e546e120002e8b8a58000cc00b3005ec01e7d288000ba542df00033002ceb93007a0002c00930042ed0006c032b96e3253010b7c000cc00b3aade8000b001bc00dbbd0001799c6560001d801772980007600f7808fe027fdec0003702e3c17db = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree31 : PLift (check false 9 [0,1,0,2,0,1,0,2,1] 0x6865060cd3612e06530000660055dc240005d2a00066007d804be0165e92606530000660055dc240005ea000d801c75c170900017b28be40006e0059802f600f9d2400066027d810fe0475e8c536eae06530000660055dc240005d2a00066007d804be0165e92606530000660055dc240005ea000d801c75c170900017bc0a58000cc00af005dc01efa4001b0137eb53242e120002f50006c00e3a8dc240005ece29600033002bc01770078f4a20002f7a16f800198015f854c803d00016004f8023749800198069e038b80f1fd0005c1097 = true) := ⟨by decide +kernel⟩

private theorem tree29 : check false 10 [0,1,0,2,0,1,0,2] 0x3432830669b0970329800033002aee120002e9500033003ec025f00b2f4930329800033002aee120002f50006c00e3ae0b848000bd945f200037002cc017b007ce9200033013ec087f023af4629b7570329800033002aee120002e9500033003ec025f00b2f4930329800033002aee120002f50006c00e3ae0b848000bde052c000660057802ee00f7d2000d809bf5a992170900017a800360071d46e120002f6714b000198015e00bb803c7a5100017bd0b7c000cc00afc2a6401e8000b0027c011ba4c000cc034f01c5c078fe8002e084be0e3212a0dc240005ea000d801c75c17090001714052c000660059802f600f9d2000d807df45c90b848000bd4001b0038ea3709000170fc52c000660059802f600f3e9440005c5216f80019801675c99d000160039801d7498001980646037780eb7a3951b848000ba2e29600033002cc017b0079f4a20002e950b7c000cc00b3ae4c01e8000b0024c010bb4001b00cae5b8c94c042df00033002ceab7a0002c006f0036ef40005e67195800076005dca60001d803de023f809ff7b0000dc0b8f05f6c1857 = true :=
  graft (by decide) tree30.down tree31.down

private theorem tree27 : check false 11 [0,1,0,2,0,1,0] 0xd0ca0c19a6c25c0ca60000cc00abb848000ba54000cc00fb0097c02cbd24c0ca60000cc00abb848000bd4001b0038eb82e120002f6517c8000dc00b3005ec01f3a48000cc04fb021fc08ebd18a6dd5c0ca60000cc00abb848000ba54000cc00fb0097c02cbd24c0ca60000cc00abb848000bd4001b0038eb82e120002f7814b000198015e00bb803df480036026fd6a6485c240005ea000d801c751b848000bd9c52c000660057802ee00f1e9440005ef42df00033002bf0a99007a0002c009f0046e930003300d3c071701e3fa000b8212f838c84a8370900017a800360071d705c240005c5014b000198016600bd803e748003601f7d17242e120002f50006c00e3a8dc240005c3f14b000198016600bd803cfa51000171485be000660059d726740005800e60075d2600066019180dde03ade8e546e120002e8b8a58000cc00b3005ec01e7d288000ba542df00033002ceb93007a0002c00930042ed0006c032b96e3253010b7c000cc00b3aade8000b001bc00dbbd0001799c6560001d801772980007600f7808fe027fdec0003702e3c17db0615e8c00033 = true :=
  graft (by decide) tree28.down tree29

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree32 : PLift (check false 11 [0,1,0,2,0,1,2] 0x18e978dfb84c0005d74530000660055e2000d803975b9931000178194c0001980157824000dc01ef0099e50006c0547ad0c8cc260002eba29800033002af10006c01cba6e4c40005e06530000660055dc240005d2a00066007d80566018fe03850000de9e0001bd240006600cd80f0e03ffe400170395e6b9012b65cc0005d74530000660055e2000d8039f5b9931000178194c0001980157709000174a80019801f60159806572800360309d0723334c0005d74530000660055e2000d8039f4dc988000bc0ca60000cc00abb848000ba54000cc00fb00acc031fd24c0ca60000cc00abb848000bd4001b0038eb82e120002e8d0001b801fe00bbd2400066023f814de056de8c536eae06530000660055dc240005d2a00066007d804be0165e92606530000660055dc240005ea000d801c75c170900017500a58000cc00af005dc01efa4001b0137eb53242e120002f50006c00e3a8dc240005d7f90ee00076005d8030600f7d17000370102c0483a3c000cc0da707e5c2003 = true) := ⟨by decide +kernel⟩

private theorem tree26 : check false 12 [0,1,0,2,0,1] 0x63a5e37ee13000175d14c000198015788003600e5d6e64c40005e06530000660055e0900037007bc026794001b0151eb43233098000bae8a60000cc00abc4001b0072e9b931000178194c0001980157709000174a80019801f601598063f80e1400037a780006f49000198033603c380fff90005c0e579ae404ad973000175d14c000198015788003600e7d6e64c40005e06530000660055dc240005d2a00066007d805660195ca000d80c2741c8ccd3000175d14c000198015788003600e7d372620002f0329800033002aee120002e9500033003ec02b300c7f4930329800033002aee120002f50006c00e3ae0b848000ba340006e007f802ef4900019808fe0537815b7a314dbab8194c0001980157709000174a80019801f6012f80597a498194c000198015770900017a800360071d705c240005d4029600033002bc0177007be90006c04dfad4c90b848000bd4001b0038ea3709000175fe43b8001d8017600c1803df45c000dc040b0120e8f000330369c1f970800f432830669b0970329800033002aee120002e9500033003ec025f00b2f4930329800033002aee120002f50006c00e3ae0b848000bd945f200037002cc017b007ce9200033013ec087f023af4629b7570329800033002aee120002e9500033003ec025f00b2f4930329800033002aee120002f50006c00e3ae0b848000bde052c000660057802ee00f7d2000d809bf5a992170900017a800360071d46e120002f6714b000198015e00bb803c7a5100017bd0b7c000cc00afc2a6401e8000b0027c011ba4c000cc034f01c5c078fe8002e084be0e3212a0dc240005ea000d801c75c17090001714052c000660059802f600f9d2000d807df45c90b848000bd4001b0038ea3709000170fc52c000660059802f600f3e9440005c5216f80019801675c99d000160039801d7498001980646037780eb7a3951b848000ba2e29600033002cc017b0079f4a20002e950b7c000cc00b3ae4c01e8000b0024c010bb4001b00cae5b8c94c042df00033002ceab7a0002c006f0036ef40005e67195800076005dca60001d803de023f809ff7b0000dc0b8f05f6c1857a30000cc3353 = true :=
  graft (by decide) tree27 tree32.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree33 : PLift (check false 12 [0,1,0,2,0,2] 0xab8 = true) := ⟨by decide +kernel⟩

private theorem tree25 : check false 13 [0,1,0,2,0] 0x15718e978dfb84c0005d74530000660055e2000d803975b9931000178194c0001980157824000dc01ef0099e50006c0547ad0c8cc260002eba29800033002af10006c01cba6e4c40005e06530000660055dc240005d2a00066007d80566018fe03850000de9e0001bd240006600cd80f0e03ffe400170395e6b9012b65cc0005d74530000660055e2000d8039f5b9931000178194c0001980157709000174a80019801f60159806572800360309d0723334c0005d74530000660055e2000d8039f4dc988000bc0ca60000cc00abb848000ba54000cc00fb00acc031fd24c0ca60000cc00abb848000bd4001b0038eb82e120002e8d0001b801fe00bbd2400066023f814de056de8c536eae06530000660055dc240005d2a00066007d804be0165e92606530000660055dc240005ea000d801c75c170900017500a58000cc00af005dc01efa4001b0137eb53242e120002f50006c00e3a8dc240005d7f90ee00076005d8030600f7d17000370102c0483a3c000cc0da707e5c2003d0ca0c19a6c25c0ca60000cc00abb848000ba54000cc00fb0097c02cbd24c0ca60000cc00abb848000bd4001b0038eb82e120002f6517c8000dc00b3005ec01f3a48000cc04fb021fc08ebd18a6dd5c0ca60000cc00abb848000ba54000cc00fb0097c02cbd24c0ca60000cc00abb848000bd4001b0038eb82e120002f7814b000198015e00bb803df480036026fd6a6485c240005ea000d801c751b848000bd9c52c000660057802ee00f1e9440005ef42df00033002bf0a99007a0002c009f0046e930003300d3c071701e3fa000b8212f838c84a8370900017a800360071d705c240005c5014b000198016600bd803e748003601f7d17242e120002f50006c00e3a8dc240005c3f14b000198016600bd803cfa51000171485be000660059d726740005800e60075d2600066019180dde03ade8e546e120002e8b8a58000cc00b3005ec01e7d288000ba542df00033002ceb93007a0002c00930042ed0006c032b96e3253010b7c000cc00b3aade8000b001bc00dbbd0001799c6560001d801772980007600f7808fe027fdec0003702e3c17db0615e8c000330cd4c62af = true :=
  graft (by decide) tree26 tree33.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree35 : PLift (check false 12 [0,1,0,2,1,0] 0x68441a2e51a88ef4501100017b600019d280006600bd803ee0139e904202cc0368000b002ac0127cb803d000177c4000de8c8001b8034fb480019d2200066023d80f5e0415e8a41d2e69a94bf806d000160057802573a0002f6c00033a50000cc015f00d2c03c7d208407a0002c00670038e0e8000bae8e48000cc00abc4001b0072eb732620002e9f985c000dc00b3e3c000cc01f3009ae50006c067bad0c8cb5640005d74724000660055ff60006600f7d3c32620002fe214c000198015f850000dc01f3009bf8c000330164c060bc8002e08d5d626405a825cc0005d74724000660055e2000d8039f5b9931000174fca60000cc00afe3c000cc01ef0099ff800033015be9c99196ac8000bae8e48000cc00abfec000cc01efbf72620002f0329800033002ae8e9000174a80019801fe015b8064fa49084a60000cc00afb848000ba340006e007ffc100037a48000cc035f025dc09f3e24000cc10970443f40013 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree36 : PLift (check false 12 [0,1,0,2,1,2] 0xcfc82e4ef213c92727fca0002e1d8000efcf0001b802ae00eb804af0f8000df6600033a38000cc0443012fc053b = true) := ⟨by decide +kernel⟩

private theorem tree34 : check false 13 [0,1,0,2,1] 0x19f905c9de427924e4ff940005c3b0001df9e000370055c01d70095e1f0001becc00067470001980886025f80a77a11068b946a23bd140440005ed8000674a00019802f600fb804e7a41080b300da0002c00ab0049f2e00f40005df100037a320006e00d3ed2000674880019808f603d781057a29074b9a6a52fe01b400058015e0095ce8000bdb0000ce94000330057c034b00f1f482101e8000b0019c00e383a0002eba39200033002af10006c01cbadcc988000ba7e61700037002cf8f00033007cc026b94001b019eeb43232d59000175d1c90001980157fd80019803df4f0c988000bf88530000660057e1400037007cc026fe30000cc05930182f2000b823575899016a0973000175d1c9000198015788003600e7d6e64c40005d3f29800033002bf8f00033007bc0267fe0000cc056fa726465ab20002eba39200033002affb00033007befdc988000bc0ca60000cc00aba3a40005d2a00066007f8056e0193e9242129800033002bee120002e8d0001b801fff04000de920003300d7c0977027cf89000330425c110fd0004c2c3f = true :=
  graft (by decide) tree35.down tree36.down

private theorem tree24 : check false 14 [0,1,0,2] 0xcfc82e4ef213c92727fca0002e1d8000efcf0001b802ae00eb804af0f8000df6600033a38000cc0443012fc053bd088345ca3511de8a0220002f6c00033a50000cc017b007dc0273d2084059806d0001600558024f97007a0002ef88001bd19000370069f6900033a44000cc047b01ebc082bd1483a5cd35297f00da0002c00af004ae740005ed8000674a00019802be01a58078fa41080f40005800ce0071c1d000175d1c9000198015788003600e5d6e64c40005d3f30b8001b80167c780019803e60135ca000d80cf75a19196ac8000bae8e48000cc00abfec000cc01efa7864c40005fc429800033002bf0a0001b803e60137f180006602c980c1790005c11abac4c80b504b98000bae8e48000cc00abc4001b0073eb732620002e9f94c000198015fc780019803de0133ff00006602b7d393232d59000175d1c90001980157fd80019803df7ee4c40005e06530000660055d1d20002e9500033003fc02b700c9f4921094c000198015f70900017468000dc00fff820006f4900019806be04bb813e7c4800198212e0887e80026161fd5c63a5e37ee13000175d14c000198015788003600e5d6e64c40005e06530000660055e0900037007bc026794001b0151eb43233098000bae8a60000cc00abc4001b0072e9b931000178194c0001980157709000174a80019801f601598063f80e1400037a780006f49000198033603c380fff90005c0e579ae404ad973000175d14c000198015788003600e7d6e64c40005e06530000660055dc240005d2a00066007d805660195ca000d80c2741c8ccd3000175d14c000198015788003600e7d372620002f0329800033002aee120002e9500033003ec02b300c7f4930329800033002aee120002f50006c00e3ae0b848000ba340006e007f802ef4900019808fe0537815b7a314dbab8194c0001980157709000174a80019801f6012f80597a498194c000198015770900017a800360071d705c240005d4029600033002bc0177007be90006c04dfad4c90b848000bd4001b0038ea3709000175fe43b8001d8017600c1803df45c000dc040b0120e8f000330369c1f970800f432830669b0970329800033002aee120002e9500033003ec025f00b2f4930329800033002aee120002f50006c00e3ae0b848000bd945f200037002cc017b007ce9200033013ec087f023af4629b7570329800033002aee120002e9500033003ec025f00b2f4930329800033002aee120002f50006c00e3ae0b848000bde052c000660057802ee00f7d2000d809bf5a992170900017a800360071d46e120002f6714b000198015e00bb803c7a5100017bd0b7c000cc00afc2a6401e8000b0027c011ba4c000cc034f01c5c078fe8002e084be0e3212a0dc240005ea000d801c75c17090001714052c000660059802f600f9d2000d807df45c90b848000bd4001b0038ea3709000170fc52c000660059802f600f3e9440005c5216f80019801675c99d000160039801d7498001980646037780eb7a3951b848000ba2e29600033002cc017b0079f4a20002e950b7c000cc00b3ae4c01e8000b0024c010bb4001b00cae5b8c94c042df00033002ceab7a0002c006f0036ef40005e67195800076005dca60001d803de023f809ff7b0000dc0b8f05f6c1857a30000cc335318abc6327 = true :=
  graft (by decide) tree25 tree34

private theorem tree2 : check false 15 [0,1,0] 0xcfc82e4ef213c92727fca0002e1d8000efcf0001b802ae00eb804af0f8000df6600033a38000cc0443012fc053bd088345ca3511de8a0220002f6c00033a50000cc017b007dc0273d2084059806d0001600558024f97007a0002ef88001bd19000370069f6900033a44000cc047b01ebc082bd1483a5cd35297f00da0002c00af004ae740005ed8000674a00019802be01a58078fa41080f40005800ce0071c1d000175d1c9000198015788003600e5d6e64c40005d3f30b8001b80167c780019803e60135ca000d80cf75a19196ac8000bae8e48000cc00abfec000cc01efa7864c40005fc429800033002bf0a0001b803e60137f180006602c980c1790005c11abac4c80b504b98000bae8e48000cc00abc4001b0073eb732620002e9f94c000198015fc780019803de0133ff00006602b7d393232d59000175d1c90001980157fd80019803df7ee4c40005e06530000660055d1d20002e9500033003fc02b700c9f4921094c000198015f70900017468000dc00fff820006f4900019806be04bb813e7c4800198212e0887e80026161fd5c63a5e37ee13000175d14c000198015788003600e5d6e64c40005e06530000660055e0900037007bc026794001b0151eb43233098000bae8a60000cc00abc4001b0072e9b931000178194c0001980157709000174a80019801f601598063f80e1400037a780006f49000198033603c380fff90005c0e579ae404ad973000175d14c000198015788003600e7d6e64c40005e06530000660055dc240005d2a00066007d805660195ca000d80c2741c8ccd3000175d14c000198015788003600e7d372620002f0329800033002aee120002e9500033003ec02b300c7f4930329800033002aee120002f50006c00e3ae0b848000ba340006e007f802ef4900019808fe0537815b7a314dbab8194c0001980157709000174a80019801f6012f80597a498194c000198015770900017a800360071d705c240005d4029600033002bc0177007be90006c04dfad4c90b848000bd4001b0038ea3709000175fe43b8001d8017600c1803df45c000dc040b0120e8f000330369c1f970800f432830669b0970329800033002aee120002e9500033003ec025f00b2f4930329800033002aee120002f50006c00e3ae0b848000bd945f200037002cc017b007ce9200033013ec087f023af4629b7570329800033002aee120002e9500033003ec025f00b2f4930329800033002aee120002f50006c00e3ae0b848000bde052c000660057802ee00f7d2000d809bf5a992170900017a800360071d46e120002f6714b000198015e00bb803c7a5100017bd0b7c000cc00afc2a6401e8000b0027c011ba4c000cc034f01c5c078fe8002e084be0e3212a0dc240005ea000d801c75c17090001714052c000660059802f600f9d2000d807df45c90b848000bd4001b0038ea3709000170fc52c000660059802f600f3e9440005c5216f80019801675c99d000160039801d7498001980646037780eb7a3951b848000ba2e29600033002cc017b0079f4a20002e950b7c000cc00b3ae4c01e8000b0024c010bb4001b00cae5b8c94c042df00033002ceab7a0002c006f0036ef40005e67195800076005dca60001d803de023f809ff7b0000dc0b8f05f6c1857a30000cc335318abc6327fcc988004f1fdca08004f0ff65440027c7b920002f8a9da800198015e00bb803afe5e7b7000330024e3e8001bf15c10008c00970095e69ec4000cc00a3018fc069fead35179edc000cc0093ee48000b92a400058010e00a7c580003700c5c03778f20006f356c400230025c053b967ad000330028c0deb0391e7349ee48000be7b7000330024fd83ca00138013fc570400230025c031ba791ee48000bada400058010e00a7dd1ecc000cc00a700aac030bf50ea8004e004fcd5b10008c00970225f37ad382f3db8001980127dc9000175b48000b0021c014fe47b3000330028c037f00f7ea3dc9000175b48000b0021c014fc7b920002f99ed4000cc00a3005ac01cbf58ee8004e004fdf5b90008c00970162f81ebc000cc00a302c1c0b63f40e28004e004fd2b420011801260b33cf12e49a84ef24289b288000ba340006f108000dc017f007fc027b00bdc0373964002bbc64d20015de720002e931120000dc00b3d6aa00138010fdd0009ef7d7100017094002fccb4708880006e00598024e01338059e02e5cb450009c0087e68004f5b3dcb9e44800037002ce71000aee8000bf28004f8b49888c0006e005980236011bdb4d0009c0087e26f6a00f40005d422240001b80167096990001b801560143805de01afc15ba0002e93160000076005bdf000037a300006f100000dc02db00d3c0c1f0321c14bbacd400270020f8b180adc20415bf7cb6405800001d801777c0000dc01a38800006e01478060601bf807ce0231d2cf5271c593809d118000dc00db0050c01b39520017cd37b3a0002eecc4800037002af05f4844400037002cc012300b1c032f00e7e5a28004e0043f563217b517e21120000dc00b3c17d21110000dc00b30048c028f00bdc0373b5dd000173cc48000370029f5aa8004e0043f96341120000dc00b3c59d118000dc009b0040c0267bf78601740005c805de88000dc00c78840006e011b8054e03df8104e0625ddb3dca3c2240001b8016f744002f9c7168f088c0006e005b8023e00c7db4d0009c0087eec66316c5088c0006e005b8023e00cddede8000bbd120000dc009bc1694e0003b0022c00fb00a3c02f70150e1f0001b81496055d83dc60fa5848bf694984002b87cb1c7cace0006e0059ce20015e35a48000be3e56500037002cc017f0077f89000ae54d6920002f8f959c000dc00b3e44002b963584000dc00ab00b7c035301f2c082b964002bcda9271000af1ad240005c679594000dc00b70060c01e39a4002ba6b4900017cd67000370025eb490001791c8000b0021c0153e46b490001718656300037002dc0183007cc05330164efdc6b490001719e56500037002dc01830078f05e6b38001b8012f8b4000de9e8005e00fbdcf6400270023c0563e06d5900017cd67000370025e71000af1ad240005f33594000dc00a7005cc01d3c179ace0006e004bd6920002f328005e007de0f8400270023c031be26af8001b8014e041b8114e0bd58300f30ce35a48000be3e400058010e00a9e35a48000bdf3594000dc00ab005dc01d7ad240005f359c000dc0097b0c60a00158014f7e80056015fdcf6400270023c07b7860ee35a48000b973594000dc00ab005dc01d7ad240005f359c000dc0097ad240005e0a0015801ef83e10009c008f00dce54c25e6b38001b8012f5a48000be3e400058010e00a9cb1ac20006e00558072602038149e0557cd35a48000be6b38001b8012f5a48000bc14002b003de0e8005e0189d35179ace0006e004bd6920002e128005e007ddd1ad240005dd9ac60006e0055802ee00f5808f6026dd822f5000ac00a7bb4002b027fea79200138011e0f19ea33bd90a649597d8000dc00b7004dc01b3e24002bd805d00017b60bf00006e0059cb1000befd000aef62208000bdb05f800037002cf32ed82fa0001b801660093805de01ab80c2fc080057e5c8000bdb05f800037002cf91000aee00f40005e0a0015e2ed82fb0001b80166008d804df6cda0015801177a800576bf40005ed82fc0001b80167acea0015801172c7176c17d8000dc00b30046c018fa7bfa0002f6c17e0000dc00b3a8bb28be40006e00598024e01698068e03c980ff60711f65d000ac0087bb6f5c245efc2332cb917d0000dc00b7004ac01a70083c028bb583b82fce2fc0001b801678bec0bec0006e0059802360141d3d84bfafc0001b80137517d117c8000dc00b30049c027b00bbc062b01a4c09d3adbd00017ccdf8000370029ee88005fc8e2d402ebec0006e00658026600d1db36800560045dfb82e162fc0001b801678b500bafb0001b801960099805377b3fa0002febf00006e004bc259602fa0001b8016e009580596019980d07057740005f337e0000dc00a7d675000ac008bc17ebf00006e004be2fd7d8000dc0097003fc024b83b807d00017f6580001d801377c0000dc01ef0098c076301f5c136b04f4c1e5beae7220015e3c648000b8d138a8001b8016e00c1803c7c4800574f1920002e344e2e0006e005bcb1000bee8f1920002e344e260006e005b8030600fb808660249f020015c3c648000be78b8001b8012fc8800578f1920002ea04e2a0006e005b8030600f1c25e78b8001b8012fc648000bcca0017801f78380800560049806472a78c900017cf17000370025f8c900017fe48000b0021c0153963c648000b973c44000dc00ab005dc01eb014ac059f0351c0da7e278c900017cf17000370025f8c900017094002f003ef0701000ac009300dee9a8bcf17000370025f8c9000171a2400058011600abdd1e3240005dd9e260006e0055802ee00f5809ae029bf23c648000ba8a0017801f78f1920002f7cf1500037002ac01770075f8c900017cf17000370025f9a1094002f002ae0e8005e0163c15000bc0707b1bc4002b0024c118bb803d000171147a800037002de588005f47440005c25000bf16228f4c0006e005b8023e0131ca9000be740005c451ea0000dc00b7d795000ac008b83a0017defc02e8000b88a3d40001b8016f996228f480006e005b802560185806e60333cbc2800560045c1583b097e21ea0000dc00b3c59623d30001b8016e008f805177b517e0177a8000370032f32cb11e90000dc00b7004ac02af00c5c065bb59d000172e7d40001b80157af2a00158011709677a8000370026f1777a6000370026c01030095e9ece8000b9dea0000dc009ba8b1de88000dc009f0044c02a700c6c082b0224c0fa78c920002ea0c8c70003b002ee588005f8c649000175064628001d8017600c5803d72a4002fa63248000be631c000ec009b8c920002e6ac8000b0022c015bba319240005dd98c30003b002bc017f007cc05430168e58c64900017506400058011600ade319240005ef98c50003b002bc017f0077e3248000be631c000ec009b8c920002ea28005e007fd3d000bc0323b983200178012e041bd401e8000ba3c2560000ec00bbba20017d401e8000ba8a0017e2d1e12ac00076005d80246013ddb2b4002f0023e9ed45a803d2b0000760067e2d8a12ac00076005d802460155dede8000bbd2b000076004fe658e9540003b0028c011700abc0317019ee9e48000bc3529dc000ec00bbba20017e34f240005ef9a750003b002bc017f0077e9e48000be69dc000ec009ba7920002f328005e007fe0d41000bc009700e2ef40005df7161000076005deb754002f0023f32deb080003b0027f16f5830001d8013e0083804bf85240005f384e00076004de1490001793000160039802877a0002ef65c0001d8013fbb240005de8000b001bc013f00b5c060f02cec13730807c336b1410c78cb2c13cf0df4bfbd560b = true :=
  graft (by decide) tree3 tree24

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree37 : PLift (check false 15 [0,1,2] 0x12090f132494c75139713b24db18c261f140005800b6006dca58001d803b6012dec30003700d5c03d38760006e026580a8fb30002f018dc06af = true) := ⟨by decide +kernel⟩

private theorem tree1 : check false 16 [0,1] 0x48243c4c92531d44e5c4ec936c630987c500016002d801b72960007600ed804b7b0c000dc035700f4e1d8001b8099602a3ecc000bc063701abf3f20b93bc84f249c9ff28000b8760003bf3c0006e00ab803ae012bc3e00037d98000ce8e000330110c04bf014ef4220d1728d4477a28088000bdb0000ce9400033005ec01f7009cf4821016601b40005801560093e5c01e8000bbe20006f464000dc01a7da4000ce9100033011ec07af020af4520e9734d4a5fc0368000b002bc012b9d00017b600019d280006600af8069601e3e904203d000160033801c70740005d74724000660055e2000d803975b9931000174fcc2e0006e0059f1e0006600f9804d7280036033dd686465ab20002eba39200033002affb00033007be9e193100017f10a60000cc00afc280006e00f9804dfc60001980b260305e40017046aeb13202d412e60002eba39200033002af10006c01cfadcc988000ba7e530000660057f1e0006600f7804cffc0001980adf4e4c8cb5640005d74724000660055ff60006600f7dfb931000178194c00019801574748000ba54000cc00ff00adc0327d24842530000660057dc240005d1a00037003ffe08001bd240006601af812ee04f9f1200066084b8221fa00098587f5718e978dfb84c0005d74530000660055e2000d803975b9931000178194c0001980157824000dc01ef0099e50006c0547ad0c8cc260002eba29800033002af10006c01cba6e4c40005e06530000660055dc240005d2a00066007d80566018fe03850000de9e0001bd240006600cd80f0e03ffe400170395e6b9012b65cc0005d74530000660055e2000d8039f5b9931000178194c0001980157709000174a80019801f60159806572800360309d0723334c0005d74530000660055e2000d8039f4dc988000bc0ca60000cc00abb848000ba54000cc00fb00acc031fd24c0ca60000cc00abb848000bd4001b0038eb82e120002e8d0001b801fe00bbd2400066023f814de056de8c536eae06530000660055dc240005d2a00066007d804be0165e92606530000660055dc240005ea000d801c75c170900017500a58000cc00af005dc01efa4001b0137eb53242e120002f50006c00e3a8dc240005d7f90ee00076005d8030600f7d17000370102c0483a3c000cc0da707e5c2003d0ca0c19a6c25c0ca60000cc00abb848000ba54000cc00fb0097c02cbd24c0ca60000cc00abb848000bd4001b0038eb82e120002f6517c8000dc00b3005ec01f3a48000cc04fb021fc08ebd18a6dd5c0ca60000cc00abb848000ba54000cc00fb0097c02cbd24c0ca60000cc00abb848000bd4001b0038eb82e120002f7814b000198015e00bb803df480036026fd6a6485c240005ea000d801c751b848000bd9c52c000660057802ee00f1e9440005ef42df00033002bf0a99007a0002c009f0046e930003300d3c071701e3fa000b8212f838c84a8370900017a800360071d705c240005c5014b000198016600bd803e748003601f7d17242e120002f50006c00e3a8dc240005c3f14b000198016600bd803cfa51000171485be000660059d726740005800e60075d2600066019180dde03ade8e546e120002e8b8a58000cc00b3005ec01e7d288000ba542df00033002ceb93007a0002c00930042ed0006c032b96e3253010b7c000cc00b3aade8000b001bc00dbbd0001799c6560001d801772980007600f7808fe027fdec0003702e3c17db0615e8c000330cd4c62af18c9ff32620013c7f72820013c3fd9510009f1ee48000be2a76a000660057802ee00ebf979edc000cc00938fa0006fc570400230025c02579a7b1000330028c063f01a7fab4d45e7b7000330024fb920002e4a90001600438029f160000dc031700dde3c8001bcd5b10008c0097014ee59eb4000cc00a3037ac0e479cd27b920002f9edc000cc0093f60f28004e004ff15c10008c009700c6e9e47b920002eb690001600438029f747b3000330029c02ab00c2fd43aa00138013f356c400230025c0897cdeb4e0bcf6e000660049f7240005d6d20002c00870053f91ecc000cc00a300dfc03dfa8f7240005d6d20002c00870053f1ee48000be67b5000330028c016b0072fd63ba00138013f7d6e400230025c058be07af000330028c0b0702d8fd038a00138013f4ad080046004982ccf3c4b926a13bc90a26ca20002e8d0001bc4200037005fc01ff009ec02f700dce59000aef19348005779c8000ba4c44800037002cf5aa8004e0043f740027bdf5c40005c25000bf32d1c2220001b801660093804ce016780b972d1400270021f9a0013d6cf72e79120000dc00b39c4002bba0002fca0013e2d262230001b80166008d8046f6d3400270021f89bda803d000175088900006e0059c25a640006e00558050e0177806bf056e8000ba4c5800001d8016f7c0000de8c0001bc400003700b6c034f0307c0c87052eeb350009c0083e2c602b7081056fdf2d90160000076005ddf0000370068e200001b8051e0181806fe01f3808c74b3d49c7164e027446000370036c0143006ce548005f34dece8000bbb3120000dc00abc17d21110000dc00b30048c02c700cbc039f968a00138010fd58c85ed45f8844800037002cf05f4844400037002cc012300a3c02f700dced7740005cf3120000dc00a7d6aa00138010fe58d044800037002cf167446000370026c01030099efde1805d0001720177a2000370031e210001b8046e015380f7e04138189776cf728f08900006e005bdd1000be71c5a3c2230001b8016e008f8031f6d3400270021fbb198c5b142230001b8016e008f803377b7a0002ef448000370026f05a538000ec008b003ec028f00bdc054387c0006e0525815760f7183e96122fda5261000ae1f2c71f2b38001b8016738800578d6920002f8f9594000dc00b3005fc01dfe24002b9535a48000be3e56700037002cf91000ae58d6100037002ac02df00d4c07cb020ae59000af36a49c4002bc6b490001719e56500037002dc01830078e69000ae9ad240005f359c000dc0097ad240005e4720002c00870054f91ad240005c61958c000dc00b70060c01f3014cc0593bf71ad240005c679594000dc00b70060c01e3c179ace0006e004be2d00037a7a0017803ef73d90009c008f0158f81b5640005f359c000dc00979c4002bc6b4900017ccd65000370029c01730074f05e6b38001b8012f5a48000bcca0017801f783e10009c008f00c6f89abe0006e00538106e045382f560c03cc338d6920002f8f9000160043802a78d6920002f7cd6500037002ac01770075eb4900017cd67000370025ec3182800560053dfa00158057f73d90009c008f01ede183b8d6920002e5cd6500037002ac01770075eb4900017cd67000370025eb49000178280056007be0f8400270023c03739530979ace0006e004bd6920002f8f9000160043802a72c6b08001b8015601c98080e05278155f34d6920002f9ace0006e004bd6920002f05000ac00f783a0017806274d45e6b38001b8012f5a48000b84a0017801f7746b4900017766b18001b8015600bb803d6023d809b7608bd4002b0029eed000ac09ffa9e48004e004783c67a8cef642992565f600037002dc0137006cf89000af601740005ed82fc0001b801672c4002fbf4002bbd88820002f6c17e0000dc00b3ccbb60be80006e00598024e0177806ae030bf020015f9720002f6c17e0000dc00b3e44002bb803d0001782800578bb60bec0006e0059802360137db36800560045dea0015dafd00017b60bf00006e0059eb3a800560045cb1c5db05f600037002cc011b0063e9efe8000bdb05f800037002cea2eca2f90001b801660093805a601a380f2603fd81c47d974002b0021eedbd70917bf08ccb2e45f400037002dc012b0069c020f00a2ed60ee0bf38bf00006e0059e2fb02fb0001b80166008d805074f612febf00006e004dd45f445f200037002cc0127009ec02ef018ac06930274eb6f40005f337e0000dc00a7ba20017f238b500bafb0001b801960099803476cda0015801177ee0b858bf00006e0059e2d402ebec0006e006580266014ddecfe8000bfafc0001b8012f096580be80006e005b802560165806660341c15dd00017ccdf8000370029f59d4002b0022f05fafc0001b8012f8bf5f6000370025c00ff0092e0ee01f40005fd96000076004ddf000037007bc026301d8c07d704dac13d30796fab9c8800578f1920002e344e2a0006e005b8030600f1f120015d3c648000b8d138b8001b8016f2c4002fba3c648000b8d13898001b8016e00c1803ee021980927c0800570f1920002f9e2e0006e004bf220015e3c648000ba8138a8001b8016e00c1803c70979e2e0006e004bf1920002f328005e007de0e020015801260191ca9e3240005f3c5c000dc0097e3240005ff920002c00870054e58f1920002e5cf1100037002ac0177007ac052b0167c0d470369f89e3240005f3c5c000dc0097e3240005c25000bc00fbc1c04002b0024c037ba6a2f3c5c000dc0097e3240005c689000160045802af7478c900017767898001b8015600bb803d6026b80a6fc8f1920002ea28005e007de3c648000bdf3c54000dc00ab005dc01d7e3240005f3c5c000dc0097e68425000bc00ab83a00178058f054002f01c1ec6f1000ac00930462ee00f40005c451ea0000dc00b79620017d1d100017094002fc588a3d30001b8016e008f804c72a4002f9d000171147a800037002df5e54002b0022e0e8005f7bf00ba0002e228f500006e005be6588a3d20001b8016e00958061601b980ccf2f0a0015801170560ec25f887a800037002cf16588f4c0006e005b8023e0145ded45f805dea0000dc00cbccb2c47a400037002dc012b00abc03170196ed6740005cb9f500006e0055ebca800560045c259dea0000dc009bc5dde98000dc009b0040c0257a7b3a0002e77a8000370026ea2c77a2000370027c011300a9c031b020ac089303e9e3248000ba83231c000ec00bb9620017e319240005d41918a00076005d8031600f5ca9000be98c920002f98c70003b0026e3248000b9ab20002c008b0056ee8c6490001776630c000ec00af005fc01f30150c05a396319240005d419000160045802b78c64900017be6314000ec00af005fc01df8c920002f98c70003b0026e3248000ba8a0017801ff4f4002f00c8ee60c8005e004b8106f5007a0002e8f09580003b002eee88005f5007a0002ea28005f8b4784ab0001d801760091804f76cad000bc008fa7b516a00f4ac0001d8019f8b6284ab0001d801760091805577b7a0002ef4ac0001d8013f9963a550000ec00a30045c02af00c5c067ba7920002f0d4a770003b002eee88005f8d3c900017be69d4000ec00af005fc01dfa7920002f9a770003b0026e9e48000bcca0017801ff83504002f0025c038bbd000177dc5840001d80177add5000bc008fccb7ac20000ec009fc5bd60c00076004f8020e012fe14900017ce138001d8013785240005e4c0005800e600a1de8000bbd97000076004feec9000177a0002c006f004fc02d70183c0b3b04dcc201f0cdac50431e32cb04f3c37d2fef5582debf3 = true :=
  graft (by decide) tree2 tree37.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree38 : PLift (check false 16 [0,2] 0x3f0 = true) := ⟨by decide +kernel⟩

private theorem tree0 : check false 17 [0] 0x7e12090f132494c75139713b24db18c261f140005800b6006dca58001d803b6012dec30003700d5c03d38760006e026580a8fb30002f018dc06afcfc82e4ef213c92727fca0002e1d8000efcf0001b802ae00eb804af0f8000df6600033a38000cc0443012fc053bd088345ca3511de8a0220002f6c00033a50000cc017b007dc0273d2084059806d0001600558024f97007a0002ef88001bd19000370069f6900033a44000cc047b01ebc082bd1483a5cd35297f00da0002c00af004ae740005ed8000674a00019802be01a58078fa41080f40005800ce0071c1d000175d1c9000198015788003600e5d6e64c40005d3f30b8001b80167c780019803e60135ca000d80cf75a19196ac8000bae8e48000cc00abfec000cc01efa7864c40005fc429800033002bf0a0001b803e60137f180006602c980c1790005c11abac4c80b504b98000bae8e48000cc00abc4001b0073eb732620002e9f94c000198015fc780019803de0133ff00006602b7d393232d59000175d1c90001980157fd80019803df7ee4c40005e06530000660055d1d20002e9500033003fc02b700c9f4921094c000198015f70900017468000dc00fff820006f4900019806be04bb813e7c4800198212e0887e80026161fd5c63a5e37ee13000175d14c000198015788003600e5d6e64c40005e06530000660055e0900037007bc026794001b0151eb43233098000bae8a60000cc00abc4001b0072e9b931000178194c0001980157709000174a80019801f601598063f80e1400037a780006f49000198033603c380fff90005c0e579ae404ad973000175d14c000198015788003600e7d6e64c40005e06530000660055dc240005d2a00066007d805660195ca000d80c2741c8ccd3000175d14c000198015788003600e7d372620002f0329800033002aee120002e9500033003ec02b300c7f4930329800033002aee120002f50006c00e3ae0b848000ba340006e007f802ef4900019808fe0537815b7a314dbab8194c0001980157709000174a80019801f6012f80597a498194c000198015770900017a800360071d705c240005d4029600033002bc0177007be90006c04dfad4c90b848000bd4001b0038ea3709000175fe43b8001d8017600c1803df45c000dc040b0120e8f000330369c1f970800f432830669b0970329800033002aee120002e9500033003ec025f00b2f4930329800033002aee120002f50006c00e3ae0b848000bd945f200037002cc017b007ce9200033013ec087f023af4629b7570329800033002aee120002e9500033003ec025f00b2f4930329800033002aee120002f50006c00e3ae0b848000bde052c000660057802ee00f7d2000d809bf5a992170900017a800360071d46e120002f6714b000198015e00bb803c7a5100017bd0b7c000cc00afc2a6401e8000b0027c011ba4c000cc034f01c5c078fe8002e084be0e3212a0dc240005ea000d801c75c17090001714052c000660059802f600f9d2000d807df45c90b848000bd4001b0038ea3709000170fc52c000660059802f600f3e9440005c5216f80019801675c99d000160039801d7498001980646037780eb7a3951b848000ba2e29600033002cc017b0079f4a20002e950b7c000cc00b3ae4c01e8000b0024c010bb4001b00cae5b8c94c042df00033002ceab7a0002c006f0036ef40005e67195800076005dca60001d803de023f809ff7b0000dc0b8f05f6c1857a30000cc335318abc6327fcc988004f1fdca08004f0ff65440027c7b920002f8a9da800198015e00bb803afe5e7b7000330024e3e8001bf15c10008c00970095e69ec4000cc00a3018fc069fead35179edc000cc0093ee48000b92a400058010e00a7c580003700c5c03778f20006f356c400230025c053b967ad000330028c0deb0391e7349ee48000be7b7000330024fd83ca00138013fc570400230025c031ba791ee48000bada400058010e00a7dd1ecc000cc00a700aac030bf50ea8004e004fcd5b10008c00970225f37ad382f3db8001980127dc9000175b48000b0021c014fe47b3000330028c037f00f7ea3dc9000175b48000b0021c014fc7b920002f99ed4000cc00a3005ac01cbf58ee8004e004fdf5b90008c00970162f81ebc000cc00a302c1c0b63f40e28004e004fd2b420011801260b33cf12e49a84ef24289b288000ba340006f108000dc017f007fc027b00bdc0373964002bbc64d20015de720002e931120000dc00b3d6aa00138010fdd0009ef7d7100017094002fccb4708880006e00598024e01338059e02e5cb450009c0087e68004f5b3dcb9e44800037002ce71000aee8000bf28004f8b49888c0006e005980236011bdb4d0009c0087e26f6a00f40005d422240001b80167096990001b801560143805de01afc15ba0002e93160000076005bdf000037a300006f100000dc02db00d3c0c1f0321c14bbacd400270020f8b180adc20415bf7cb6405800001d801777c0000dc01a38800006e01478060601bf807ce0231d2cf5271c593809d118000dc00db0050c01b39520017cd37b3a0002eecc4800037002af05f4844400037002cc012300b1c032f00e7e5a28004e0043f563217b517e21120000dc00b3c17d21110000dc00b30048c028f00bdc0373b5dd000173cc48000370029f5aa8004e0043f96341120000dc00b3c59d118000dc009b0040c0267bf78601740005c805de88000dc00c78840006e011b8054e03df8104e0625ddb3dca3c2240001b8016f744002f9c7168f088c0006e005b8023e00c7db4d0009c0087eec66316c5088c0006e005b8023e00cddede8000bbd120000dc009bc1694e0003b0022c00fb00a3c02f70150e1f0001b81496055d83dc60fa5848bf694984002b87cb1c7cace0006e0059ce20015e35a48000be3e56500037002cc017f0077f89000ae54d6920002f8f959c000dc00b3e44002b963584000dc00ab00b7c035301f2c082b964002bcda9271000af1ad240005c679594000dc00b70060c01e39a4002ba6b4900017cd67000370025eb490001791c8000b0021c0153e46b490001718656300037002dc0183007cc05330164efdc6b490001719e56500037002dc01830078f05e6b38001b8012f8b4000de9e8005e00fbdcf6400270023c0563e06d5900017cd67000370025e71000af1ad240005f33594000dc00a7005cc01d3c179ace0006e004bd6920002f328005e007de0f8400270023c031be26af8001b8014e041b8114e0bd58300f30ce35a48000be3e400058010e00a9e35a48000bdf3594000dc00ab005dc01d7ad240005f359c000dc0097b0c60a00158014f7e80056015fdcf6400270023c07b7860ee35a48000b973594000dc00ab005dc01d7ad240005f359c000dc0097ad240005e0a0015801ef83e10009c008f00dce54c25e6b38001b8012f5a48000be3e400058010e00a9cb1ac20006e00558072602038149e0557cd35a48000be6b38001b8012f5a48000bc14002b003de0e8005e0189d35179ace0006e004bd6920002e128005e007ddd1ad240005dd9ac60006e0055802ee00f5808f6026dd822f5000ac00a7bb4002b027fea79200138011e0f19ea33bd90a649597d8000dc00b7004dc01b3e24002bd805d00017b60bf00006e0059cb1000befd000aef62208000bdb05f800037002cf32ed82fa0001b801660093805de01ab80c2fc080057e5c8000bdb05f800037002cf91000aee00f40005e0a0015e2ed82fb0001b80166008d804df6cda0015801177a800576bf40005ed82fc0001b80167acea0015801172c7176c17d8000dc00b30046c018fa7bfa0002f6c17e0000dc00b3a8bb28be40006e00598024e01698068e03c980ff60711f65d000ac0087bb6f5c245efc2332cb917d0000dc00b7004ac01a70083c028bb583b82fce2fc0001b801678bec0bec0006e0059802360141d3d84bfafc0001b80137517d117c8000dc00b30049c027b00bbc062b01a4c09d3adbd00017ccdf8000370029ee88005fc8e2d402ebec0006e00658026600d1db36800560045dfb82e162fc0001b801678b500bafb0001b801960099805377b3fa0002febf00006e004bc259602fa0001b8016e009580596019980d07057740005f337e0000dc00a7d675000ac008bc17ebf00006e004be2fd7d8000dc0097003fc024b83b807d00017f6580001d801377c0000dc01ef0098c076301f5c136b04f4c1e5beae7220015e3c648000b8d138a8001b8016e00c1803c7c4800574f1920002e344e2e0006e005bcb1000bee8f1920002e344e260006e005b8030600fb808660249f020015c3c648000be78b8001b8012fc8800578f1920002ea04e2a0006e005b8030600f1c25e78b8001b8012fc648000bcca0017801f78380800560049806472a78c900017cf17000370025f8c900017fe48000b0021c0153963c648000b973c44000dc00ab005dc01eb014ac059f0351c0da7e278c900017cf17000370025f8c900017094002f003ef0701000ac009300dee9a8bcf17000370025f8c9000171a2400058011600abdd1e3240005dd9e260006e0055802ee00f5809ae029bf23c648000ba8a0017801f78f1920002f7cf1500037002ac01770075f8c900017cf17000370025f9a1094002f002ae0e8005e0163c15000bc0707b1bc4002b0024c118bb803d000171147a800037002de588005f47440005c25000bf16228f4c0006e005b8023e0131ca9000be740005c451ea0000dc00b7d795000ac008b83a0017defc02e8000b88a3d40001b8016f996228f480006e005b802560185806e60333cbc2800560045c1583b097e21ea0000dc00b3c59623d30001b8016e008f805177b517e0177a8000370032f32cb11e90000dc00b7004ac02af00c5c065bb59d000172e7d40001b80157af2a00158011709677a8000370026f1777a6000370026c01030095e9ece8000b9dea0000dc009ba8b1de88000dc009f0044c02a700c6c082b0224c0fa78c920002ea0c8c70003b002ee588005f8c649000175064628001d8017600c5803d72a4002fa63248000be631c000ec009b8c920002e6ac8000b0022c015bba319240005dd98c30003b002bc017f007cc05430168e58c64900017506400058011600ade319240005ef98c50003b002bc017f0077e3248000be631c000ec009b8c920002ea28005e007fd3d000bc0323b983200178012e041bd401e8000ba3c2560000ec00bbba20017d401e8000ba8a0017e2d1e12ac00076005d80246013ddb2b4002f0023e9ed45a803d2b0000760067e2d8a12ac00076005d802460155dede8000bbd2b000076004fe658e9540003b0028c011700abc0317019ee9e48000bc3529dc000ec00bbba20017e34f240005ef9a750003b002bc017f0077e9e48000be69dc000ec009ba7920002f328005e007fe0d41000bc009700e2ef40005df7161000076005deb754002f0023f32deb080003b0027f16f5830001d8013e0083804bf85240005f384e00076004de1490001793000160039802877a0002ef65c0001d8013fbb240005de8000b001bc013f00b5c060f02cec13730807c336b1410c78cb2c13cf0df4bfbd560b7afcdf35f = true :=
  graft (by decide) tree1 tree38.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree39 : PLift (check false 17 [1] 0x120 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree40 : PLift (check false 17 [2] 0x90 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree49 : PLift (check true 9 [0,1,0,1,0,1,0,1,0] 0x11160ac1d84bf10f500006e0059e2cc31e98000dc00b70047c028bbda8b3003bd40001b80197996618f480006e005b8025601578062e032ddae8584bdea0000dc008fc5fbd30001b8012e007f8048f4f7d2def500006e004dd45d6f440006e004f802260133805b602ed80c8606abcbd8000b96a0017cb1000be568005f2a4002f94a0017cb2c7308005f8c0ec0005d4987e0003b002bc01770075e9ecb98000be6200000ec009ba8b9d000160039801ce0145805fe030180cc75969ed45e9580003b0024f16ce09560003b002ec0123009bef7d2fd2b000076004de65c69540003b0028c0117009ac02d3017eeeec0005dd5000bee88005f734002fb6ecc0005f346000076004de65be8000b001cc00e700a2c02ebd0b997ac20000ec0093c58b5830001d8014e0087804b7bf60002f7a8005fac1a0002c00770035fd2c1b2e0000ec00a781d8000bf68000b001cc013b00a6c04ef0200c0d530501c1db7 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree50 : PLift (check true 9 [0,1,0,1,0,1,0,1,1] 0x73b00017ca80057c880057c680057c480057c280057c080057be80057de269c8005f4f2bbd4002fd6ba0002c00730034e10c0ec0005c29d980006e0055802e600f3807c60221c15e47308005f8c0ec0005c29d9c0006e0055802e600e9c1de660002f9da00006e004bc25ac0ae8000b0028c011700acc03270188c06970300c0c5f = true) := ⟨by decide +kernel⟩

private theorem tree48 : check true 10 [0,1,0,1,0,1,0,1] 0x39d8000be54002be44002be34002be24002be14002be04002bdf4002bef134e4002fa795dea0017eb5d000160039801a70860760002e14ecc00037002ac01730079c03e30110e0af23984002fc60760002e14ece00037002ac01730074e0ef3300017ced0000370025e12d60574000580146008b80566019380c46034b81806062fc4582b07612fc43d40001b801678b30c7a600037002dc011f00a2ef6a2cc00ef500006e0065e659863d20001b8016e00958055e018b80cb76ba1612f7a8000370023f17ef4c0006e004b801fe0123d3df4b7bd40001b801375175bd10001b8013e0089804ce016d80bb6032181aaf2f60002e5a8005f2c4002f95a0017ca9000be528005f2cb1cc20017e303b000175261f8000ec00af005dc01d7a7b2e60002f98800003b0026ea2e740005800e6007380516017f80c060331d65a7b517a560000ec0093c5b382558000ec00bb0048c026fbdf4bf4ac0001d801379971a550000ec00a30045c026b00b4c05fbbbb00017754002fba20017dcd000bedbb300017cd180001d80137996fa0002c00730039c028b00baf42e65eb080003b0024f162d60c0007600538021e012defd8000bdea0017eb068000b001dc00d7f4b06cb80003b0029e0760002fda0002c0073004ec029b013bc08030354c1407076dc2bc7 = true :=
  graft (by decide) tree49.down tree50.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree51 : PLift (check true 10 [0,1,0,1,0,1,0,2] 0x325bb6f5c245efc2332cb917d0000dc00b7004ac01a70083c028bb583b82faa2fc0001b801678bf50bec0006e0059802360141d3d84bebf00006e0049d45f445f200037002cc0127009cc02e70188c068b0272eb6b2dfb82e162fc0001b801678bfafb0001b801360081804d77be97d7e0000dc009384b3085f400037002dc012b009dc02df017fe0ae85c17afc0001b8011f8bb003afb0001b801960099804ef077d2f36580001d801477c0000dc01930081c0537016ac0c630332c174b = true) := ⟨by decide +kernel⟩

private theorem tree47 : check true 11 [0,1,0,1,0,1,0] 0x325bb6f5c245efc2332cb917d0000dc00b7004ac01a70083c028bb583b82faa2fc0001b801678bf50bec0006e0059802360141d3d84bebf00006e0049d45f445f200037002cc0127009cc02e70188c068b0272eb6b2dfb82e162fc0001b801678bfafb0001b801360081804d77be97d7e0000dc009384b3085f400037002dc012b009dc02df017fe0ae85c17afc0001b8011f8bb003afb0001b801960099804ef077d2f36580001d801477c0000dc01930081c0537016ac0c630332c174be760002f95000af91000af8d000af89000af85000af81000af7d000afbc4d39000be9e577a8005fad740005800e60069c2181d8000b853b30000dc00ab005cc01e700f8c044382bc8e61000bf181d8000b853b38000dc00ab005cc01d383bccc0005f3b40000dc009784b5815d0001600518022e01598064e031180d2e0601818bf1160ac1d84bf10f500006e0059e2cc31e98000dc00b70047c028bbda8b3003bd40001b80197996618f480006e005b8025601578062e032ddae8584bdea0000dc008fc5fbd30001b8012e007f8048f4f7d2def500006e004dd45d6f440006e004f802260133805b602ed80c8606abcbd8000b96a0017cb1000be568005f2a4002f94a0017cb2c7308005f8c0ec0005d4987e0003b002bc01770075e9ecb98000be6200000ec009ba8b9d000160039801ce0145805fe030180cc75969ed45e9580003b0024f16ce09560003b002ec0123009bef7d2fd2b000076004de65c69540003b0028c0117009ac02d3017eeeec0005dd5000bee88005f734002fb6ecc0005f346000076004de65be8000b001cc00e700a2c02ebd0b997ac20000ec0093c58b5830001d8014e0087804b7bf60002f7a8005fac1a0002c00770035fd2c1b2e0000ec00a781d8000bf68000b001cc013b00a6c04ef0200c0d530501c1db70af1c3c3b = true :=
  graft (by decide) tree48 tree51.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree52 : PLift (check true 11 [0,1,0,1,0,1,1] 0x13ec0005cea0015ce20015cda0015cd20015cca0015cc20015cba0015cb20015caa0015d6618220017c336dcd000bed9e60002f9a400006e004be0bf488000b0021c00f700a4c02f3be675dea0017ebad000160039801a780c0ec0005d1a00037003fc016f00dac03db01fdc0857bb669a720017d33aef5000bf5e057400058012e007be0303b0001784d1c000370029c016f0077c03ff0117ef59c7308005f8c0ec0005e135fe000760055802e600e9d170003700ccc03a3024ac099b04c6c1377 = true) := ⟨by decide +kernel⟩

private theorem tree46 : check true 12 [0,1,0,1,0,1] 0x13ec0005cea0015ce20015cda0015cd20015cca0015cc20015cba0015cb20015caa0015d6618220017c336dcd000bed9e60002f9a400006e004be0bf488000b0021c00f700a4c02f3be675dea0017ebad000160039801a780c0ec0005d1a00037003fc016f00dac03db01fdc0857bb669a720017d33aef5000bf5e057400058012e007be0303b0001784d1c000370029c016f0077c03ff0117ef59c7308005f8c0ec0005e135fe000760055802e600e9d170003700ccc03a3024ac099b04c6c1377c96edbd70917bf08ccb2e45f400037002dc012b0069c020f00a2ed60ee0bea8bf00006e0059e2fd42fb0001b80166008d805074f612fafc0001b80127517d117c8000dc00b30049c027300b9c062301a2c09cbadacb7ee0b858bf00006e0059e2febec0006e004d802060135defa5f5f8000370024e12cc217d0000dc00b7004ac027700b7c05ff82ba1705ebf00006e0047e2ec00ebec0006e006580266013bc1df4bcd960000760051df0000370064c0207014dc05ab0318c0ccb05d2f9d8000be54002be44002be34002be24002be14002be04002bdf4002bef134e4002fa795dea0017eb5d000160039801a70860760002e14ecc00037002ac01730079c03e30110e0af23984002fc60760002e14ece00037002ac01730074e0ef3300017ced0000370025e12d60574000580146008b80566019380c46034b81806062fc4582b07612fc43d40001b801678b30c7a600037002dc011f00a2ef6a2cc00ef500006e0065e659863d20001b8016e00958055e018b80cb76ba1612f7a8000370023f17ef4c0006e004b801fe0123d3df4b7bd40001b801375175bd10001b8013e0089804ce016d80bb6032181aaf2f60002e5a8005f2c4002f95a0017ca9000be528005f2cb1cc20017e303b000175261f8000ec00af005dc01d7a7b2e60002f98800003b0026ea2e740005800e6007380516017f80c060331d65a7b517a560000ec0093c5b382558000ec00bb0048c026fbdf4bf4ac0001d801379971a550000ec00a30045c026b00b4c05fbbbb00017754002fba20017dcd000bedbb300017cd180001d80137996fa0002c00730039c028b00baf42e65eb080003b0024f162d60c0007600538021e012defd8000bdea0017eb068000b001dc00d7f4b06cb80003b0029e0760002fda0002c0073004ec029b013bc08030354c1407076dc2bc70f0ec543b = true :=
  graft (by decide) tree47 tree52.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree53 : PLift (check true 12 [0,1,0,1,0,2] 0x40bc58c056e1020adfbe5b202c00000ec00bbbe00006e00d1c400003700a3c030300dfc03e70118e9622f563217b517e21120000dc00b3c17d21110000dc00b30048c028f00bdc0373b5d0be58d044800037002cf17d118000dc0093003ec025fbf7d2f7a2000370023e210001b802fe00f780a0e02b78132776d65eec66316ce088c0006e005b8023e00cddefa5e8900006e0047e0b4a70001d80116007d804860155809ef0f8000dc05e70195c10a30442c161f = true) := ⟨by decide +kernel⟩

private theorem tree45 : check true 13 [0,1,0,1,0] 0x205e2c602b7081056fdf2d90160000076005ddf0000370068e200001b8051e0181806fe01f3808c74b117ab190bda8bf108900006e0059e0be908880006e0059802460147805ee01b9dae85f2c682240001b801678be88c0006e0049801f6012fdfbe97bd10001b8011f108000dc017f007bc0507015bc0993bb6b2f763318b67044600037002dc011f0066ef7d2f448000370023f05a538000ec008b003ec024300aac04f787c0006e02f380cae0851822160b0fcfb000173a80057388005736800573480057328005730800572e800572c800572a800575986088005f0cdb734002fb6798000be6900001b8012f82fd220002c0087003dc029300bcef99d77a8005faeb40005800e60069e0303b00017468000dc00ff005bc036b00f6c07f70215eed9a69c8005f4cebbd4002fd7815d00016004b801ef80c0ec0005e13470000dc00a7005bc01df00ffc045fbd671cc20017e303b0001784d7f8001d8015600b9803a745c000dc033300e8c092b0266c131b04ddf25bb6f5c245efc2332cb917d0000dc00b7004ac01a70083c028bb583b82faa2fc0001b801678bf50bec0006e0059802360141d3d84bebf00006e0049d45f445f200037002cc0127009cc02e70188c068b0272eb6b2dfb82e162fc0001b801678bfafb0001b801360081804d77be97d7e0000dc009384b3085f400037002dc012b009dc02df017fe0ae85c17afc0001b8011f8bb003afb0001b801960099804ef077d2f36580001d801477c0000dc01930081c0537016ac0c630332c174be760002f95000af91000af8d000af89000af85000af81000af7d000afbc4d39000be9e577a8005fad740005800e60069c2181d8000b853b30000dc00ab005cc01e700f8c044382bc8e61000bf181d8000b853b38000dc00ab005cc01d383bccc0005f3b40000dc009784b5815d0001600518022e01598064e031180d2e0601818bf1160ac1d84bf10f500006e0059e2cc31e98000dc00b70047c028bbda8b3003bd40001b80197996618f480006e005b8025601578062e032ddae8584bdea0000dc008fc5fbd30001b8012e007f8048f4f7d2def500006e004dd45d6f440006e004f802260133805b602ed80c8606abcbd8000b96a0017cb1000be568005f2a4002f94a0017cb2c7308005f8c0ec0005d4987e0003b002bc01770075e9ecb98000be6200000ec009ba8b9d000160039801ce0145805fe030180cc75969ed45e9580003b0024f16ce09560003b002ec0123009bef7d2fd2b000076004de65c69540003b0028c0117009ac02d3017eeeec0005dd5000bee88005f734002fb6ecc0005f346000076004de65be8000b001cc00e700a2c02ebd0b997ac20000ec0093c58b5830001d8014e0087804b7bf60002f7a8005fac1a0002c00770035fd2c1b2e0000ec00a781d8000bf68000b001cc013b00a6c04ef0200c0d530501c1db70af1c3c3b150ec6ca7 = true :=
  graft (by decide) tree46 tree53.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree54 : PLift (check true 13 [0,1,0,1,1] 0xaec0005d540027a88004f4d0009e920013d140027a08004f3d0009e720013cd40027988004f2d0009f67374800579a2ca5000be5a8e61000bf181d8000bf4edc00066004f802ce00e3f76b300017cdf3000370025f6b000330072c02370148c0583e8d36e68005f6d660002f9a280003b0026ef80001b803a60119ed00006601c5807ee054f815f7c5a0c11000be1a6dcd000bedacc0005f3b80001980127e5a2d20002c008b003dc028b00bafb355dea0017ebad000160039801a7e74000dc022f00a6c06ab01c2f65000330218c08cf053ac1543 = true) := ⟨by decide +kernel⟩

private theorem tree44 : check true 14 [0,1,0,1] 0xaec0005d540027a88004f4d0009e920013d140027a08004f3d0009e720013cd40027988004f2d0009f67374800579a2ca5000be5a8e61000bf181d8000bf4edc00066004f802ce00e3f76b300017cdf3000370025f6b000330072c02370148c0583e8d36e68005f6d660002f9a280003b0026ef80001b803a60119ed00006601c5807ee054f815f7c5a0c11000be1a6dcd000bedacc0005f3b80001980127e5a2d20002c008b003dc028b00bafb355dea0017ebad000160039801a7e74000dc022f00a6c06ab01c2f65000330218c08cf053ac15438178b180adc20415bf7cb6405800001d801777c0000dc01a38800006e01478060601bf807ce0231d2c45eac642f6a2fc42240001b8016782fa42220001b8016600918051e017b806e76ba17cb1a08900006e0059e2fa230001b80126007d804bf7efa5ef440006e0047c4200037005fc01ef0141c056f0264eedacbdd8cc62d9c1118000dc00b70047c019bbdf4bd120000dc008fc1694e0003b0022c00fb0090c02ab013de1f0001b80bce032b82146088582c3f3ec0005cea0015ce20015cda0015cd20015cca0015cc20015cba0015cb20015caa0015d6618220017c336dcd000bed9e60002f9a400006e004be0bf488000b0021c00f700a4c02f3be675dea0017ebad000160039801a780c0ec0005d1a00037003fc016f00dac03db01fdc0857bb669a720017d33aef5000bf5e057400058012e007be0303b0001784d1c000370029c016f0077c03ff0117ef59c7308005f8c0ec0005e135fe000760055802e600e9d170003700ccc03a3024ac099b04c6c1377c96edbd70917bf08ccb2e45f400037002dc012b0069c020f00a2ed60ee0bea8bf00006e0059e2fd42fb0001b80166008d805074f612fafc0001b80127517d117c8000dc00b30049c027300b9c062301a2c09cbadacb7ee0b858bf00006e0059e2febec0006e004d802060135defa5f5f8000370024e12cc217d0000dc00b7004ac027700b7c05ff82ba1705ebf00006e0047e2ec00ebec0006e006580266013bc1df4bcd960000760051df0000370064c0207014dc05ab0318c0ccb05d2f9d8000be54002be44002be34002be24002be14002be04002bdf4002bef134e4002fa795dea0017eb5d000160039801a70860760002e14ecc00037002ac01730079c03e30110e0af23984002fc60760002e14ece00037002ac01730074e0ef3300017ced0000370025e12d60574000580146008b80566019380c46034b81806062fc4582b07612fc43d40001b801678b30c7a600037002dc011f00a2ef6a2cc00ef500006e0065e659863d20001b8016e00958055e018b80cb76ba1612f7a8000370023f17ef4c0006e004b801fe0123d3df4b7bd40001b801375175bd10001b8013e0089804ce016d80bb6032181aaf2f60002e5a8005f2c4002f95a0017ca9000be528005f2cb1cc20017e303b000175261f8000ec00af005dc01d7a7b2e60002f98800003b0026ea2e740005800e6007380516017f80c060331d65a7b517a560000ec0093c5b382558000ec00bb0048c026fbdf4bf4ac0001d801379971a550000ec00a30045c026b00b4c05fbbbb00017754002fba20017dcd000bedbb300017cd180001d80137996fa0002c00730039c028b00baf42e65eb080003b0024f162d60c0007600538021e012defd8000bdea0017eb068000b001dc00d7f4b06cb80003b0029e0760002fda0002c0073004ec029b013bc08030354c1407076dc2bc70f0ec543b1b29c837b = true :=
  graft (by decide) tree45 tree54.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree58 : PLift (check true 11 [0,1,0,2,0,1,0] 0x73b00017ca80057c880057c680057c480057c280057c080057be800573dc1b4e4002fe577a8005f55b008000b0020c00efae0b008000bde052c000660057802ee00f7d2000d808cfc8e61000bea360100017b38a58000cc00af005dc01e3adcb008000bde8530000660057e00740005df1000370043c02cb00d0e910003301b1c0c5b0331f071601000172d4002f9620017cad000be548005f294002fe6b984002fa8d8040005c3f14b000198016600bd803cf5b960100017148530000660059e00740005d2a0006600858059601a1ca000d80d6f7760002eea8005f744002fb9a0017d36c020002e950a60000cc00b39d000174a80019801ce0153806272dc58040005ef5000be740005ea000d8019f03b0001799c6560001d80177298000760101808a60269dec0003702b1c14cf0552e8c00033 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree59 : PLift (check true 11 [0,1,0,2,0,1,1] 0xb008000b9d4002b9c4002b9b4002b9a4002b994002b984002b974002b964002b954002b9cb044002fa0cdb734002f85300017510a60000cc00afae4b008000b0020c00fbb4001b00c4e12ef5000beab601000160041801df5c160100017468000dc00ff005de92000330102c0847022ceb3269a720017fb5dea0017d56c020002c0083003beb82c020002ea014b000198015e00bb803df4800360235f25cc20017eeb2c020002ec8ca58000cc00b3005ec01f7a760006f4880019807a604b3813bf50005c141b = true) := ⟨by decide +kernel⟩

private theorem tree57 : check true 12 [0,1,0,2,0,1] 0x1601000173a80057388005736800573480057328005730800572e800572c800572a80057396088005f419b6e68005f0a60002ea214c000198015f5c9601000160041801f76800360189c25dea0017d56c020002c0083003beb82c020002e8d0001b801fe00bbd240006602058108e0459d664d34e4002ff6bbd4002faad8040005801060077d7058040005d4029600033002bc0177007be90006c046be4b984002fdd658040005d9194b000198016600bd803ef4ec000de910003300f4c09670277ea000b82837cec0005f2a0015f220015f1a0015f120015f0a0015f020015efa0015cf706d39000bf95dea0017d56c020002c0083003beb82c020002f7814b000198015e00bb803df4800360233f23984002fa8d8040005ece29600033002bc01770078eb72c020002f7a14c000198015f801d000177c4000dc010f00b2c0343a44000cc06c70316c0cc7c1c58040005cb5000be588005f2b4002f9520017ca5000bf9ae61000bea3601000170fc52c000660059802f600f3d6e58040005c5214c0001980167801d000174a8001980216016580687280036035bddd8000bbaa0017dd1000bee68005f4db008000ba5429800033002ce740005d2a0006600738054e0189cb7160100017bd4002f9d00017a800360067c0ec0005e67195800076005dca60001d804060229809a77b0000dc0ac70533c154ba30000cc269f = true :=
  graft (by decide) tree58.down tree59.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree60 : PLift (check true 12 [0,1,0,2,0,2] 0xab8 = true) := ⟨by decide +kernel⟩

private theorem tree56 : check true 13 [0,1,0,2,0] 0x55c58040005cea0015ce20015cda0015cd20015cca0015cc20015cba0015cb20015caa0015ce58220017d066db9a0017c298000ba88530000660057d725804000580106007dda000d806270977a8005f55b008000b0020c00efae0b008000ba340006e007f802ef49000198081604238116759934d39000bfdaef5000beab601000160041801df5c160100017500a58000cc00af005dc01efa4001b011af92e61000bf7596010001764652c000660059802f600fbd3b00037a44000cc03d30259c09dfa8002e0a0df3b00017ca80057c880057c680057c480057c280057c080057be800573dc1b4e4002fe577a8005f55b008000b0020c00efae0b008000bde052c000660057802ee00f7d2000d808cfc8e61000bea360100017b38a58000cc00af005dc01e3adcb008000bde8530000660057e00740005df1000370043c02cb00d0e910003301b1c0c5b0331f071601000172d4002f9620017cad000be548005f294002fe6b984002fa8d8040005c3f14b000198016600bd803cf5b960100017148530000660059e00740005d2a0006600858059601a1ca000d80d6f7760002eea8005f744002fb9a0017d36c020002e950a60000cc00b39d000174a80019801ce0153806272dc58040005ef5000be740005ea000d8019f03b0001799c6560001d80177298000760101808a60269dec0003702b1c14cf0552e8c0003309a7c3fb7 = true :=
  graft (by decide) tree57 tree60.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree61 : PLift (check true 13 [0,1,0,2,2] 0xaec0005d540027a88004f4d0009e920013d140027a08004f3d0009e720013cd40027988004f2d0009e95a84000cfbdba4002ba2ca5000befad4e0006780e61000be0760002eba39200033002af10006c01d3acc0005f285f300037002bf6b00033a4c000cc025b0155c0643ad0bf6e68005f598000bf88530000660057e1400037b4001b0091f8c0003300e8c041bc8002e05efd06088005f39746dcd000beb300017ca14c00019801575c9601000160041801f76800360183d577a8005fed6c020002c0083003dfce8001bec50003700b3c070301ddf6500033a34000cc09470592c1733 = true) := ⟨by decide +kernel⟩

private theorem tree55 : check true 14 [0,1,0,2] 0x15d8000baa8004f510009e9a0013d240027a28004f410009e7a0013ce400279a8004f310009e5a0013d2b5080019f7b74800574594a0017df5a9c000cf01cc20017c0ec0005d74724000660055e2000d803a7598000be50be60006e0057ed6000674980019804b602ab80c875a17edcd000beb300017f10a60000cc00afc280006f6800360123f180006601d18083790005c0bdfa0c11000be72e8db9a0017d660002f9429800033002aeb92c020002c0083003eed0006c0307aaef5000bfdad804000580106007bf9d00037d8a0006e016780e0603bbeca0006746800198128e0b2582e67571601000173a80057388005736800573480057328005730800572e800572c800572a80057396088005f419b6e68005f0a60002ea214c000198015f5c9601000160041801f76800360189c25dea0017d56c020002c0083003beb82c020002e8d0001b801fe00bbd240006602058108e0459d664d34e4002ff6bbd4002faad8040005801060077d7058040005d4029600033002bc0177007be90006c046be4b984002fdd658040005d9194b000198016600bd803ef4ec000de910003300f4c09670277ea000b82837cec0005f2a0015f220015f1a0015f120015f0a0015f020015efa0015cf706d39000bf95dea0017d56c020002c0083003beb82c020002f7814b000198015e00bb803df4800360233f23984002fa8d8040005ece29600033002bc01770078eb72c020002f7a14c000198015f801d000177c4000dc010f00b2c0343a44000cc06c70316c0cc7c1c58040005cb5000be588005f2b4002f9520017ca5000bf9ae61000bea3601000170fc52c000660059802f600f3d6e58040005c5214c0001980167801d000174a8001980216016580687280036035bddd8000bbaa0017dd1000bee68005f4db008000ba5429800033002ce740005d2a0006600738054e0189cb7160100017bd4002f9d00017a800360067c0ec0005e67195800076005dca60001d804060229809a77b0000dc0ac70533c154ba30000cc269f0fedc402f = true :=
  graft (by decide) tree56 tree61.down

private theorem tree43 : check true 15 [0,1,0] 0x5760002eaa0013d440027a68004f490009e8a0013d0400279e8004f390009e6a0013cc40027968004f4ad4200067dedd20015d16528005f7d6a700033c07308005f03b000175d1c9000198015788003600e9d660002f942f98001b8015fb580019d2600066012d80aae0321d685fb734002facc0005fc429800033002bf0a0001bda000d8048fc60001980746020de4001702f7e83044002f9cba36e68005f598000be50a60000cc00abae4b008000b0020c00fbb4001b00c1eabbd4002ff6b601000160041801efe74000df628001b8059e038180eefb280019d1a0006604a382c960b99d5c58040005cea0015ce20015cda0015cd20015cca0015cc20015cba0015cb20015caa0015ce58220017d066db9a0017c298000ba88530000660057d725804000580106007dda000d806270977a8005f55b008000b0020c00efae0b008000ba340006e007f802ef49000198081604238116759934d39000bfdaef5000beab601000160041801df5c160100017500a58000cc00af005dc01efa4001b011af92e61000bf7596010001764652c000660059802f600fbd3b00037a44000cc03d30259c09dfa8002e0a0df3b00017ca80057c880057c680057c480057c280057c080057be800573dc1b4e4002fe577a8005f55b008000b0020c00efae0b008000bde052c000660057802ee00f7d2000d808cfc8e61000bea360100017b38a58000cc00af005dc01e3adcb008000bde8530000660057e00740005df1000370043c02cb00d0e910003301b1c0c5b0331f071601000172d4002f9620017cad000be548005f294002fe6b984002fa8d8040005c3f14b000198016600bd803cf5b960100017148530000660059e00740005d2a0006600858059601a1ca000d80d6f7760002eea8005f744002fb9a0017d36c020002e950a60000cc00b39d000174a80019801ce0153806272dc58040005ef5000be740005ea000d8019f03b0001799c6560001d80177298000760101808a60269dec0003702b1c14cf0552e8c0003309a7c3fb7100bebb00017550009ea20013d340027a48004f450009e820013cf400279c8004f350009e620013cb40027d9cdd20015e68b294002f96a3984002fc60760002fd3b7000198013e00b38038fddacc0005f37cc000dc0097dac000cc01cb008dc05230160fa34db9a0017db598000be68a0000ec009bbe00006e00e980467b4000198071601fb8153e057df1683044002f869b734002fb6b300017cee0000660049f968b48000b0022c00f700a2c02ebecd577a8005faeb40005800e60069f9d00037008bc029b01aac070bd94000cc08630233c14eb0550e05e2c602b7081056fdf2d90160000076005ddf0000370068e200001b8051e0181806fe01f3808c74b117ab190bda8bf108900006e0059e0be908880006e0059802460147805ee01b9dae85f2c682240001b801678be88c0006e0049801f6012fdfbe97bd10001b8011f108000dc017f007bc0507015bc0993bb6b2f763318b67044600037002dc011f0066ef7d2f448000370023f05a538000ec008b003ec024300aac04f787c0006e02f380cae0851822160b0fcfb000173a80057388005736800573480057328005730800572e800572c800572a800575986088005f0cdb734002fb6798000be6900001b8012f82fd220002c0087003dc029300bcef99d77a8005faeb40005800e60069e0303b00017468000dc00ff005bc036b00f6c07f70215eed9a69c8005f4cebbd4002fd7815d00016004b801ef80c0ec0005e13470000dc00a7005bc01df00ffc045fbd671cc20017e303b0001784d7f8001d8015600b9803a745c000dc033300e8c092b0266c131b04ddf25bb6f5c245efc2332cb917d0000dc00b7004ac01a70083c028bb583b82faa2fc0001b801678bf50bec0006e0059802360141d3d84bebf00006e0049d45f445f200037002cc0127009cc02e70188c068b0272eb6b2dfb82e162fc0001b801678bfafb0001b801360081804d77be97d7e0000dc009384b3085f400037002dc012b009dc02df017fe0ae85c17afc0001b8011f8bb003afb0001b801960099804ef077d2f36580001d801477c0000dc01930081c0537016ac0c630332c174be760002f95000af91000af8d000af89000af85000af81000af7d000afbc4d39000be9e577a8005fad740005800e60069c2181d8000b853b30000dc00ab005cc01e700f8c044382bc8e61000bf181d8000b853b38000dc00ab005cc01d383bccc0005f3b40000dc009784b5815d0001600518022e01598064e031180d2e0601818bf1160ac1d84bf10f500006e0059e2cc31e98000dc00b70047c028bbda8b3003bd40001b80197996618f480006e005b8025601578062e032ddae8584bdea0000dc008fc5fbd30001b8012e007f8048f4f7d2def500006e004dd45d6f440006e004f802260133805b602ed80c8606abcbd8000b96a0017cb1000be568005f2a4002f94a0017cb2c7308005f8c0ec0005d4987e0003b002bc01770075e9ecb98000be6200000ec009ba8b9d000160039801ce0145805fe030180cc75969ed45e9580003b0024f16ce09560003b002ec0123009bef7d2fd2b000076004de65c69540003b0028c0117009ac02d3017eeeec0005dd5000bee88005f734002fb6ecc0005f346000076004de65be8000b001cc00e700a2c02ebd0b997ac20000ec0093c58b5830001d8014e0087804b7bf60002f7a8005fac1a0002c00770035fd2c1b2e0000ec00a781d8000bf68000b001cc013b00a6c04ef0200c0d530501c1db70af1c3c3b150ec6ca720dec9e63 = true :=
  graft (by decide) tree44 tree55

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree62 : PLift (check true 15 [0,1,1] 0xf60002f50006f10006ed0006e90006e50006e10006fa000be40017a8002f10005f4001390004e8001f4af040027e1ceefa0015f669c8005f12e6bbd4002fa0002e1d8000ec00db96f0003b008bc02afdce0006fb3000198090717c000dc05cb0190fae0005f1e08004f1177d000af89a720017e1235dea0017c4d17d08000b0021c0107dd40006e012b805a7188000de9a720017f2bbd4002fb1009a0002efb9000160043802efe00002fd77a8005f99003a0002ef88001b80257104000dc027b0163f720005e036b8169fda0002feefa0015df5a720017d45dea0017df40268000b87f20002c008b005fe328001bebbd4002ffa0002e1f08000b0022c013bde000178050602d5f74000be9a720017fa5dea0017f40005d83900016004580267e00002fd77a8005fed0001740005800b60089ca58001d804ce029dec30003701a2c0dd78760006e078f83817b30002f0751c251f = true) := ⟨by decide +kernel⟩

private theorem tree42 : check true 16 [0,1] 0x1ec0005ea000de2000dda000dd2000dca000dc2000df40017c8002f50005e2000be8002720009d0003e95e08004fc39ddf4002becd39000be25cd77a8005f40005c3b0001d801b72de0007601178055fb9c000df66000330120e2f8001b80b960321f5c000be3c10009e22efa0015f134e4002fc246bbd4002f89a2fa10001600438020fba8000dc025700b4e310001bd34e4002fe577a8005f6201340005df720002c0087005dfc00005faef5000bf3200740005df100037004ae208001b804f602c7ee4000bc06d702d3fb40005fddf4002bbeb4e4002fa8bbd4002fbe804d000170fe400058011600bfc6500037d77a8005ff40005c3e100016004580277bc0002f00a0c05abee80017d34e4002ff4bbd4002fe8000bb0720002c008b004cfc00005faef5000bfda0002e8000b0016c011394b0003b0099c053bd860006e034581baf0ec000dc0f1f0702f660005e0ea384a3f5d8000baa8004f510009e9a0013d240027a28004f410009e7a0013ce400279a8004f310009e5a0013d2b5080019f7b74800574594a0017df5a9c000cf01cc20017c0ec0005d74724000660055e2000d803a7598000be50be60006e0057ed6000674980019804b602ab80c875a17edcd000beb300017f10a60000cc00afc280006f6800360123f180006601d18083790005c0bdfa0c11000be72e8db9a0017d660002f9429800033002aeb92c020002c0083003eed0006c0307aaef5000bfdad804000580106007bf9d00037d8a0006e016780e0603bbeca0006746800198128e0b2582e67571601000173a80057388005736800573480057328005730800572e800572c800572a80057396088005f419b6e68005f0a60002ea214c000198015f5c9601000160041801f76800360189c25dea0017d56c020002c0083003beb82c020002e8d0001b801fe00bbd240006602058108e0459d664d34e4002ff6bbd4002faad8040005801060077d7058040005d4029600033002bc0177007be90006c046be4b984002fdd658040005d9194b000198016600bd803ef4ec000de910003300f4c09670277ea000b82837cec0005f2a0015f220015f1a0015f120015f0a0015f020015efa0015cf706d39000bf95dea0017d56c020002c0083003beb82c020002f7814b000198015e00bb803df4800360233f23984002fa8d8040005ece29600033002bc01770078eb72c020002f7a14c000198015f801d000177c4000dc010f00b2c0343a44000cc06c70316c0cc7c1c58040005cb5000be588005f2b4002f9520017ca5000bf9ae61000bea3601000170fc52c000660059802f600f3d6e58040005c5214c0001980167801d000174a8001980216016580687280036035bddd8000bbaa0017dd1000bee68005f4db008000ba5429800033002ce740005d2a0006600738054e0189cb7160100017bd4002f9d00017a800360067c0ec0005e67195800076005dca60001d804060229809a77b0000dc0ac70533c154ba30000cc269f0fedc402faec0005d540027a88004f4d0009e920013d140027a08004f3d0009e720013cd40027988004f2d0009f67374800579a2ca5000be5a8e61000bf181d8000bf4edc00066004f802ce00e3f76b300017cdf3000370025f6b000330072c02370148c0583e8d36e68005f6d660002f9a280003b0026ef80001b803a60119ed00006601c5807ee054f815f7c5a0c11000be1a6dcd000bedacc0005f3b80001980127e5a2d20002c008b003dc028b00bafb355dea0017ebad000160039801a7e74000dc022f00a6c06ab01c2f65000330218c08cf053ac15438178b180adc20415bf7cb6405800001d801777c0000dc01a38800006e01478060601bf807ce0231d2c45eac642f6a2fc42240001b8016782fa42220001b8016600918051e017b806e76ba17cb1a08900006e0059e2fa230001b80126007d804bf7efa5ef440006e0047c4200037005fc01ef0141c056f0264eedacbdd8cc62d9c1118000dc00b70047c019bbdf4bd120000dc008fc1694e0003b0022c00fb0090c02ab013de1f0001b80bce032b82146088582c3f3ec0005cea0015ce20015cda0015cd20015cca0015cc20015cba0015cb20015caa0015d6618220017c336dcd000bed9e60002f9a400006e004be0bf488000b0021c00f700a4c02f3be675dea0017ebad000160039801a780c0ec0005d1a00037003fc016f00dac03db01fdc0857bb669a720017d33aef5000bf5e057400058012e007be0303b0001784d1c000370029c016f0077c03ff0117ef59c7308005f8c0ec0005e135fe000760055802e600e9d170003700ccc03a3024ac099b04c6c1377c96edbd70917bf08ccb2e45f400037002dc012b0069c020f00a2ed60ee0bea8bf00006e0059e2fd42fb0001b80166008d805074f612fafc0001b80127517d117c8000dc00b30049c027300b9c062301a2c09cbadacb7ee0b858bf00006e0059e2febec0006e004d802060135defa5f5f8000370024e12cc217d0000dc00b7004ac027700b7c05ff82ba1705ebf00006e0047e2ec00ebec0006e006580266013bc1df4bcd960000760051df0000370064c0207014dc05ab0318c0ccb05d2f9d8000be54002be44002be34002be24002be14002be04002bdf4002bef134e4002fa795dea0017eb5d000160039801a70860760002e14ecc00037002ac01730079c03e30110e0af23984002fc60760002e14ece00037002ac01730074e0ef3300017ced0000370025e12d60574000580146008b80566019380c46034b81806062fc4582b07612fc43d40001b801678b30c7a600037002dc011f00a2ef6a2cc00ef500006e0065e659863d20001b8016e00958055e018b80cb76ba1612f7a8000370023f17ef4c0006e004b801fe0123d3df4b7bd40001b801375175bd10001b8013e0089804ce016d80bb6032181aaf2f60002e5a8005f2c4002f95a0017ca9000be528005f2cb1cc20017e303b000175261f8000ec00af005dc01d7a7b2e60002f98800003b0026ea2e740005800e6007380516017f80c060331d65a7b517a560000ec0093c5b382558000ec00bb0048c026fbdf4bf4ac0001d801379971a550000ec00a30045c026b00b4c05fbbbb00017754002fba20017dcd000bedbb300017cd180001d80137996fa0002c00730039c028b00baf42e65eb080003b0024f162d60c0007600538021e012defd8000bdea0017eb068000b001dc00d7f4b06cb80003b0029e0760002fda0002c0073004ec029b013bc08030354c1407076dc2bc70f0ec543b1b29c837b2798cfbaf = true :=
  graft (by decide) tree43 tree62.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree63 : PLift (check true 16 [0,2] 0x3f0 = true) := ⟨by decide +kernel⟩

private theorem tree41 : check true 17 [0] 0x1f87b00017a80037880037680037480037280037080037d0005f2000bd4001788002fa0009c800274000fa57820013f0e777d000afb34e4002f89735dea0017d000170ec00076006dcb78001d8045e0157ee700037d98000cc04838be0006e02e580c87d70002f8f04002788bbe80057c4d39000bf091aef5000be268be8400058010e0083eea000370095c02d38c40006f4d39000bf95dea0017d8804d000177dc8000b0021c0177f000017ebbd4002fcc801d000177c4000dc012b8820006e013d80b1fb90002f01b5c0b4fed00017f77d000aefad39000bea2ef5000befa01340005c3f9000160045802ff194000df5dea0017fd000170f84000580116009def0000bc0283016afba0005f4d39000bfd2ef5000bfa0002ec1c8000b0022c0133f000017ebbd4002ff68000ba0002c005b0044e52c000ec0267014ef618001b80d1606ebc3b0003703c7c1c0bd98001783a8e128fd760002eaa0013d440027a68004f490009e8a0013d0400279e8004f390009e6a0013cc40027968004f4ad4200067dedd20015d16528005f7d6a700033c07308005f03b000175d1c9000198015788003600e9d660002f942f98001b8015fb580019d2600066012d80aae0321d685fb734002facc0005fc429800033002bf0a0001bda000d8048fc60001980746020de4001702f7e83044002f9cba36e68005f598000be50a60000cc00abae4b008000b0020c00fbb4001b00c1eabbd4002ff6b601000160041801efe74000df628001b8059e038180eefb280019d1a0006604a382c960b99d5c58040005cea0015ce20015cda0015cd20015cca0015cc20015cba0015cb20015caa0015ce58220017d066db9a0017c298000ba88530000660057d725804000580106007dda000d806270977a8005f55b008000b0020c00efae0b008000ba340006e007f802ef49000198081604238116759934d39000bfdaef5000beab601000160041801df5c160100017500a58000cc00af005dc01efa4001b011af92e61000bf7596010001764652c000660059802f600fbd3b00037a44000cc03d30259c09dfa8002e0a0df3b00017ca80057c880057c680057c480057c280057c080057be800573dc1b4e4002fe577a8005f55b008000b0020c00efae0b008000bde052c000660057802ee00f7d2000d808cfc8e61000bea360100017b38a58000cc00af005dc01e3adcb008000bde8530000660057e00740005df1000370043c02cb00d0e910003301b1c0c5b0331f071601000172d4002f9620017cad000be548005f294002fe6b984002fa8d8040005c3f14b000198016600bd803cf5b960100017148530000660059e00740005d2a0006600858059601a1ca000d80d6f7760002eea8005f744002fb9a0017d36c020002e950a60000cc00b39d000174a80019801ce0153806272dc58040005ef5000be740005ea000d8019f03b0001799c6560001d80177298000760101808a60269dec0003702b1c14cf0552e8c0003309a7c3fb7100bebb00017550009ea20013d340027a48004f450009e820013cf400279c8004f350009e620013cb40027d9cdd20015e68b294002f96a3984002fc60760002fd3b7000198013e00b38038fddacc0005f37cc000dc0097dac000cc01cb008dc05230160fa34db9a0017db598000be68a0000ec009bbe00006e00e980467b4000198071601fb8153e057df1683044002f869b734002fb6b300017cee0000660049f968b48000b0022c00f700a2c02ebecd577a8005faeb40005800e60069f9d00037008bc029b01aac070bd94000cc08630233c14eb0550e05e2c602b7081056fdf2d90160000076005ddf0000370068e200001b8051e0181806fe01f3808c74b117ab190bda8bf108900006e0059e0be908880006e0059802460147805ee01b9dae85f2c682240001b801678be88c0006e0049801f6012fdfbe97bd10001b8011f108000dc017f007bc0507015bc0993bb6b2f763318b67044600037002dc011f0066ef7d2f448000370023f05a538000ec008b003ec024300aac04f787c0006e02f380cae0851822160b0fcfb000173a80057388005736800573480057328005730800572e800572c800572a800575986088005f0cdb734002fb6798000be6900001b8012f82fd220002c0087003dc029300bcef99d77a8005faeb40005800e60069e0303b00017468000dc00ff005bc036b00f6c07f70215eed9a69c8005f4cebbd4002fd7815d00016004b801ef80c0ec0005e13470000dc00a7005bc01df00ffc045fbd671cc20017e303b0001784d7f8001d8015600b9803a745c000dc033300e8c092b0266c131b04ddf25bb6f5c245efc2332cb917d0000dc00b7004ac01a70083c028bb583b82faa2fc0001b801678bf50bec0006e0059802360141d3d84bebf00006e0049d45f445f200037002cc0127009cc02e70188c068b0272eb6b2dfb82e162fc0001b801678bfafb0001b801360081804d77be97d7e0000dc009384b3085f400037002dc012b009dc02df017fe0ae85c17afc0001b8011f8bb003afb0001b801960099804ef077d2f36580001d801477c0000dc01930081c0537016ac0c630332c174be760002f95000af91000af8d000af89000af85000af81000af7d000afbc4d39000be9e577a8005fad740005800e60069c2181d8000b853b30000dc00ab005cc01e700f8c044382bc8e61000bf181d8000b853b38000dc00ab005cc01d383bccc0005f3b40000dc009784b5815d0001600518022e01598064e031180d2e0601818bf1160ac1d84bf10f500006e0059e2cc31e98000dc00b70047c028bbda8b3003bd40001b80197996618f480006e005b8025601578062e032ddae8584bdea0000dc008fc5fbd30001b8012e007f8048f4f7d2def500006e004dd45d6f440006e004f802260133805b602ed80c8606abcbd8000b96a0017cb1000be568005f2a4002f94a0017cb2c7308005f8c0ec0005d4987e0003b002bc01770075e9ecb98000be6200000ec009ba8b9d000160039801ce0145805fe030180cc75969ed45e9580003b0024f16ce09560003b002ec0123009bef7d2fd2b000076004de65c69540003b0028c0117009ac02d3017eeeec0005dd5000bee88005f734002fb6ecc0005f346000076004de65be8000b001cc00e700a2c02ebd0b997ac20000ec0093c58b5830001d8014e0087804b7bf60002f7a8005fac1a0002c00770035fd2c1b2e0000ec00a781d8000bf68000b001cc013b00a6c04ef0200c0d530501c1db70af1c3c3b150ec6ca720dec9e633eebd2677 = true :=
  graft (by decide) tree42 tree63.down

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree64 : PLift (check true 17 [1] 0x5b0200077952000777a2000775f20007744200077292000770e200077e64000df608001bde900037a220006f0e4000df6100033a24000cf620005fb2000570000f = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private def tree65 : PLift (check true 17 [2] 0x90 = true) := ⟨by decide +kernel⟩

theorem check_all (d : Bool) (i : Letter) : ∃ q, check d 17 [i] q = true := by
  cases d <;> fin_cases i
  · exact ⟨_,tree0⟩
  · exact ⟨_,tree39.down⟩
  · exact ⟨_,tree40.down⟩
  · exact ⟨_,tree41⟩
  · exact ⟨_,tree64.down⟩
  · exact ⟨_,tree65.down⟩

end Eighteen.Labels
end

section
/-
# Oriented labels on a shortest cycle

Rotating, reversing, or consistently renaming the directed labels
preserves admissibility. The two-edge overlap obstruction can be
applied after any such change of base and orientation.
-/

namespace Eighteen.Labels
open SimpleGraph Function Finset
open Fin.NatCast

variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V}
variable {l m : Line} {a b : Ring V}

def letters (l : Line) : Word :=
  [l 0,l 1,l 2,l 3,l 4,l 5,l 6,l 7,l 8,l 9,l 10,l 11,l 12,l 13,l 14,l 15,l 16,l 17]

def Periodic (l : Line) := ∀ i, l (i+6)=l i

lemma periodic_of_rotate (h : (letters l).rotate 6 = letters l) : Periodic l := by
  change [l 6,l 7,l 8,l 9,l 10,l 11,l 12,l 13,l 14,l 15,l 16,l 17,l 0,l 1,l 2,l 3,l 4,l 5] = letters l at h
  simp only [letters,List.cons.injEq] at h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,_⟩ := h
  intro i
  fin_cases i
  · exact e0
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
  · exact e13
  · exact e14
  · exact e15
  · exact e16
  · exact e17

lemma follows_face (hl : ∀ i, f (l i) (a i) = a (i+1)) :
    follow f (letters l) (a 0) = a 0 := by
  simp only [letters,follow]
  rw [show f (l 0) (a 0) = a 1 from hl 0,show f (l 1) (a 1) = a 2 from hl 1,
      show f (l 2) (a 2) = a 3 from hl 2,show f (l 3) (a 3) = a 4 from hl 3,
      show f (l 4) (a 4) = a 5 from hl 4,show f (l 5) (a 5) = a 6 from hl 5,
      show f (l 6) (a 6) = a 7 from hl 6,show f (l 7) (a 7) = a 8 from hl 7,
      show f (l 8) (a 8) = a 9 from hl 8,show f (l 9) (a 9) = a 10 from hl 9,
      show f (l 10) (a 10) = a 11 from hl 10,show f (l 11) (a 11) = a 12 from hl 11,
      show f (l 12) (a 12) = a 13 from hl 12,show f (l 13) (a 13) = a 14 from hl 13,
      show f (l 14) (a 14) = a 15 from hl 14,show f (l 15) (a 15) = a 16 from hl 15,
      show f (l 16) (a 16) = a 17 from hl 16,show f (l 17) (a 17) = a 0 from hl 17]

lemma admissible (hn : ∀ i, back d (l i) ≠ l (i+1)) : cyclic d (letters l) = true := by
  simp only [cyclic,letters,List.take_succ_cons,List.take_zero,List.cons_append,
    List.nil_append,straight,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12,hn 13,hn 14,hn 15,hn 16,hn 17,True.intro⟩

structure Face (G : SimpleGraph V) (d : Bool) (f : Letter → V → V)
    (a : Ring V) (l : Line) : Prop where
  U : Uniform G d f
  good : Good G a
  step : ∀ i, f (l i) (a i) = a (i+1)

lemma Face.forward (A : Face G d f a l) (i : Index) : back d (l i) ≠ l (i+1) := by
  intro he
  have hh := A.U.inv (l i) (a i)
  rw [he,A.step,A.step] at hh
  exact (show ∀ j : Fin 18, j+1+1 ≠ j by decide) i (A.good.inj hh)

lemma Face.rebase (A : Face G d f a l) (z : ℕ) :
    ∃ b, Face G d f b (orient d l z) := by
  let t : Index := z
  by_cases h : z < 18
  · let c := fun i => a (t+i)
    have s (i : Index) : f (orient d l z i) (c i) = c (i+1) := by
      simp only [orient,slot,if_pos h,c,t,← add_assoc,A.step]
    exact ⟨c,A.U,⟨A.good.inj.comp (add_right_injective t),fun i => (s i) ▸ A.U.adj _ _⟩,s⟩
  · let c := fun i => a (t+1-i)
    have s (i : Index) : f (orient d l z i) (c i) = c (i+1) := by
      simp only [orient,slot,if_neg h,c]
      change f (back d (l (t-i))) _ = _
      rw [show t+1-i=t-i+1 by abel, show t+1-(i+1)=t-i by abel,← A.step,A.U.inv]
    have inj : Injective c := by
      intro i j e
      exact sub_right_injective (A.good.inj e)
    exact ⟨c,A.U,⟨inj,fun i => (s i) ▸ A.U.adj _ _⟩,s⟩

lemma Face.no_conflict (A : Face G d f a l) (B : Face G d f b m)
    (hg : Girth G) (h32 : ¬ cycleGraph 32 ⊑ G) : ¬ conflict l m := by
  rintro ⟨h0,h1,h2,h3⟩
  obtain ⟨g,e1,comm⟩ := A.U.trans (a 1) (b 1)
  have ga : Good G (fun i => g (a i)) :=
    ⟨g.injective.comp A.good.inj, fun i => g.map_rel_iff.mpr (A.good.step i)⟩
  have e2 : g (a 2) = b 2 := by
    rw [show a 2 = f (l 1) (a 1) from (A.step 1).symm,comm,h1,e1]
    exact B.step 1
  have e3 : g (a 3) = b 3 := by
    rw [show a 3 = f (l 2) (a 2) from (A.step 2).symm,comm,h2,e2]
    exact B.step 2
  rcases ga.shift.hover B.good.shift hg h32 e1 e2 e3 with e4|e0
  · apply h3
    apply B.U.inj (b 3)
    have h := congrArg g (A.step 3)
    rw [comm,e3] at h
    exact h.trans (e4.trans (B.step 3).symm)
  · apply h0
    have he : back d (l 0) = back d (m 0) := by
      apply B.U.inj (b 1)
      have x := A.U.inv (l 0) (a 0)
      have y := B.U.inv (m 0) (b 0)
      rw [A.step] at x
      rw [B.step] at y
      have xx := congrArg g x
      rw [comm,zero_add,e1] at xx
      exact xx.trans (e0.trans y.symm)
    simpa only [back_back] using congrArg (back d) he

def Candidate (G : SimpleGraph V) (d : Bool) (l : Line) :=
  ¬ Periodic l ∧ ∃ f a, Face G d f a l

lemma Candidate.move (A : Candidate G d l) (z : ℕ) (r : Fin 6) :
    Candidate G d (fun i => perm d r (orient d l z i)) := by
  obtain ⟨np,f,a,F⟩ := A
  obtain ⟨b,B⟩ := F.rebase z
  constructor
  · intro p
    apply np
    have h (i) := perm_inj d r _ _ (p i)
    intro i
    by_cases hz : z < 18
    · simpa only [orient,slot,if_pos hz,← add_assoc,add_sub_cancel] using h (i-(z : Index))
    · have e := h ((z : Index)-i-6)
      simp only [orient,slot,if_neg hz] at e
      rw [show (z : Index) - ((z : Index)-i-6+6) = i by abel,
          show (z : Index) - ((z : Index)-i-6) = i+6 by abel] at e
      simpa only [back_back] using congrArg (back d) e.symm
  · obtain ⟨t,ht⟩ : ∃ t, ∀ i, perm d t (perm d r i) = i :=
      (by decide : ∀ (s : Bool) (u : Fin 6), ∃ v, ∀ i, perm s v (perm s u i)=i) d r
    exact ⟨_,b,B.U.rename t,B.good,fun i => by simp only [ht,B.step]⟩

end Eighteen.Labels
end

section
open Fin.NatCast
open SimpleGraph

namespace Eighteen.Labels
variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V} {a : Ring V} {l : Line}

/-- A candidate whose first n labels are lexicographically minimal. -/
def Minimal (G : SimpleGraph V) (d : Bool) (l : Line) (n : ℕ) :=
  ∀ m, Candidate G d m → ∀ k : Index, k.val < n →
    (∀ j : Index, j.val < k.val → m j=l j) → l k ≤ m k

lemma choose_minimum (c : Candidate G d l) (n : ℕ) (hn : n ≤ 18) :
    ∃ m, Candidate G d m ∧ Minimal G d m n := by
  classical
  induction n with
  | zero => exact ⟨l,c,fun _ _ _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ n ih =>
    obtain ⟨m,cm,lm⟩ := ih (by omega)
    let j : Index := ⟨n,by omega⟩
    let S := Finset.univ.filter fun p : Line =>
      Candidate G d p ∧ ∀ i : Index, i.val<n → p i=m i
    have mem (p : Line) : p ∈ S ↔ Candidate G d p ∧ ∀ i : Index, i.val<n → p i=m i :=
      by simp [S]
    obtain ⟨p,hp,lp⟩ := S.exists_min_image (fun p => p j)
      ⟨m,(mem m).mpr ⟨cm,fun _ _ => rfl⟩⟩
    obtain ⟨cp,ep⟩ := (mem p).mp hp
    refine ⟨p,cp,?_⟩
    intro q cq k hk e
    by_cases h : k.val<n
    · rw [ep k h]
      exact lm q cq k h (fun i hi => (e i hi).trans (ep i (by omega)))
    · have eq : k=j := Fin.ext (by change k.val=n; omega)
      subst k
      exact lp q ((mem q).mpr ⟨cq,fun i hi => (e i hi).trans (ep i hi)⟩)

def till (l : Line) (n : ℕ) := (letters l).take n

lemma read_till (i : Index) (n : ℕ) (h : i.val < (till l n).length) :
    read (till l n) i = l i := by
  unfold till at h ⊢
  rw [read,List.getElem?_eq_getElem h,List.getElem_take]
  change (letters l)[i.val]'(show i.val < 18 from i.isLt) = l i
  fin_cases i <;> rfl

lemma orient_till (z : ℕ) (i : Index) (n : ℕ)
    (h : (slot z i).val < (till l n).length) :
    orient d (read (till l n)) z i = orient d l z i := by
  unfold orient
  rw [read_till _ _ h]

lemma no_earlier (A : Candidate G d l) (M : Minimal G d l 18) (n z : ℕ)
    (r : Fin 6) (k : Index) : earlier d (till l n) z r k ≠ true := by
  intro h
  simp only [earlier,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨hk,hh,lt⟩,eq⟩ := h
  rw [orient_till _ _ _ hh,read_till _ _ hk] at lt
  apply (not_lt_of_ge (M _ (A.move z r) k k.isLt ?_)) lt
  intro i hi
  obtain ⟨a,b⟩ := eq i.val hi
  have e : (i.val : Index) = i := by simp
  rw [e] at a b
  rw [orient_till _ _ _ a,read_till _ _ (hi.trans hk)] at b
  exact b

lemma no_clash (A : Face G d f a l) (hg : Girth G) (h32 : ¬SimpleGraph.cycleGraph 32 ⊑ G)
    (n z y : ℕ) : clash d (till l n) z y ≠ true := by
  intro h
  simp only [clash,four,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold conflict at h
  obtain ⟨⟨⟨e0,e1,e2,e3⟩,f0,f1,f2,f3⟩,c⟩ := h
  rw [orient_till _ _ _ e0,orient_till _ _ _ e1,orient_till _ _ _ e2,orient_till _ _ _ e3,
    orient_till _ _ _ f0,orient_till _ _ _ f1,orient_till _ _ _ f2,orient_till _ _ _ f3] at c
  obtain ⟨b,B⟩ := A.rebase z
  obtain ⟨u,U⟩ := A.rebase y
  exact B.no_conflict U hg h32 c

lemma no_complete (A : Face G d f a l) (hg : Girth G)
    (h32 : ¬SimpleGraph.cycleGraph 32 ⊑ G) (np : ¬Periodic l)
    (n z : ℕ) : complete d (till l n) z ≠ true := by
  intro h
  rw [complete,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨len,t⟩ := h
  have ll : (letters l).length=18 := rfl
  unfold till at len t
  rw [List.length_take,ll] at len
  rw [List.take_of_length_le (show (letters l).length ≤ n by omega),
      admissible A.forward] at t
  have hw := A.U.transport (a 0) (follows_face A.step)
  have nb := no_bad A.U.inj A.U.adj A.U.inv hg h32 (a 0) (hw.result A.U.inv z)
  simp only [Bool.or_eq_true,Bool.not_true, Bool.false_eq_true,false_or,decide_eq_true_eq] at t
  exact np (periodic_of_rotate (t.resolve_right nb))

lemma next_prefix (A : Face G d f a l) (i : Index) (hi : i.val < 17) :
    ∃ b, extend d (till l (i.val+1)) b = till l (i.val+2) := by
  have h : (till l (i.val+1)).getLastD 0=l i := by
    clear hi
    fin_cases i <;> rfl
  have ht : till l (i.val+2) = till l (i.val+1) ++ [l (i+1)] := by
    fin_cases i <;> first | rfl | exact (lt_irrefl 17 hi).elim
  rw [ht]
  rcases next_choices _ _ _ (A.forward i) with x|x
  · exact ⟨false,by rw [extend,h,x]⟩
  · exact ⟨true,by rw [extend,h,x]⟩

end Eighteen.Labels
end

section
/-
# Period six for directed labels

If a counterexample exists, there is a lexicographically least
counterexample. Its initial label is one of three choices, and extending
to the next label always follows one of two branches. A checked prefix
tree therefore rules out every counterexample.
-/

namespace Eighteen.Labels
open SimpleGraph Function Finset
open Fin.NatCast

variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V} {a : Ring V} {l : Line}

lemma no_leaf (C : Candidate G d l) (M : Minimal G d l 18) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G) (n q : ℕ) : leaf d (till l n) q ≠ true := by
  obtain ⟨f,a,A⟩ := C.2
  simp only [leaf]
  split
  · exact no_earlier C M _ _ _ _
  split
  · exact no_clash A hg h32 _ _ _
  · exact no_complete A hg h32 C.1 _ _

lemma no_check (C : Candidate G d l) (M : Minimal G d l 18) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G)
    (m i q : ℕ) (hm : m+i=17) : check d m (till l (i+1)) q ≠ true := by
  induction m generalizing i q with
  | zero => rw [check]; exact no_leaf C M hg h32 _ _
  | succ m ih =>
    rw [check]
    split
    · intro h
      obtain ⟨f,a,A⟩ := C.2
      obtain ⟨b,he⟩ := next_prefix A ⟨i,by omega⟩ (by simpa using
        (show i < 17 by omega))
      rw [Bool.and_eq_true] at h
      change extend d (till l (i+1)) b = till l (i+2) at he
      cases b
      · exact ih (i+1) _ (by omega) (he ▸ h.1)
      · exact ih (i+1) _ (by omega) (he ▸ h.2)
    · exact no_leaf C M hg h32 _ _

theorem Uniform.period (U : Uniform G d f) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G)
    (ha : Good G a) (hl : ∀ i, f (l i) (a i) = a (i+1)) : Periodic l := by
  by_contra np
  obtain ⟨m,C,M⟩ := choose_minimum (G:=G) (d:=d) (l:=l) ⟨np,f,a,U,ha,hl⟩ 18 le_rfl
  obtain ⟨q,h⟩ := check_all d (m 0)
  exact no_check C M hg h32 17 0 q rfl h

end Eighteen.Labels
end

section
open Fin.NatCast
namespace Eighteen.Labels

/-
# The period-six orbits

For a cyclic word with period six, twelve choices give all starts and
directions. A rich orbit realizes every ordered pair of distinct ports,
and the pair determines all subsequent labels. An exceptional orbit
in the self-inverse case bears a marker at one of its two initial ports.
-/
abbrev Six := Fin 6
abbrev Twelve := Fin 12

def first (i : Six) : Index := ⟨i.val,by omega⟩
def move (j : Twelve) := if j.val < 6 then j.val else j.val+12
def spin (d : Bool) (l : Line) (j : Twelve) := orient d l (move j)
def pair (d : Bool) (l : Line) (j : Twelve) : Letter × Letter :=
  (spin d l j 0, back d (spin d l j 5))

def Rich (d : Bool) (l : Line) : Prop :=
  (∀ x y : Letter, x ≠ y → ∃ j, pair d l j = (x,y)) ∧
  (∀ j k, pair d l j = pair d l k → ∀ i : Six, spin d l j (first i) = spin d l k (first i))
instance (d : Bool) (l : Line) : Decidable (Rich d l) := by unfold Rich; infer_instance

def Pure (d : Bool) (l : Line) : Prop :=
  ∃ p, back d p=p ∧ ∀ i : Six, l (first i) ≠ p
instance (d : Bool) (l : Line) : Decidable (Pure d l) := by unfold Pure; infer_instance

def Mark (l : Line) (p : Letter) : Prop :=
  ∀ x y : Letter, p ≠ x → p ≠ y → x ≠ y → ∃ j, spin false l j 0 = p ∧
    spin false l j 1 = x ∧ spin false l j 2 = p ∧ spin false l j 3 = y
instance (l : Line) (p : Letter) : Decidable (Mark l p) := by unfold Mark; infer_instance

def Smooth (d : Bool) (l : Line) : Prop :=
  ∀ i : Six, back d (l (first i)) ≠ l (first i + 1)
instance (d : Bool) (l : Line) : Decidable (Smooth d l) := by unfold Smooth; infer_instance

def wrap (a b c d e f : Letter) : Line := fun i =>
  match i.val % 6 with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

def selfCases (l : Line) : Prop :=
  Smooth false l → Pure false l ∨ Rich false l ∨
    ∃ p, (p=l 0 ∨ p=l 5) ∧ Mark l p
instance (l : Line) : Decidable (selfCases l) := by unfold selfCases; infer_instance

def mixedCases (l : Line) : Prop :=
  Smooth true l → Pure true l ∨ Rich true l ∨
    ∃ i j : Twelve, conflict (spin true l i) (spin true l j)
instance (l : Line) : Decidable (mixedCases l) := by unfold mixedCases; infer_instance

end Eighteen.Labels
end

section
namespace Eighteen.Labels

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private def selfSync : PLift (∀ a b c d e f, selfCases (wrap a b c d e f)) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
private def mixedSync : PLift (∀ b c d e, mixedCases (wrap 1 b c d e 1)) :=
  ⟨by decide +kernel⟩

theorem self_cases (a b c d e f : Letter) : selfCases (wrap a b c d e f) :=
  selfSync.down a b c d e f

theorem mixed_cases (b c d e : Letter) : mixedCases (wrap 1 b c d e 1) :=
  mixedSync.down b c d e

end Eighteen.Labels
end

section
/-
# Periodic label traces

Six initial edges determine the labelled circuit. Every port pair can
be realized by reading a shortest cycle through the corresponding turn.
-/
namespace Eighteen.Labels
open SimpleGraph Function Finset
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V}
variable {l m : Line} {a b : Ring V}

lemma Periodic.agree (hl : Periodic l) (hm : Periodic m)
    (e : ∀ i : Six, l (first i)=m (first i)) : l=m := by
  funext i
  obtain ⟨j,hj⟩ := (by decide : ∀ t : Index, ∃ j : Six, t=first j ∨
    t=first j+6 ∨ t=first j+6+6) i
  rcases hj with rfl|rfl|rfl
  · exact e j
  · rw [hl,hm,e]
  · rw [hl,hm,hl,hm,e]

lemma Periodic.wrapped (hl : Periodic l) :
    l = wrap (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) := by
  apply hl.agree
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl

lemma Periodic.mod_eq (hl : Periodic l) {i j : Index} (e : i.val%6=j.val%6) :
    l i=l j := by rw [hl.wrapped]; unfold wrap; rw [e]

lemma Periodic.spin (hl : Periodic l) (d : Bool) (j : Twelve) :
    Periodic (Labels.spin d l j) := by
  intro i
  unfold Labels.spin orient
  rw [hl.mod_eq ((by decide : ∀ t : Twelve, ∀ u : Index,
    (slot (move t) (u+6)).val % 6 = (slot (move t) u).val % 6) j i)]

lemma Periodic.last (hl : Periodic l) : l 17 = l 5 := hl.mod_eq (by rfl)

lemma Uniform.label_step (U : Uniform G d f)
    (hl : ∀ i, f (l i) (a i) = a (i+1)) (hm : ∀ i, f (m i) (b i) = b (i+1))
    (i : Index) (h : a i=b i) (e : a (i+1)=b (i+1)) : l i=m i := by
  apply U.inj (a i)
  change f _ _ = f _ _
  rw [hl,e,h,hm]

lemma same_edges (hl : ∀ i, f (l i) (a i) = a (i+1))
    (hm : ∀ i, f (l i) (b i) = b (i+1)) (e0 : a 0 = b 0) : a=b := by
  have hh (n : ℕ) : a (n : Index) = b (n : Index) := by
    induction n with
    | zero => simpa only [Nat.cast_zero] using e0
    | succ n ih => rw [Nat.cast_succ,← hl,← hm,ih]
  funext i
  simpa using hh i.val

lemma Face.transport (A : Face G d f a l) (x : V) : ∃ b, Face G d f b l ∧ b 0=x := by
  obtain ⟨g,e,h⟩ := A.U.trans (a 0) x
  exact ⟨fun i => g (a i),⟨A.U,
    ⟨g.injective.comp A.good.inj,fun i => g.map_rel_iff.mpr (A.good.step i)⟩,
    fun i => (h _ _).symm.trans (congrArg g (A.step i))⟩,e⟩

lemma Face.last (A : Face G d f a l) : f (back d (l 17)) (a 0) = a 17 := by
  have e := A.U.inv (l 17) (a 17)
  rw [A.step] at e
  exact e

variable [Fintype V] [DecidableRel G.Adj]

lemma Uniform.find (U : Uniform G d f) (hd : ∀ x, G.degree x = 3) {x y : V}
    (h : G.Adj x y) : ∃ i, f i x = y := by
  rcases three hd (U.adj _ 0) (U.adj _ 1) (U.adj _ 2) h
      ((U.inj _).ne (by decide)) ((U.inj _).ne (by decide)) ((U.inj _).ne (by decide))
    with e|e|e
  · exact ⟨0,e.symm⟩
  · exact ⟨1,e.symm⟩
  · exact ⟨2,e.symm⟩

lemma Uniform.face (U : Uniform G d f) (hd : ∀ x, G.degree x = 3) (ha : Good G a) :
    ∃ l, Face G d f a l := by
  choose l hl using fun i => U.find hd (ha.step i)
  exact ⟨l,U,ha,hl⟩

lemma Uniform.thin (U : Uniform G d f) (hd : ∀ x, G.degree x = 3) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G) (a b : Ring V) (ha : Good G a) (hb : Good G b)
    (eq : ∀ i : Index, i.val ≤ 6 → a i=b i) : a=b := by
  obtain ⟨l,A⟩ := U.face hd ha
  obtain ⟨m,B⟩ := U.face hd hb
  have p := U.period hg h32 ha A.step
  have q := U.period hg h32 hb B.step
  have e : l=m := by
    apply p.agree q
    intro i
    have z : ∀ j : Six, (first j).val≤6 ∧ (first j+1).val≤6 := by decide
    exact U.label_step A.step B.step _ (eq _ (z i).1) (eq _ (z i).2)
  subst m
  exact same_edges A.step B.step (eq 0 (by decide))

lemma Uniform.realize (U : Uniform G d f) (hd : ∀ x, G.degree x = 3) (hg : Girth G)
    (h32 : ¬cycleGraph 32 ⊑ G)
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty)
    (x : V) (i j : Letter) (ij : i≠j) :
    ∃ a l, Face G d f a l ∧ Periodic l ∧ l 0=i ∧ back d (l 5)=j := by
  obtain ⟨a,h⟩ := full x _ _ (U.adj x i) (U.adj x j) ((U.inj x).ne ij)
  obtain ⟨ha,rfl,h1,h17⟩ := Eighteen.mt.mp h
  obtain ⟨l,A⟩ := U.face hd ha
  have p := U.period hg h32 ha A.step
  refine ⟨a,l,A,p,U.inj _ ((A.step 0).trans h1),?_⟩
  rw [← p.last]
  exact U.inj _ (A.last.trans h17)

end Eighteen.Labels
end

section
/-
# Full turns force a pure or a rich orbit

If all labels are self-inverse, distinct markers p and q would give
traces p q p r and r q p q for the third label r. These traces disagree
on both sides of their common q p, creating a forbidden 32-cycle.
Choosing a second turn away from an exceptional marker therefore suffices.
With a mutually inverse pair, use the turn between these two labels.
-/
namespace Eighteen.Labels
open SimpleGraph Function Finset
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V}
variable {l m : Line} {a b : Ring V}

lemma marker_unique (A : Face G false f a l) (B : Face G false f b m)
    (hg : Girth G) (h32 : ¬cycleGraph 32 ⊑ G)
    {p q : Letter} (u : Mark l p) (v : Mark m q) : p=q := by
  by_contra ne
  obtain ⟨r,pr,qr⟩ := (by decide : ∀ s t : Letter, ∃ r, s ≠ r ∧ t ≠ r) p q
  obtain ⟨j,j0,j1,j2,j3⟩ := u q r ne pr qr
  obtain ⟨k,k0,k1,k2,k3⟩ := v p r (Ne.symm ne) qr pr
  obtain ⟨c,C⟩ := A.rebase (move j)
  obtain ⟨e,E⟩ := B.rebase (move k)
  obtain ⟨t,T⟩ := E.rebase 21
  apply C.no_conflict T hg h32
  change conflict (spin false l j) (orient false (spin false m k) 21)
  change spin false l j 0 ≠ spin false m k 3 ∧ spin false l j 1 = spin false m k 2 ∧
    spin false l j 2=spin false m k 1 ∧ spin false l j 3 ≠ spin false m k 0
  exact ⟨by rw [j0,k3];exact pr,j1.trans k2.symm,j2.trans k1.symm,by rw [j3,k0];exact qr.symm⟩

lemma self (A : Face G false f a l) (p : Periodic l) :
    Pure false l ∨ Rich false l ∨ ∃ x, (x=l 0 ∨ x=l 5) ∧ Mark l x := by
  have h : selfCases l := by
    rw [p.wrapped]
    exact self_cases _ _ _ _ _ _
  exact h (fun i => A.forward (first i))

lemma mixed (A : Face G true f a l) (p : Periodic l) (h0 : l 0=1) (h5 : back true (l 5)=2)
    (hg : Girth G) (h32 : ¬cycleGraph 32 ⊑ G) : Pure true l ∨ Rich true l := by
  have h : mixedCases l := by
    have e5 : l 5=1 := by
      rw [← back_back true (l 5),h5]
      rfl
    rw [p.wrapped,h0,e5]
    exact mixed_cases _ _ _ _
  rcases h (fun i => A.forward (first i)) with u|v|⟨i,j,hij⟩
  · exact .inl u
  · exact .inr v
  · obtain ⟨b,B⟩ := A.rebase (move i)
    obtain ⟨c,C⟩ := A.rebase (move j)
    exact (B.no_conflict C hg h32 hij).elim

variable [Fintype V] [DecidableRel G.Adj]
theorem Uniform.classify (U : Uniform G d f)
    (hd : ∀ x, G.degree x = 3) (hg : Girth G) (h32 : ¬cycleGraph 32 ⊑ G)
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty)
    (x : V) : ∃ a l, Face G d f a l ∧ Periodic l ∧ (Pure d l ∨ Rich d l) := by
  obtain ⟨a,l,A,p,al,bl⟩ := U.realize hd hg h32 full x 1 2 (by decide)
  cases d
  · rcases self A p with h|h|⟨y,_,e⟩
    · exact ⟨a,l,A,p,.inl h⟩
    · exact ⟨a,l,A,p,.inr h⟩
    obtain ⟨r,s,ne,yr,ys⟩ := (by decide : ∀ t : Letter,
      ∃ r s, r ≠ s ∧ t ≠ r ∧ t ≠ s) y
    obtain ⟨b,m,B,q,am,bm⟩ := U.realize hd hg h32 full x r s ne
    change m 5=s at bm
    rcases self B q with h|h|⟨z,hz,g⟩
    · exact ⟨b,m,B,q,.inl h⟩
    · exact ⟨b,m,B,q,.inr h⟩
    have yz := marker_unique A B hg h32 e g
    rcases hz with h|h
    · exact (yr (yz.trans (h.trans am))).elim
    · exact (ys (yz.trans (h.trans bm))).elim
  · exact ⟨a,l,A,p,mixed A p al bl hg h32⟩

end Eighteen.Labels
end

section
/-
# Selecting an orbit of shortest cycles
A rich orbit supplies a family of faces closed under reindexing. Its
uniqueness is internal to the selected family. The six-edge continuation
property proved earlier applies to every shortest cycle.
-/
namespace Eighteen.Labels
open SimpleGraph Function Finset
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V}
variable {l m : Line} {a b : Ring V}

set_option maxHeartbeats 2000000 in
private def shiftSlots : PLift (∀ (j : Twelve) (k : Index), ∃ t : Twelve,
    (move j < 18 ↔ move t < 18) ∧ ∀ i : Index,
      (slot (move j) (k+i)).val%6 = (slot (move t) i).val%6) :=
  ⟨by decide +kernel⟩

private def flipSlots : PLift (∀ j : Twelve, ∃ t : Twelve,
    (move j < 18 ↔ ¬move t < 18) ∧ ∀ i : Index,
      (slot (move j) (-(i+1))).val%6 = (slot (move t) i).val%6) :=
  ⟨by decide +kernel⟩

def Chosen (G : SimpleGraph V) (d : Bool) (f : Letter → V → V) (l : Line)
    (a : Ring V) := ∃ j : Twelve, Face G d f a (spin d l j)

lemma Chosen.rot (p : Periodic l) (A : Chosen G d f l a) (k : Index) :
    Chosen G d f l (Eighteen.rot a k) := by
  obtain ⟨j,F⟩ := A
  obtain ⟨t,h,z⟩ := shiftSlots.down j k
  refine ⟨t,F.U,F.good.rot k,?_⟩
  intro i
  have e : spin d l j (k+i) = spin d l t i := by
    simp only [spin,orient,h,p.mod_eq (z i)]
  rw [← e]
  simp only [Eighteen.rot,← add_assoc,F.step]

lemma Chosen.flip (p : Periodic l) (A : Chosen G d f l a) :
    Chosen G d f l (Eighteen.flip a) := by
  obtain ⟨j,F⟩ := A
  obtain ⟨t,h,z⟩ := flipSlots.down j
  refine ⟨t,F.U,F.good.flip,?_⟩
  intro i
  have e : back d (spin d l j (-(i+1))) = spin d l t i := by
    simp only [spin,orient,h,p.mod_eq (z i)]
    by_cases t' : move t < 18 <;> simp only [t',not_true_eq_false,if_false,
      not_false_eq_true,if_true,back_back]
  rw [← e]
  have h' := F.U.inv (spin d l j (-(i+1))) (a (-(i+1)))
  rw [F.step, show -(i+1)+1 = -i by abel] at h'
  exact h'

lemma Rich.one (p : Periodic l) (R : Rich d l)
    (ca : Chosen G d f l a) (cb : Chosen G d f l b)
    (e0 : a 0=b 0) (e1 : a 1=b 1) (e17 : a 17=b 17) : a=b := by
  obtain ⟨j,A⟩ := ca
  obtain ⟨t,B⟩ := cb
  have ej := p.spin d j
  have et := p.spin d t
  have hp : pair d l j=pair d l t := by
    apply Prod.ext
    · exact A.U.label_step A.step B.step 0 e0 e1
    · change back d (spin d l j 5)=back d (spin d l t 5)
      rw [← ej.last,← et.last,A.U.label_step A.step B.step 17 e17 e0]
  have el := ej.agree et (R.2 j t hp)
  have step := B.step
  rw [← el] at step
  exact same_edges A.step step e0

variable [Fintype V] [DecidableRel G.Adj]

lemma Rich.realize (A : Face G d f a l) (p : Periodic l) (R : Rich d l)
    (hd : ∀ x, G.degree x = 3)
    (x u v : V) (hu : G.Adj x u) (hv : G.Adj x v) (hne : u≠v) :
    ∃ c, Good G c ∧ Chosen G d f l c ∧ c 0=x ∧ c 1=u ∧ c 17=v := by
  obtain ⟨i,rfl⟩ := A.U.find hd hu
  obtain ⟨j,rfl⟩ := A.U.find hd hv
  obtain ⟨t,h⟩ := R.1 i j (fun e => hne (by rw [e]))
  obtain ⟨b,B⟩ := A.rebase (move t)
  obtain ⟨c,C,hx⟩ := B.transport x
  change Face G d f c (spin d l t) at C
  have h1 : spin d l t 0=i := congrArg Prod.fst h
  have h2 : back d (spin d l t 5)=j := congrArg Prod.snd h
  refine ⟨c,C.good,⟨t,C⟩,hx,?_,?_⟩
  · rw [← hx,← h1];exact (C.step 0).symm
  · rw [← hx,← h2,← (p.spin d t).last];exact C.last.symm

theorem Rich.solved (A : Face G d f a l) (p : Periodic l) (R : Rich d l)
    (hd : ∀ x, G.degree x = 3) (hg : Girth G)
    (odd : ∀ k : ℕ, 1 ≤ k → ¬cycleGraph (2*k+1) ⊑ G)
    (h32 : ¬cycleGraph 32 ⊑ G) : cycleGraph 64 ⊑ G :=
  Eighteen.selected hd hg odd (Chosen G d f l)
    (fun _ c => Chosen.rot p c) (fun _ c => Chosen.flip p c)
    (R.realize A p hd) (fun _ _ _ _ => R.one p)
    (A.U.thin hd hg h32) (a 0)

end Eighteen.Labels
end

section
/-
# A missing self-inverse label
Deleting this label leaves precisely two incident edges at each
vertex. A single shortest circuit avoiding the label transports to
all vertices. Any two transported circuits that meet have the same
support, giving a spanning family of octadecagons.
-/
namespace Eighteen.Labels
open SimpleGraph Function Finset
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V}
variable {l m : Line} {a b : Ring V} {p : Letter}

def Avoid (f : Letter → V → V) (p : Letter) (a : Ring V) :=
  ∀ i, a (i+1) ≠ f p (a i)

lemma Face.copy (A : Face G d f a l) :
    ∃ C : (cycleGraph 18).Copy G, ∀ i, C i = a i := by
  refine ⟨{ toHom := {toFun := a, map_rel' := ?_}, injective' := A.good.inj },fun _ => rfl⟩
  intro i j h
  rw [cycleGraph_adj] at h
  rcases h with h|h
  · rw [show i=j+1 from (sub_eq_iff_eq_add').mp h]
    exact (A.good.step j).symm
  · rw [show j=i+1 from (sub_eq_iff_eq_add').mp h]
    exact A.good.step i

lemma Face.avoid (A : Face G d f a l) (q : Periodic l) (h : ∀ i : Six, l (first i)≠p) :
    Avoid f p a := by
  intro i e
  have hl : l i = p := A.U.inj _ ((A.step i).trans e)
  obtain ⟨j,hj⟩ := (by decide : ∀ i : Index, ∃ j : Six, (first j).val%6=i.val%6) i
  exact h j ((q.mod_eq hj).trans hl)

variable [Fintype V] [DecidableRel G.Adj]

lemma Avoid.stay (U : Uniform G d f) (hp : back d p=p)
    (hd : ∀ x, G.degree x = 3) (B : (cycleGraph 18).Copy G) (hb : Avoid f p B)
    {x y : V} (hx : x ∈ Set.range B) (h : G.Adj x y) (hn : y ≠ f p x) :
    y ∈ Set.range B := by
  obtain ⟨i,rfl⟩ := hx
  have g := goodCopy B
  have e : i+17+1=i := (by decide : ∀ j : Index, j+17+1=j) i
  have rev := (g.step (i+17)).symm
  rw [e] at rev
  have n : B (i+17) ≠ f p (B i) := by
    intro t
    apply hb (i+17)
    rw [e,t]
    simpa only [hp] using (U.inv p (B i)).symm
  have ne : B (i+1) ≠ B (i+17) :=
    B.injective.ne ((by decide : ∀ j : Index, j+1 ≠ j+17) i)
  rcases three hd (U.adj _ p) (g.step i) rev h (hb i).symm n.symm ne with h|h|h
  · exact (hn h).elim
  · exact ⟨_,h.symm⟩
  · exact ⟨_,h.symm⟩

lemma Avoid.propagate (U : Uniform G d f) (hp : back d p=p)
    (hd : ∀ x, G.degree x = 3) (A B : (cycleGraph 18).Copy G)
    (ha : Avoid f p A) (hb : Avoid f p B) (x : V) (hx : x ∈ Set.range A)
    (hy : x ∈ Set.range B) : Set.range A ⊆ Set.range B := by
  obtain ⟨i,rfl⟩ := hx
  have all (n : ℕ) : A (i + (n : Index)) ∈ Set.range B := by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact hb.stay U hp hd B ih ((goodCopy A).step _) (ha _)
  rintro _ ⟨j,rfl⟩
  simpa using all (j-i).val

theorem Pure.solved (A : Face G d f a l) (q : Periodic l) (P : Pure d l)
    (hd : ∀ x, G.degree x = 3) (hg : Girth G)
    (odd : ∀ k : ℕ, 1 ≤ k → ¬cycleGraph (2*k+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨p,hp,h⟩ := P
  refine Octadecagon.tiled (a 0) (fun x => (hd x).ge)
    ⟨{C | Avoid f p C},?_,?_⟩ hg odd
  · intro y
    obtain ⟨b,B,e⟩ := A.transport y
    obtain ⟨C,t⟩ := B.copy
    refine ⟨C,?_,(t 0).trans e⟩
    change Avoid f p C
    intro i
    rw [t,t]
    exact B.avoid q h i
  · intro C c D e y hy hy'
    exact Set.Subset.antisymm
      (Avoid.propagate A.U hp hd C D c e y hy hy')
      (Avoid.propagate A.U hp hd D C e c y hy' hy)

end Eighteen.Labels
end

section
/-
# Girth eighteen with three invariant directed labels

The automorphisms preserving the labels act transitively. In particular,
one need not assume that every automorphism preserves them.
-/
namespace Eighteen.Labels
open SimpleGraph Function Finset
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V}
variable [Fintype V] [DecidableRel G.Adj]

theorem Uniform.dyadic (U : Uniform G d f)
    (hd : ∀ x, G.degree x = 3) (hg : Girth G)
    (odd : ∀ k : ℕ, 1 ≤ k → ¬cycleGraph (2*k+1) ⊑ G)
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty)
    (x : V) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact ⟨5,by decide,h32⟩
  obtain ⟨a,l,A,p,h|h⟩ := U.classify hd hg h32 full x
  · exact h.solved A p hd hg odd
  · exact ⟨6,by decide,h.solved A p hd hg odd h32⟩

end Eighteen.Labels
end

section
open SimpleGraph Function
open Fin.NatCast
/- Adapted from the matching-action lemmas for girth fourteen. -/
namespace Eighteen.Ports
variable {V : Type} {G : SimpleGraph V} {M : V → V}
structure Action (G : SimpleGraph V) (M : V → V) [Fintype V] [DecidableRel G.Adj] : Prop where
  hd : ∀ x, G.degree x=3
  hg : Girth G
  ma : ∀ x, G.Adj x (M x)
  inv : ∀ x, M (M x) = x
  equiv : ∀ g : G ≃g G, ∀ x, M (g x)=g (M x)
  nt : ∀ x u y v, G.Adj x u → u ≠ M x → G.Adj y v → v ≠ M y →
    ∃ g : G ≃g G, g x = y ∧ g u = v

end Eighteen.Ports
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
/- Adapted from the matching-action lemmas for girth fourteen. -/
namespace Eighteen.Ports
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

end Eighteen.Ports
end

section
open SimpleGraph Function
open Fin.NatCast

/- Adapted from the matching-action lemmas for girth fourteen. -/
namespace Eighteen.Ports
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

end Eighteen.Ports
end

section
namespace Eighteen.Ports
open SimpleGraph Function Finset
open Labels
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V}
variable [Fintype V] [DecidableRel G.Adj]

theorem labelled_dyadic (L : Labelled G)
    (hd : ∀ x, G.degree x = 3) (hg : Girth G)
    (odd : ∀ k : ℕ, 1 ≤ k → ¬cycleGraph (2*k+1) ⊑ G)
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty)
    (x : V) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨f,hf,adj,hs,hi⟩ := L
  obtain ⟨d,hinv⟩ : ∃ d : Bool, Inverts d f := by
    rcases hi with hi|⟨h0,h1,h2⟩
    · exact ⟨false,fun i z => hi z i⟩
    · refine ⟨true,fun i z => ?_⟩
      fin_cases i
      · exact h0 z
      · exact h2 z
      · exact h1 z
  exact Uniform.dyadic (G:=G) (d:=d) (f:=f) ⟨hf,adj,hs,hinv⟩ hd hg odd full x

theorem fixed_dyadic (hd : ∀ x, G.degree x = 3) (hg : Girth G)
    (ht : ∀ x y, ∃ g : G ≃g G, g x=y)
    (odd : ∀ k : ℕ, 1 ≤ k → ¬cycleGraph (2*k+1) ⊑ G)
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty)
    (x : V) (hfix : Fixed G) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G :=
  labelled_dyadic (labelled hd ht x hfix) hd hg odd full x

end Eighteen.Ports
end

section
/-
# Arc-transitivity forces unique continuation

In a cubic arc-transitive graph every turn lies on the same number of
shortest cycles. At an edge, if one entrance admits two exits, then
either exit admits both entrances. Otherwise reversing all cycles
through that exit would inject one turn into a strict subset of another
of equal size. Arc-transitivity now allows both ends of a single turn
to branch, contradicting the two-edge overlap obstruction.
-/
namespace Eighteen.Ports
open SimpleGraph Function Finset
open Missing
open Fin.NatCast
open scoped Classical
variable {V : Type} {G : SimpleGraph V}
variable [Fintype V] [DecidableRel G.Adj]
variable {a b c : Ring V}

lemma ArcTrans.turn_eq (T : ArcTrans G) (hd : ∀ x, G.degree x = 3)
    (ga : Good G a) (gb : Good G b) :
    (turn G (a 0) (a 1) (a 17)).card = (turn G (b 0) (b 1) (b 17)).card := by
  have star {z : Ring V} (gz : Good G z) : ∃ y, Star G (z 0) y (z 1) (z 17) := by
    have h : G.Adj (z 0) (z 17) := (gz.step 17).symm
    obtain ⟨y,hy,h1,h2⟩ := fourth hd (gz.step 0) h (gz.inj.ne (by decide))
    exact ⟨y,hy,gz.step 0,h,h1.symm,h2.symm,gz.inj.ne (by decide)⟩
  have ht (x y : V) : ∃ g : G ≃g G, g x = y := by
    obtain ⟨u,hu⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [hd];decide)
    obtain ⟨v,hv⟩ := (G.degree_pos_iff_exists_adj y).mp (by rw [hd];decide)
    obtain ⟨g,h,_⟩ := T x u y v hu hv
    exact ⟨g,h⟩
  obtain ⟨u,A⟩ := star ga
  obtain ⟨v,B⟩ := star gb
  obtain ⟨g,e0,e1⟩ := T _ _ _ _ A.e B.e
  have h := side_map g (a 0) u
  rw [e0,e1] at h
  have t := Missing.uniform (G:=G) ht (a 0) (b 0)
  rw [A.total hd,B.total hd,h] at t
  omega

lemma ArcTrans.opposite (T : ArcTrans G) (hd : ∀ x, G.degree x = 3)
    (ga : Good G a) (gb : Good G b) (gc : Good G c)
    (h0 : b 0=a 0) (h1 : b 1=a 1) (h17 : b 17=a 17) (h2 : a 2 ≠ b 2)
    (e0 : c 0=a 1) (e1 : c 1=a 0) (e17 : c 17=a 2) :
    ∃ d, Good G d ∧ d 0=c 0 ∧ d 1=c 1 ∧ d 17=c 17 ∧ d 2≠c 2 := by
  by_cases e2 : c 2=a 17
  · by_contra! h
    let U := turn G (c 0) (c 1) (c 17)
    let W := turn G (a 0) (a 1) (a 17)
    have sub : U.image rev ⊆ W := by
      intro z hz
      obtain ⟨d,hd',rfl⟩ := mem_image.mp hz
      obtain ⟨gd,d0,d1,d17⟩ := Eighteen.mt.mp hd'
      exact Eighteen.mt.mpr ⟨gd.rev,d1.trans e1,d0.trans e0,(h d gd d0 d1 d17).trans e2⟩
    have inj : Injective (rev (V:=V)) := by
      intro s t e
      funext i
      simpa [rev] using congrFun e (1-i)
    have eq : U.image rev = W := eq_of_subset_of_card_le sub (by
      rw [card_image_of_injective _ inj]; exact (T.turn_eq hd gc ga).ge)
    have mem : b ∈ W := Eighteen.mt.mpr ⟨gb,h0,h1,h17⟩
    rw [← eq] at mem
    obtain ⟨d,hd',e⟩ := mem_image.mp mem
    exact h2 (e17.symm.trans ((Eighteen.mt.mp hd').2.2.2.symm.trans (congrFun e 2)))
  · exact ⟨_,ga.rev,e0.symm,e1.symm,e17.symm,Ne.symm e2⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma no_both (hg : Girth G) (h32 : ¬cycleGraph 32 ⊑ G)
    (ga : Good G a) (gb : Good G b)
    (h0 : b 0=a 0) (h1 : b 1=a 1) (h17 : b 17=a 17) :
    b 2=a 2 ∨ b 16=a 16 :=
  (gb.atIndex 17).hover (ga.atIndex 17) hg h32 h17 h0 h1

lemma ArcTrans.determined (T : ArcTrans G) (hd : ∀ x, G.degree x = 3)
    (hg : Girth G) (h32 : ¬cycleGraph 32 ⊑ G)
    (ga : Good G a) (gb : Good G b)
    (h0 : b 0=a 0) (h1 : b 1=a 1) (h17 : b 17=a 17) : b 2=a 2 := by
  by_contra ne
  obtain ⟨g,u,v⟩ := T (a 0) (a 1) (a 17) (a 0) (ga.step 0) (ga.step 17)
  have n := g.injective.ne ne
  have z : a 17 ≠ g (a 2) := by rw [← u]; exact g.injective.ne (ga.inj.ne (by decide))
  have y : a 17 ≠ g (b 2) := by rw [← u,← h0]; exact g.injective.ne (gb.inj.ne (by decide))
  have h : G.Adj (a 0) (g (a 2)) := by rw [← v,g.map_rel_iff];exact ga.step 1
  have k : G.Adj (a 0) (g (b 2)) := by rw [← v,← h1,g.map_rel_iff];exact gb.step 1
  have alt : ∃ d, Good G d ∧ d 0=a 0 ∧ d 1=a 17 ∧ d 17=a 1 ∧ d 2≠a 16 := by
    rcases three hd (show G.Adj (a 0) (a 17) from (ga.step 17).symm) h k (ga.step 0)
        z y (Ne.symm n) with e|e|e
    · exact (ga.inj.ne (by decide : (1 : Fin 18) ≠ 17) e).elim
    · exact T.opposite hd (ga.map g) (gb.map g) ga.flip
        (congrArg g h0) (congrArg g h1) (congrArg g h17) (Ne.symm n) v.symm u.symm e
    · exact T.opposite hd (gb.map g) (ga.map g) ga.flip
        (congrArg g h0.symm) (congrArg g h1.symm) (congrArg g h17.symm) n
        (v.symm.trans (congrArg g h1.symm)) (u.symm.trans (congrArg g h0.symm)) e
  obtain ⟨d,gd,d0,d1,d17,d2⟩ := alt
  have a16 := (no_both hg h32 ga gb h0 h1 h17).resolve_left ne
  have ad := (no_both hg h32 ga gd.flip d0 d17 d1).resolve_right d2
  have bd := (no_both hg h32 gb gd.flip (d0.trans h0.symm) (d17.trans h1.symm)
    (d1.trans h17.symm)).resolve_right (fun e => d2 (e.trans a16))
  exact ne (bd.symm.trans ad)

theorem arc_unique (hd : ∀ x, G.degree x = 3) (T : ArcTrans G)
    (hg : Girth G) (h32 : ¬cycleGraph 32 ⊑ G) (x u v : V) :
    (turn G x u v).card ≤ 1 := by
  have all (n : ℕ) (s t : Ring V) (gs : Good G s) (gt : Good G t)
      (e0 : s 0=t 0) (e1 : s 1=t 1) (e17 : s 17=t 17) : s n=t n := by
    induction n generalizing s t with
    | zero => exact e0
    | succ n ih =>
      rw [Nat.cast_succ]
      exact ih _ _ gs.shift gt.shift e1 (T.determined hd hg h32 gt gs e0 e1 e17) e0
  apply card_le_one.mpr
  intro s hs t ht
  obtain ⟨gs,e0,e1,e17⟩ := Eighteen.mt.mp hs
  obtain ⟨gt,f0,f1,f17⟩ := Eighteen.mt.mp ht
  funext i
  simpa using all i.val s t gs gt (e0.trans f0.symm) (e1.trans f1.symm) (e17.trans f17.symm)

end Eighteen.Ports
end

section
/-
# The remaining local action

In the full-turn case only a vertex stabilizer with orbit sizes one and
two remains. Its fixed incident edge at every vertex forms an invariant
perfect matching. The other directed edges form a single orbit.
-/
namespace Eighteen.Ports
open SimpleGraph Function Finset
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem action_or_dyadic
    (hd : ∀ x, G.degree x=3) (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hg : Girth G) (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (C : (cycleGraph 18).Copy G)
    (full : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty) :
    (∃ M, Action G M) ∨ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  rcases Eighteen.Ports.cases hd ht hg (C 0) with L|A|T
  · exact .inr (labelled_dyadic L hd hg odd full (C 0))
  · exact .inl A
  · by_cases h : cycleGraph 32 ⊑ G
    · exact .inr ⟨5,by decide,h⟩
    exact .inr (Eighteen.dyadic hd hg odd full (arc_unique hd T hg h) C)

end Eighteen.Ports
end

#print axioms Eighteen.reduce_full_repeated
#print axioms Eighteen.Labels.Uniform.period
#print axioms Eighteen.Labels.Uniform.dyadic
#print axioms Eighteen.Ports.fixed_dyadic
#print axioms Eighteen.Ports.arc_unique
#print axioms Eighteen.Ports.action_or_dyadic
