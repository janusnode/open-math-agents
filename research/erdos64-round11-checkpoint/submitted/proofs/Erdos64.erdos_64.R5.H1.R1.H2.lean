import OMAReductions.R_Erdos64_erdos_64_R5_H1_R1
import Mathlib

section
/- # Dyadic cycles and dense families of shortest cycles in cubic graphs

Fix n = floor(girth / 2). Assume a finite family of shortest cycles
with nonnegative real weights whose total through each vertex is in
[K,M]. The inequality 450 n³ M + 16 (n+1) K < 2^(n−3) K suffices when
the girth is at least 48. No symmetry or coloring is required.

The argument marks a shortest cycle through a leaf in a binary frontier.
One can enter it before reaching that leaf. A given entrance mark can
come from at most two leaves, by uniqueness of paths shorter than half
the girth. The upper load controls the losses at forbidden vertices and
at obstructed exits. The lower load gives enough marked leaves.
A rational linear projection preserving finitely many signs allows
integral multiplicities throughout the graph argument.

As a consequence, if every vertex lies on some shortest cycle then
a counterexample has many distinct shortest cycles sharing a long path.
The final theorem makes the tradeoff between multiplicity and path
length explicit. This does not eliminate the high-overlap alternative.
-/

section

namespace DyadicCover
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {m r : ℕ}

/-- A finite indexed family of cycles of length m covers each vertex
between K and M times. An index may repeat a cycle. -/
def Window (G : SimpleGraph V) (m K M : ℕ) : Prop :=
  ∃ (r : ℕ) (f : Fin r → (cycleGraph m).Copy G),
    ∀ x, (univ.filter fun i => x ∈ Set.range (f i)).card ∈ Set.Icc K M

/-- Keep an index on each copy so repeated cycles retain their multiplicity. -/
structure Mark (f : Fin r → (cycleGraph m).Copy G) where
  index : Fin r

namespace Mark
variable {f : Fin r → (cycleGraph m).Copy G}

def cycle (D : Mark f) := f D.index

instance : CoeFun (Mark f) (fun _ => Fin m → V) := ⟨fun D => D.cycle⟩

theorem injective (D : Mark f) : Function.Injective D := D.cycle.injective

end Mark

theorem realize {K M : ℕ} (h : Window G m K M) :
    ∃ (r : ℕ) (f : Fin r → (cycleGraph m).Copy G) (A : V → Finset (Mark f)),
      (∀ x, (A x).card ∈ Set.Icc K M) ∧ ∀ x D, D ∈ A x ↔ x ∈ Set.range D := by
  obtain ⟨r,f,count⟩ := h
  let root (i : Fin r) : Mark f := ⟨i⟩
  have inj : Function.Injective root := fun _ _ h => congrArg Mark.index h
  let A := fun x : V => (univ.filter fun i => x ∈ Set.range (f i)).image root
  refine ⟨r,f,A,?_,?_⟩
  · intro x
    unfold A
    rw [card_image_of_injective _ inj]
    exact count _
  · rintro x ⟨j⟩
    constructor
    · intro hD
      obtain ⟨i,hi,he⟩ := mem_image.mp hD
      obtain rfl : i=j := congrArg Mark.index he
      exact (mem_filter.mp hi).2
    · intro hD
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hD⟩,rfl⟩

/-- Any finite index type can be used instead of an initial segment. -/
theorem of_indexed {I : Type} [Fintype I] (f : I → (cycleGraph m).Copy G) {K M : ℕ}
    (count : ∀ x, ∑ i, (if x ∈ Set.range (f i) then 1 else 0 : ℕ) ∈ Set.Icc K M) :
    Window G m K M := by
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,fun i => f (e i),?_⟩
  intro x
  have he : (∑ i, (if x ∈ Set.range (f (e i)) then 1 else 0 : ℕ)) ∈ Set.Icc K M := by
    rw [Equiv.sum_comp e (fun i => if x ∈ Set.range (f i) then 1 else 0)]
    exact count x
  simpa only [sum_boole,Nat.cast_id] using he

/-- A nonnegative integer weight is a number of distinct indices. -/
theorem of_integral {I : Type} [Fintype I] (f : I → (cycleGraph m).Copy G)
    (w : I → ℕ) {K M : ℕ}
    (count : ∀ x, ∑ i, (if x ∈ Set.range (f i) then w i else 0) ∈ Set.Icc K M) :
    Window G m K M := by
  apply of_indexed (fun i : Σ j, Fin (w j) => f i.1)
  intro x
  rw [Fintype.sum_sigma]
  refine Eq.mpr (congrArg (fun n => n ∈ Set.Icc K M) ?_) (count x)
  apply sum_congr rfl
  intro i _
  by_cases h : x ∈ Set.range (f i) <;> simp [h]

/-- Quantitative room for the two sectors and the path switch. -/
def Room (n K M : ℕ) : Prop :=
  450*n*n*n*M + 16*(n+1)*K < 2^(n-3)*K

end DyadicCover
end

section

namespace DyadicCover
open SimpleGraph Finset
open scoped Classical

/-- A rational linear map can be chosen to keep any finite set of strictly
positive reals positive. For each test value only finitely many coordinates
of a Hamel basis matter. Approximate the identity by rational-valued maps. -/
theorem rational_projection (S : Finset ℝ) (pos : ∀ x ∈ S, 0 < x) :
    ∃ L : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ S, 0 < L x := by
  let J := Module.Free.ChooseBasisIndex ℚ ℝ
  let b : Module.Basis J ℚ ℝ := Module.Free.chooseBasis ℚ ℝ
  let U := ⋂ x ∈ S, {a : J → ℝ | 0 < b.constr ℚ a x}
  have op : IsOpen U := by
    apply isOpen_biInter_finset
    intro x _
    apply isOpen_lt continuous_const
    simp only [Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have ne : U.Nonempty := by
    refine ⟨b,Set.mem_iInter₂.mpr ?_⟩
    intro x hx
    change 0 < b.constr ℚ (fun i => b i) x
    have e : b.constr ℚ (fun i => b i) = (LinearMap.id : ℝ →ₗ[ℚ] ℝ) :=
      b.constr_self ℚ LinearMap.id
    rw [e]
    exact pos x hx
  have dense : DenseRange (fun a : J → ℚ => fun i => (a i : ℝ)) :=
    DenseRange.piMap (X := fun _ : J => ℚ) (Y := fun _ => ℝ)
      (f := fun _ q => (q : ℝ)) fun _ => Rat.denseRange_cast
  obtain ⟨a,ha⟩ := dense.exists_mem_open op ne
  refine ⟨b.constr ℚ a,?_⟩
  intro x hx
  have h : 0 < b.constr ℚ (fun i => (a i : ℝ)) x := Set.mem_iInter₂.mp ha x hx
  have e : ((b.constr ℚ a x : ℚ) : ℝ) = b.constr ℚ (fun i => (a i : ℝ)) x := by
    simp [Module.Basis.constr_apply,Finsupp.sum,Rat.smul_def,Rat.cast_sum]
  exact (Rat.cast_pos (K := ℝ)).mp (e.symm ▸ h)

/-- Scale a rational projection so the chosen nonnegative test values
all become natural numbers. Strict inequalities stay strict by including
their positive differences in the test set. -/
theorem integer_projection (S : Finset ℝ) :
    ∃ L : ℝ →ₗ[ℚ] ℚ, (∀ x ∈ S, 0 < x → 0 < L x) ∧
      ∀ x ∈ S, 0 ≤ x → ∃ k : ℕ, L x = (k : ℚ) := by
  obtain ⟨P,hP⟩ := rational_projection (S.filter fun z => 0 < z)
    (fun _ hz => (mem_filter.mp hz).2)
  let q := fun x => (P x).toNNRat
  let K := ∏ x ∈ S, (q x).den
  have hK : 0 < K := prod_pos fun x _ => (q x).den_pos
  refine ⟨(K : ℚ) • P,?_,?_⟩
  · intro x hx pos
    rw [LinearMap.smul_apply, smul_eq_mul]
    exact mul_pos (by positivity) (hP _ (mem_filter.mpr ⟨hx,pos⟩))
  intro x hx nonneg
  have pos : 0 ≤ P x := by
    rcases nonneg.eq_or_lt with h|h
    · rw [← h,map_zero]
    · exact (hP _ (mem_filter.mpr ⟨hx,h⟩)).le
  have eq : ((q x : ℚ≥0) : ℚ) = P x := Rat.coe_toNNRat _ pos
  obtain ⟨b,h⟩ : (q x).den ∣ K := dvd_prod_of_mem _ hx
  refine ⟨b*(q x).num,?_⟩
  have e : (K : ℚ≥0) * q x = (↑(b*(q x).num) : ℚ≥0) := by
    rw [h, Nat.cast_mul, Nat.cast_mul, mul_comm _ (b : ℚ≥0), mul_assoc, NNRat.den_mul_eq_num]
  rw [LinearMap.smul_apply, smul_eq_mul, ← eq]
  exact_mod_cast e

/-- Real form of the quantitative room inequality. -/
def RoomR (n : ℕ) (K M : ℝ) : Prop :=
  ↑(450*n*n*n : ℕ)*M + ↑(16*(n+1) : ℕ)*K < ↑(2^(n-3) : ℕ)*K

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V} {m n : ℕ}

/-- Preserve both vertex-load inequalities and the strict room condition. -/
theorem of_real (f : I → (cycleGraph m).Copy G) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {K M : ℝ} (pos : 0 < K) (le : K ≤ M) (room : RoomR n K M)
    (mass : ∀ x, ∑ i, (if x ∈ Set.range (f i) then w i else 0) ∈ Set.Icc K M) :
    ∃ k l : ℕ, Window G m k l ∧ Room n k l := by
  let z := fun x => ∑ i, (if x ∈ Set.range (f i) then w i else 0)
  let δ := ↑(2^(n-3) : ℕ)*K - (↑(450*n*n*n : ℕ)*M + ↑(16*(n+1) : ℕ)*K)
  let S := ({K,M,δ} : Finset ℝ) ∪ univ.image w ∪
    univ.image (fun x => z x - K) ∪ univ.image (fun x => M - z x)
  obtain ⟨L,good,proj⟩ := integer_projection S
  have nonneg (x : ℝ) (hx : x ∈ S) (h : 0 ≤ x) : 0 ≤ L x := by
    obtain ⟨t,ht⟩ := proj x hx h
    rw [ht]
    positivity
  obtain ⟨k,hk⟩ := proj K (by simp [S]) pos.le
  obtain ⟨l,hl⟩ := proj M (by simp [S]) (pos.le.trans le)
  choose W hW using fun i => proj (w i) (by simp [S]) (hw i)
  refine ⟨k,l,of_integral f W ?_,?_⟩
  · intro x
    have lo : 0 ≤ L (z x - K) := nonneg _ (by simp [S]) (sub_nonneg.mpr (mass x).1)
    have hi : 0 ≤ L (M - z x) := nonneg _ (by simp [S]) (sub_nonneg.mpr (mass x).2)
    have eq : L (z x) = (↑(∑ i, (if x ∈ Set.range (f i) then W i else 0)) : ℚ) := by
      unfold z
      rw [map_sum,Nat.cast_sum]
      apply sum_congr rfl
      intro i _
      by_cases h : x ∈ Set.range (f i) <;> simp [h,hW]
    rw [map_sub,eq,hk,sub_nonneg] at lo
    rw [map_sub,eq,hl,sub_nonneg] at hi
    exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩
  · have hscale (a : ℕ) (x : ℝ) : L ((a : ℝ)*x) = (a : ℚ)*L x := by
      rw [← nsmul_eq_mul,← nsmul_eq_mul,map_nsmul]
    have hδ := good δ (by simp [S]) (sub_pos.mpr room)
    unfold δ at hδ
    rw [map_sub,map_add,hscale,hscale,hscale,hk,hl,sub_pos] at hδ
    unfold Room
    exact_mod_cast hδ

end DyadicCover
end

section

section

/- Count ordered endpoint pairs, reserving one position on a path
of prescribed length. The graph may have arbitrary girth. -/
namespace FarCycles.Hit
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V}

theorem union_bound {α β : Type} [DecidableEq β] (S : Finset α) (f : α → Finset β)
    (b : ℕ) (h : ∀ x ∈ S, (f x).card ≤ b) : (S.biUnion f).card ≤ S.card*b :=
  card_biUnion_le.trans ((sum_le_sum h).trans (by simp))

variable [Fintype V] [DecidableRel G.Adj]

/-- Count one arm with a forbidden incoming edge. -/
theorem arm (hd : ∀ x, G.degree x = 3) (d : ℕ) (x b : V) (e : G.Adj x b) :
    ∃ S : Finset V, S.card ≤ 2^d ∧
      ∀ z (p : G.Walk x z), p.IsPath → p.snd ≠ b → p.length = d → z ∈ S := by
  classical
  induction d generalizing x b with
  | zero =>
    refine ⟨{x},by simp,?_⟩
    intro z p _ _ hl
    cases p with
    | nil => simp
    | cons => simp at hl
  | succ d ih =>
    let U := (G.neighborFinset x).erase b
    have cu : U.card = 2 := by
      unfold U
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e),
        card_neighborFinset_eq_degree, hd]
    have ex (y : V) (hy : y ∈ U) := ih y x
      ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hy)).symm
    choose! f small reach using ex
    refine ⟨U.biUnion f,?_,?_⟩
    · have lim := union_bound U f (2^d) small
      rwa [cu,← pow_succ'] at lim
    intro z p hp back len
    cases p with
    | nil => simp at len
    | @cons _ y _ h q =>
      have hy : y ∈ U :=
        mem_erase.mpr ⟨by rw [Walk.snd_cons] at back; exact back,(G.mem_neighborFinset _ _).mpr h⟩
      have nh : q.snd ≠ x := by
        intro eq
        have hm : x ∈ q.support := eq ▸ q.getVert_mem_support 1
        exact (Walk.cons_isPath_iff _ _ |>.mp hp).2 hm
      exact mem_biUnion.mpr ⟨y,hy,reach y hy z q hp.of_cons nh
        (by rw [Walk.length_cons] at len; omega)⟩

/-- For a marked position before the final vertex, the next neighbor has
three possibilities and the remaining L edges have at most two each. -/
theorem arms (hd : ∀ x, G.degree x = 3) (L : ℕ) (v : V) (i : ℕ) (hi : i ≤ L) :
    ∃ S : Finset (V × V), S.card ≤ 3*2^L ∧
      ∀ x z (q : G.Walk x v) (r : G.Walk v z), (q.append r).IsPath →
        q.length = i → q.length+r.length = L+1 → (x,z) ∈ S := by
  classical
  let U := G.neighborFinset v
  have cu : U.card = 3 := (card_neighborFinset_eq_degree _ _).trans (hd _)
  have ex (y : V) (hy : y ∈ U) := arm hd i v y ((G.mem_neighborFinset _ _).mp hy)
  have ez (y : V) (hy : y ∈ U) := arm hd (L-i) y v ((G.mem_neighborFinset _ _).mp hy).symm
  choose! X smallX reachX using ex
  choose! Z smallZ reachZ using ez
  let f := fun y => X y ×ˢ Z y
  refine ⟨U.biUnion f,?_,?_⟩
  · rw [← cu]
    apply union_bound
    intro y hy
    rw [show (f y).card = (X y).card*(Z y).card from card_product _ _]
    have bound := Nat.mul_le_mul (smallX y hy) (smallZ y hy)
    rwa [← pow_add, Nat.add_sub_of_le hi] at bound
  intro x z q r hp qi len
  cases r with
  | nil => simp only [Walk.length_nil] at len; omega
  | @cons _ y _ h r =>
    have hy : y ∈ U := (G.mem_neighborFinset _ _).mpr h
    have left : q.reverse.snd ≠ y := by
      have hx : q.reverse.snd ∈ q.support := by
        have ht : q.reverse.snd ∈ q.reverse.support := q.reverse.getVert_mem_support 1
        simpa only [Walk.support_reverse,List.mem_reverse] using ht
      exact hp.ne_of_mem_support_of_append h.symm.ne hx (by simp)
    have right : r.snd ≠ v := by
      intro eq
      have hm : v ∈ r.support := eq ▸ r.getVert_mem_support 1
      exact ((Walk.cons_isPath_iff _ _).mp hp.of_append_right).2 hm
    refine mem_biUnion.mpr ⟨y,hy,mem_product.mpr ⟨?_,?_⟩⟩
    · exact reachX y hy x q.reverse hp.of_append_left.reverse left (by rw [Walk.length_reverse,qi])
    · exact reachZ y hy z r hp.of_append_right.of_cons right
        (by rw [Walk.length_cons] at len; omega)

end FarCycles.Hit
end

section

namespace FarCycles
open SimpleGraph Finset
variable {V : Type} [Fintype V]

/-- Count ordered pairs of endpoints of paths passing through v.
For the final position, reverse the path and reuse position zero. -/
theorem Hit.vertex {G : SimpleGraph V} [DecidableRel G.Adj] (hd : ∀ x, G.degree x = 3)
    (L : ℕ) (v : V) :
    ∃ S : Finset (V × V), S.card ≤ (L+2)*3*2^L ∧
      ∀ x z (p : G.Walk x z), p.IsPath → p.length = L+1 → v ∈ p.support → (x,z) ∈ S := by
  classical
  have ex (i : ℕ) (hi : i ∈ range (L+1)) := Hit.arms hd L v i (Nat.le_of_lt_succ (mem_range.mp hi))
  choose! f small reach using ex
  let T := (range (L+1)).biUnion f
  have h0 : 0 ∈ range (L+1) := by simp
  refine ⟨T ∪ (f 0).image Prod.swap,?_,?_⟩
  · have ht := Hit.union_bound (range (L+1)) f (3*2^L) small
    rw [card_range] at ht
    refine (card_union_le _ _).trans ((Nat.add_le_add ht (card_image_le.trans (small 0 h0))).trans ?_)
    exact le_of_eq (by ring)
  intro x z p hp len mem
  obtain ⟨q,r,_,_,rfl⟩ := hp.mem_support_iff_exists_append.mp mem
  rw [Walk.length_append] at len
  by_cases hi : q.length ≤ L
  · have hq := mem_range.mpr (Nat.lt_succ_of_le hi)
    exact mem_union_left _ (mem_biUnion.mpr ⟨q.length,hq,reach _ hq x z q r hp rfl len⟩)
  obtain rfl : v=z := by
    have hz : r.length=0 := by omega
    cases r with
    | nil => rfl
    | cons => simp at hz
  have last := reach 0 h0 v x Walk.nil (q.append r).reverse
    (by simpa using hp.reverse) rfl
    (by rw [Walk.length_nil,Walk.length_reverse,Walk.length_append,len,zero_add])
  exact mem_union_right _ (mem_image.mpr ⟨(v,x),last,rfl⟩)

/-- Hit budget for all marked vertices of F, without transitivity or
a girth condition. Each path has L+1 edges and L+2 possible positions. -/
theorem hit_count (G : SimpleGraph V) [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3)
    (L : ℕ) (F : Finset V) : ∃ R : Finset (V × V), R.card ≤ F.card * (L+2) * 3 * 2^L ∧
      ∀ x z (p : G.Walk x z), p.IsPath → p.length=L+1 →
        (∃ v ∈ p.support, v∈F) → (x,z)∈R := by
  classical
  choose f card reach using Hit.vertex hd L
  refine ⟨F.biUnion f,?_,?_⟩
  · rw [mul_assoc F.card (L+2),mul_assoc F.card]
    exact Hit.union_bound F f _ (fun v _ => card v)
  rintro x z p hp hl ⟨v,hv,hf⟩
  exact mem_biUnion.mpr ⟨v,hf,reach v x z p hp hl hv⟩

end FarCycles
end
section

namespace FarCycles

/-- Count the vertices from which too many endpoints are obstructed.
The relation R consists of pairs joined by a path meeting the old set. -/
lemma scarce {V : Type} [Fintype V] (F : Finset V) (R : Finset (V × V)) (d : ℕ)
    (pos : 1 ≤ d) (size : R.card ≤ F.card * (d+2) * 3 * 2^d) :
    ∃ B : Finset V, B.card ≤ F.card*(1+6*(d+2)) ∧ F ⊆ B ∧
      ∀ v ∉ B, ∃ S : Finset V, S.card ≤ 2^(d-1) ∧ ∀ z, (v,z) ∈ R → z ∈ S := by
  classical
  let row := fun v : V => Finset.univ.filter fun z => (v,z) ∈ R
  have mem (v z : V) : z ∈ row v ↔ (v,z) ∈ R := by simp [row]
  let U := Finset.univ.filter fun v => 2^(d-1) < (row v).card
  let P := U.sigma row
  have sub (p : P) : (p.val.1,p.val.2) ∈ R :=
    (mem _ _).mp (Finset.mem_sigma.mp p.property).2
  let f : P → R := fun p => ⟨_,sub p⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ e
    have eq : (x,y) = (x',y') := congrArg Subtype.val e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at le
  have low : U.card*2^(d-1) ≤ P.card := by
    unfold P
    rw [Finset.card_sigma]
    simpa using (Finset.sum_le_sum (s := U) (f := fun _ => 2^(d-1)) (g := fun x => (row x).card)
      fun _ hx => (Finset.mem_filter.mp hx).2.le)
  have bound : U.card ≤ F.card*(6*(d+2)) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(d-1) by positivity)
    apply (low.trans (le.trans size)).trans
    rw [show 2^d = 2^(d-1)*2 by rw [← pow_succ, Nat.sub_add_cancel pos]]
    exact le_of_eq (by ring)
  refine ⟨F ∪ U,(Finset.card_union_le _ _).trans ?_,Finset.subset_union_left,?_⟩
  · rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_left bound _
  · intro v hv
    refine ⟨row v,le_of_not_gt (fun h => hv (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ v,h⟩))),fun _ => (mem _ _).mpr⟩


end FarCycles
end
end

section

namespace SignedFactor
abbrev Port (n : ℕ) := Fin (2*n)
variable {n : ℕ}
def distance (p q : Port n) : ℕ := min (q-p).val (p-q).val
def arcLength (p q : Port n) (long : Bool) : ℕ :=
  if long then 2*n-distance p q else distance p q
def turn (t : ℕ) : ℕ := if t%2=0 then 1 else 2
end SignedFactor

namespace SignedFactor
theorem distance_bound {n : ℕ} (p q : Port n) : distance p q ≤ n := by
  let : NeZero n := ⟨by have := p.isLt; omega⟩
  unfold distance
  rw [show p-q = -(q-p) by abel, Fin.val_neg]
  split
  · rw [‹q-p=0›, Fin.val_zero]; simp
  · omega
end SignedFactor

/- Variable-length arcs for a cycle of even length. -/
namespace SignedFactor
open SimpleGraph
open Fin.NatCast
variable {n : ℕ} [NeZero n]

theorem next_port (p : Port n) : (cycleGraph (2*n)).Adj p (p+1) := by
  have hn := NeZero.pos n
  apply cycleGraph_adj'.mpr
  right
  rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2*n)]

theorem port_adj_iff (p q : Port n) :
    (cycleGraph (2*n)).Adj p q ↔ q = p+1 ∨ q = p-1 := by
  have h := NeZero.pos n
  constructor
  · intro e
    have eq : p-q = 1 ∨ q-p = 1 := by
      simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2*n)] using
        cycleGraph_adj'.mp e
    rcases eq with hp|hq
    · right
      rw [← hp, sub_sub_cancel]
    · left
      rw [← hq, add_sub_cancel]
  · rintro (rfl|rfl)
    · exact next_port p
    · have he := (next_port (p-1)).symm
      rw [show p-1+1 = p by abel] at he
      exact he

def forward (p q : Port n) : List (Port n) :=
  List.ofFn fun t : Fin ((q-p).val+1) => p + (t.val : Port n)

theorem forward_head (p q : Port n) : (forward p q).head? = some p := by
  rw [forward, List.ofFn_succ]
  simp

theorem forward_last (p q : Port n) : (forward p q).getLast? = some q := by
  rw [forward, List.ofFn_succ_last]
  simp

theorem forward_simple (p q : Port n) : (forward p q).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j heq
  have hi : i.val < 2*n := by have := (q-p).isLt; omega
  have hj : j.val < 2*n := by have := (q-p).isLt; omega
  have e : (i.val : Port n) = (j.val : Port n) := add_left_cancel heq
  exact Fin.ext (by simpa only [Fin.val_cast_of_lt hi, Fin.val_cast_of_lt hj] using congrArg Fin.val e)

theorem forward_chain (p q : Port n) :
    (forward p q).IsChain (cycleGraph (2*n)).Adj := by
  apply List.isChain_ofFn.mpr
  intro i _
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc]
  exact next_port _

def arc (p q : Port n) (long : Bool) :=
  if ((q-p).val ≤ (p-q).val) ↔ (long = false) then forward p q
  else (forward q p).reverse

theorem arc_head (p q : Port n) (long : Bool) : (arc p q long).head? = some p := by
  unfold arc
  split <;> simp only [List.head?_reverse,forward_head,forward_last]

theorem arc_last (p q : Port n) (long : Bool) : (arc p q long).getLast? = some q := by
  unfold arc
  split <;> simp only [List.getLast?_reverse,forward_head,forward_last]

theorem arc_nonempty (p q : Port n) (long : Bool) : arc p q long ≠ [] := by
  intro e
  have h := arc_head p q long
  rw [e] at h
  contradiction

theorem arc_nodup (p q : Port n) (long : Bool) : (arc p q long).Nodup := by
  unfold arc
  split <;> simp only [List.nodup_reverse, forward_simple]

theorem arc_chain (p q : Port n) (long : Bool) :
    (arc p q long).IsChain (cycleGraph (2*n)).Adj := by
  unfold arc
  split
  · exact forward_chain _ _
  · apply List.isChain_reverse.mpr
    exact (forward_chain q p).imp (fun _ _ h => h.symm)

theorem arc_short (p q : Port n) :
    (arc p q false).length = distance p q + 1 := by
  by_cases h : (q-p).val ≤ (p-q).val
  · simp [arc,h,forward,distance]
  · simp [arc,h,forward,distance,min_eq_right (le_of_not_ge h)]

theorem arc_length (p q : Port n) (hne : p ≠ q) (long : Bool) :
    (arc p q long).length = arcLength p q long + 1 := by
  cases long
  · exact arc_short p q
  have hneq : q-p ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsum : (p-q).val = 2*n - (q-p).val := by
    rw [show p-q = -(q-p) by abel, Fin.val_neg, if_neg hneq]
  have hlim := (q-p).isLt
  by_cases h : (q-p).val ≤ (p-q).val
  · simp [arc,arcLength,h,forward,distance]
    omega
  · simp [arc,arcLength,h,forward,distance,min_eq_right (le_of_not_ge h)]
    omega

theorem arc_mem_entry (p q : Port n) (long : Bool) : p ∈ arc p q long :=
  List.mem_of_mem_head? (by rw [arc_head]; rfl)

end SignedFactor

/- Generalization of the circular list and independent arc construction in
janusnode PR245631. The port count is now an arbitrary positive even number. -/
namespace SignedFactor
open SimpleGraph Function
open Fin.NatCast

/-- An injective circular adjacency list gives a cycle copy with exactly that vertex range. -/
theorem cycle_of_circular_list {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
    ∃ C : (cycleGraph l.length).Copy G, ∀ v, v ∈ Set.range C ↔ v ∈ l := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i + 1)) := by
    have val : (i + 1 : Fin l.length).val = (i.val + 1) % l.length := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
    by_cases inside : i.val + 1 < l.length
    · have eq : (i + 1 : Fin l.length).val = i.val + 1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem, eq] using path.getElem i.val inside
    · have last : i.val = l.length - 1 := by omega
      have start : (i + 1 : Fin l.length).val = 0 := by
        rw [val, show i.val + 1 = l.length by omega, Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem, last, start, List.head_eq_getElem,
        List.getLast_eq_getElem] using h
  have map : ∀ i j : Fin l.length, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
    intro i j adj
    have diff : i - j = 1 ∨ j - i = 1 := by
      simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
    rcases diff with h | h
    · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using (next j).symm
    · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using next i
  refine ⟨⟨⟨l.get, fun {i j} h => map i j h⟩, distinct.injective_get⟩, ?_⟩
  intro v
  change (∃ i : Fin l.length, l.get i = v) ↔ v ∈ l
  exact List.mem_iff_get.symm

end SignedFactor

/- Arithmetic for unique 2n-cycle factors. The original alternating-turn idea is
attributed to Jonas Jakob Gebendorfer for n=6. This general argument uses the
much longer ring forced separately by counting signed choices of each turn. -/
namespace LargeFactorArithmetic

theorem dyadic_interval (s : ℕ) (hs : 2 ≤ s) :
    ∃ k : ℕ, s ≤ 2^k ∧ 2^k < 2*s := by
  let k := Nat.clog 2 s
  have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
  have hlo : s ≤ 2^k := Nat.le_pow_clog (by decide) s
  have hp : 2^(k-1)<s := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  refine ⟨k,hlo,?_⟩
  calc
    2^k = 2^(k-1)*2 := by rw [show k=k-1+1 by omega, pow_succ, Nat.add_sub_cancel]
    _ < 2*s := by omega

end LargeFactorArithmetic

/- A block has room for two independently flippable arcs. Path lengths
in Routes count vertices, so disjoint paths joined by an edge add. -/
namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def Route (G : SimpleGraph V) (S : Finset V) (x y : V) (l : ℕ) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.length+1=l ∧ ∀ z ∈ p.support, z ∈ S

def Near (G : SimpleGraph V) (S : Finset V) (x y : V) (d : ℕ) : Prop :=
  ∃ p : G.Walk x y, p.length ≤ d ∧ ∀ z ∈ p.support, z ∈ S

structure Block (G : SimpleGraph V) (n : ℕ) where
  area : Finset V
  start : V
  stop : V
  size : area.card ≤ 6*n
  enters : start ∈ area
  leaves : stop ∈ area
  fromStart : ∀ v ∈ area, Near G area start v (5*n)
  toStop : ∀ v ∈ area, Near G area v stop (5*n)
  base : ℕ
  pos : 1 ≤ base
  short : base ≤ 2*n+4
  routes : ∀ x y : ℕ, x ≤ 1 → y ≤ 1 →
    Route G area start stop (base + 2*((n-2)*x + (n-1)*y))

def Fresh (G : SimpleGraph V) (d : ℕ) (u w : V) (F : Finset V) : Prop :=
  ∃ B : Finset V, B.card ≤ 2^(d-1) ∧ ∀ z (p : G.Walk w z) (h : G.Adj u w),
    (Walk.cons h p).IsPath → p.length = d → (∃ x ∈ p.support, x ∈ F) → z ∈ B

def Clear (G : SimpleGraph V) (d : ℕ) (u w : V) (F : Finset V) : Prop :=
  ∃ B : Finset V, B.card ≤ 2^(d-1)+16*(d+2) ∧ ∀ z (p : G.Walk w z) (h : G.Adj u w),
    (Walk.cons h p).IsPath → p.length = d → (∃ x ∈ p.support, x ∈ F) → z ∈ B

end FarCycles

namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def Supply (G : SimpleGraph V) (n d : ℕ) : Prop :=
  ∀ (u w : V), G.Adj u w → ∀ F : Finset V, F.card ≤ 19*n*n → Clear G d u w F →
    ∃ (B : Block G n) (a : V), B.start = w ∧ G.Adj B.stop a ∧
      Disjoint B.area F ∧ ∀ T : Finset V, (∀ z ∈ T, z ∈ B.area ∨ z ∈ F) → Clear G d B.stop a T

theorem Route.join [DecidableEq V] {S T : Finset V} {x y z w : V} {l k : ℕ}
    (p : Route G S x y l) (q : Route G T z w k) (h : G.Adj y z)
    (hd : Disjoint S T) : Route G (S ∪ T) x w (l+k) := by
  obtain ⟨a,ha,la,sa⟩ := p
  obtain ⟨b,hb,lb,sb⟩ := q
  refine ⟨a.append (Walk.cons h b),?_,?_,?_⟩
  · rw [Walk.isPath_def,Walk.support_append,Walk.support_cons,List.tail_cons]
    refine List.nodup_append.mpr ⟨ha.support_nodup,hb.support_nodup,?_⟩
    rintro t ht _ ht' rfl
    exact Finset.disjoint_left.mp hd (sa t ht) (sb t ht')
  · rw [Walk.length_append,Walk.length_cons]; omega
  · rw [Walk.support_append,Walk.support_cons,List.tail_cons]
    intro t ht
    exact Finset.mem_union.mpr ((List.mem_append.mp ht).imp (sa t) (sb t))

end FarCycles

namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n : ℕ}

def LongGirth (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ v (p : G.Walk v v), p.IsCycle → 2*n ≤ p.length

lemma LongGirth.unique (g : LongGirth G n) {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hl : p.length+q.length < 2*n) : p = q := by
  by_contra h
  obtain ⟨w,_,_,c,hc,hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq h
  have := g w c hc
  omega

lemma LongGirth.extend (g : LongGirth G n) {u v w : V} (e : G.Adj v w)
    (p : G.Walk u v) (hp : p.IsPath) (hlen : p.length+1 < 2*n) (hne : w ≠ p.penultimate) :
    (p.concat e).IsPath := by
  classical
  apply hp.concat _ e
  intro hmem
  have hm : w ∈ p.reverse.support := by simpa using hmem
  have he : e.toWalk.IsPath := by
    simp [SimpleGraph.Adj.toWalk,SimpleGraph.Walk.isPath_def,G.ne_of_adj e]
  have ht := p.reverse.length_takeUntil_le_length hm
  have neq := g.unique (hp.reverse.takeUntil hm) he (by
    rw [Walk.length_reverse] at ht
    have he' : e.toWalk.length = 1 := rfl
    omega)
  apply hne
  rw [← Walk.snd_reverse, ← Walk.snd_takeUntil e.symm.ne p.reverse hm, neq]
  rfl

/- Two forward choices in the cubic graph. Adapted from the parent
girth split's two_other_neighbors. -/
open scoped Classical in
lemma two_other_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ z, G.degree z = 3) {p v : V} (hpv : G.Adj p v) :
    ∃ f : Bool → V, (∀ bit, G.Adj v (f bit)) ∧ (∀ bit, f bit ≠ p) ∧ f false ≠ f true := by
  have hcard : ((G.neighborFinset v).erase p).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v p).mpr hpv.symm),
        SimpleGraph.card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
  have ha : a ≠ p ∧ a ∈ G.neighborFinset v := Finset.mem_erase.mp (by rw [heq]; simp)
  have hb : b ≠ p ∧ b ∈ G.neighborFinset v := Finset.mem_erase.mp (by rw [heq]; simp)
  refine ⟨fun bit => if bit then b else a, ?_, ?_, hab⟩
  · intro bit; cases bit
    · exact (G.mem_neighborFinset v a).mp ha.2
    · exact (G.mem_neighborFinset v b).mp hb.2
  · intro bit; cases bit
    · exact ha.1
    · exact hb.1

variable [Fintype V] [DecidableRel G.Adj]

theorem frontier (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    {u w : V} (e : G.Adj u w) (k : ℕ) (hk : k < n) :
    ∃ E : Finset V, E.card = 2^k ∧
      ∀ z ∈ E, ∃ p : G.Walk w z, (Walk.cons e p).IsPath ∧ p.length = k := by
  classical
  induction k with
  | zero =>
    refine ⟨{w},by simp,?_⟩
    intro z hz
    obtain rfl := Finset.mem_singleton.mp hz
    exact ⟨Walk.nil,by simp [Walk.isPath_def,e.ne],rfl⟩
  | succ k ih =>
    obtain ⟨E,card,paths⟩ := ih (by omega)
    have ex (x : E) : ∃ p : G.Walk w x.val, (Walk.cons e p).IsPath ∧ p.length = k :=
      paths x.val x.property
    choose p hp len using ex
    have options (x : E) := two_other_neighbors hd (Walk.adj_penultimate
      (p := Walk.cons e (p x)) (Walk.not_nil_iff_lt_length.mpr (by rw [Walk.length_cons]; omega)))
    choose f adj back ne using options
    let a := fun z : E × Bool => f z.1 z.2
    let q := fun z : E × Bool => (p z.1).concat (adj z.1 z.2)
    have valid (z : E × Bool) : (Walk.cons e (q z)).IsPath := by
      unfold q
      rw [← Walk.concat_cons]
      exact g.extend _ _ (hp _) (by rw [Walk.length_cons,len]; omega) (back _ _)
    have qlen (z : E × Bool) : (q z).length = k+1 := by
      unfold q
      rw [Walk.length_concat,len]
    have inject : Function.Injective a := by
      intro i j eq
      have pre (v : V) (r s : G.Walk w v) (hr : (Walk.cons e r).IsPath)
          (hs : (Walk.cons e s).IsPath) (lr : r.length=k+1) (ls : s.length=k+1) :
          r.penultimate = s.penultimate := congrArg Walk.penultimate
            (g.unique hr.of_cons hs.of_cons (by omega))
      have eq' : (q i).penultimate = (q j).penultimate := by
        have rr := pre (a j) ((q i).copy rfl eq) (q j)
          (by rw [Walk.cons_isPath_iff,Walk.isPath_copy,Walk.support_copy]
              exact (Walk.cons_isPath_iff _ _).mp (valid i))
          (valid j) (by rw [Walk.length_copy]; exact qlen i) (qlen j)
        have pc {v t : V} (r : G.Walk w v) (h : v=t) :
            (r.copy rfl h).penultimate = r.penultimate := by subst t; rfl
        exact (pc _ eq).symm.trans rr
      unfold q at eq'
      rw [Walk.penultimate_concat, Walk.penultimate_concat] at eq'
      have he : i.1 = j.1 := Subtype.ext eq'
      obtain ⟨x,b⟩ := i
      obtain ⟨y,c⟩ := j
      change x = y at he
      subst y
      change f x b = f x c at eq
      cases b <;> cases c
      · rfl
      · exact (ne x eq).elim
      · exact (ne x eq.symm).elim
      · rfl
    refine ⟨Finset.univ.image a,?_,?_⟩
    · rw [Finset.card_image_of_injective _ inject,Finset.card_univ,Fintype.card_prod,
        Fintype.card_coe,Fintype.card_bool,card,pow_succ]
    · intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨q i,valid i,qlen i⟩

end FarCycles


namespace FarCycles
open SimpleGraph SignedFactor
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

lemma around (C : (cycleGraph (2*n)).Copy G) (i j : Port n) (b : Bool)
    (ne : b = true → i ≠ j) :
    ∃ p : G.Walk (C i) (C j), p.IsPath ∧ p.length = arcLength i j b ∧
      ∀ v ∈ p.support, v ∈ Set.range C := by
  let A := (arc i j b).map C
  have live : A ≠ [] := by simpa only [A,ne_eq,List.map_eq_nil_iff] using arc_nonempty i j b
  have head : A.head? = some (C i) := by simp only [A, List.head?_map, arc_head, Option.map_some]
  have last : A.getLast? = some (C j) := by simp only [A,List.getLast?_map,arc_last,Option.map_some]
  have hHead : A.head live = C i :=
    Option.some.inj ((List.head?_eq_some_head live).symm.trans head)
  have hLast : A.getLast live = C j :=
    Option.some.inj ((List.getLast?_eq_some_getLast live).symm.trans last)
  have chain : A.IsChain G.Adj :=
    List.isChain_map_of_isChain C (fun _ _ h => C.toHom.map_rel h) (arc_chain i j b)
  let p := Walk.ofSupport A live chain
  refine ⟨p.copy hHead hLast, ?_, ?_, ?_⟩
  · rw [Walk.isPath_copy, Walk.isPath_def]
    simp only [p,Walk.support_ofSupport]
    exact (arc_nodup i j b).map C.injective
  · simp only [Walk.length_copy, p, Walk.length_ofSupport, A, List.length_map]
    cases b with
    | false => rw [arc_short,Nat.add_sub_cancel]; rfl
    | true => rw [arc_length _ _ (ne rfl),Nat.add_sub_cancel]
  · simp only [Walk.support_copy,p,Walk.support_ofSupport]
    intro v hv
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨k,rfl⟩

lemma arc_shortest (C : (cycleGraph (2*n)).Copy G) (i j : Port n) :
    ∃ p : G.Walk (C i) (C j), p.IsPath ∧ p.length = distance i j ∧
      ∀ v ∈ p.support, v ∈ Set.range C :=
  around C i j false (by simp)

lemma exterior [Fintype V] [DecidableRel G.Adj] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x = 3) (C : (cycleGraph (2*n)).Copy G) (i : Port n) :
    ∃ a, G.Adj (C i) a ∧ a ∉ Set.range C := by
  classical
  by_contra h
  have sub : G.neighborFinset (C i) ⊆ ({C (i+1),C (i-1)} : Finset V) := by
    intro a ha
    have e := (G.mem_neighborFinset _ _).mp ha
    have mem : a ∈ Set.range C := Classical.byContradiction fun nm => h ⟨a,e,nm⟩
    obtain ⟨j,rfl⟩ := mem
    have path : e.toWalk.IsPath := by simp [Adj.toWalk,Walk.isPath_def,e.ne]
    obtain ⟨p,hp,lp,_⟩ := arc_shortest C i j
    have el : e.toWalk.length = 1 := rfl
    have eq := g.unique path hp (by have := distance_bound i j; omega)
    have d : 1 = min (j-i).val (i-j).val := el.symm.trans ((congrArg Walk.length eq).trans lp)
    have edge : (cycleGraph (2*n)).Adj i j := cycleGraph_adj'.mpr (by omega)
    rcases (port_adj_iff i j).mp edge with rfl|rfl <;> simp
  have card := Finset.card_le_card sub
  rw [card_neighborFinset_eq_degree,hd] at card
  have lim := Finset.card_insert_le (C (i+1)) ({C (i-1)} : Finset V)
  rw [Finset.card_singleton] at lim
  omega

lemma exit_port (i : Port n) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ n) :
    ∃ j : Port n, i ≠ j ∧ distance i j = t := by
  let a : Port n := (t : Port n)
  have val : a.val = t := Fin.val_cast_of_lt (by omega : t < 2*n)
  have ne : a ≠ 0 := by intro eq; rw [eq,Fin.val_zero] at val; omega
  refine ⟨i+a,fun h => ne (add_left_cancel (a := i) (by rw [← h,add_zero])),?_⟩
  unfold distance
  rw [show i+a-i=a by abel,show i-(i+a) = -a by abel,Fin.val_neg,if_neg ne,val]
  omega

lemma paste {x y z : V} {p : G.Walk x y} {q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath) (h : ∀ v ∈ p.support, v ∈ q.support → v = y) :
    (p.append q).IsPath := by
  have ex : y ∉ q.support.tail := by
    cases q with
    | nil => simp
    | cons => exact ((Walk.cons_isPath_iff _ _).mp hq).2
  rw [Walk.isPath_def,Walk.support_append]
  refine List.nodup_append.mpr ⟨hp.support_nodup,hq.support_nodup.tail,?_⟩
  rintro v hv _ hv' rfl
  exact ex ((h v hv (List.mem_of_mem_tail hv')) ▸ hv')

lemma snd_first {x y z : V} (p : G.Walk x y) (q : G.Walk y z) (ne : x ≠ y) :
    (p.append q).snd = p.snd := by
  cases p with
  | nil => contradiction
  | cons => simp

end FarCycles

/- Stars at the last two levels of a binary frontier. -/
namespace FarCycles.Star
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} {n d : ℕ} {u w : V}

structure Fan (e : G.Adj u w) (d : ℕ) (I : Type) where
  point : I → Option Bool → V
  walk : ∀ i j, G.Walk w (point i j)
  valid : ∀ i j, (Walk.cons e (walk i j)).IsPath
  length : ∀ i j, (walk i j).length = match j with | none => d-1 | some _ => d
  parent : ∀ i j, (walk i (some j)).penultimate = point i none
  all : ∀ i v, G.Adj (point i none) v →
    v=(walk i none).penultimate ∨ v=point i (some true) ∨ v=point i (some false)
  inject : Function.Injective (Function.uncurry point)
  sub : ∀ i j z, z ∈ (walk i (some j)).support → z ≠ point i (some j) →
    z ∈ (walk i none).support

theorem same {x y : V} {p : G.Walk w x} {q : G.Walk w y} (g : LongGirth G n)
    (hp : p.IsPath) (hq : q.IsPath) (l : p.length+q.length < 2*n) (h : x=y) :
    p.length = q.length ∧ p.penultimate = q.penultimate := by
  subst y
  rw [g.unique hp hq l]
  exact ⟨rfl,rfl⟩

theorem cover [Fintype V] [DecidableRel G.Adj] (hd : ∀ x, G.degree x = 3)
    {v x y z : V} (hx : G.Adj v x) (hy : G.Adj v y) (hz : G.Adj v z)
    (hyx : y≠x) (hzx : z≠x) (hyz : y≠z) :
    ∀ t, G.Adj v t → t=x ∨ t=y ∨ t=z := by
  classical
  have he : ({x,y,z} : Finset V) = G.neighborFinset v := by
    apply eq_of_subset_of_card_le
    · intro t h
      simp only [mem_insert,mem_singleton] at h
      rw [G.mem_neighborFinset]
      rcases h with rfl|rfl|rfl <;> assumption
    rw [card_neighborFinset_eq_degree,hd]
    simp [Ne.symm hyx,Ne.symm hzx,hyz]
  intro t ht
  have h := (G.mem_neighborFinset v t).mpr ht
  rw [← he] at h
  simpa using h

theorem stars [Fintype V] [DecidableRel G.Adj] (g : LongGirth G n)
    (hd : ∀ x, G.degree x = 3) (e : G.Adj u w) (lo : 2 ≤ d) (hi : d < n) :
    ∃ E : Finset V, E.card = 2^(d-1) ∧ Nonempty (Fan e d E) := by
  classical
  obtain ⟨E,card,paths⟩ := frontier g hd e (d-1) (by omega)
  have ex (i : E) : ∃ p : G.Walk w i.val, (Walk.cons e p).IsPath ∧ p.length = d-1 :=
    paths i.val i.property
  choose p hp len using ex
  have live (i : E) : ¬ (p i).Nil := Walk.not_nil_iff_lt_length.mpr (by rw [len]; omega)
  have options (i : E) := two_other_neighbors hd (Walk.adj_penultimate (live i))
  choose f adj back ne using options
  let a : E → Option Bool → V := fun i o => Option.elim o i.val (f i)
  let q : ∀ i j, G.Walk w (a i j) := fun i j =>
    match j with
    | none => p i
    | some b => (p i).concat (adj i b)
  have valid (i : E) (j : Option Bool) : (Walk.cons e (q i j)).IsPath := by
    cases j with
    | none => exact hp _
    | some b =>
      change (Walk.cons e ((p i).concat (adj i b))).IsPath
      rw [← Walk.concat_cons]
      exact g.extend _ _ (hp _) (by rw [Walk.length_cons,len]; omega)
        (by rw [Walk.penultimate_cons_of_not_nil _ _ (live i)]; exact back i b)
  have lq (i : E) (j : Option Bool) :
      (q i j).length = match j with | none => d-1 | some _ => d := by
    cases j with
    | none => exact len _
    | some b =>
      change ((p i).concat (adj i b)).length=d
      rw [Walk.length_concat,len]; omega
  have prev (i : E) (j : Bool) : (q i (some j)).penultimate = a i none :=
    Walk.penultimate_concat _ _
  refine ⟨E,card,⟨a,q,valid,lq,prev,?_,?_,?_⟩⟩
  · intro i
    exact cover hd (Walk.adj_penultimate (live i)).symm (adj i true) (adj i false)
      (back i true) (back i false) (ne i).symm
  · rintro ⟨i,b⟩ ⟨j,c⟩ h
    change a i b = a j c at h
    have bound (x : E) (y : Option Bool) : (q x y).length ≤ d := by
      rw [lq]
      cases y <;> simp
    obtain ⟨l,hp'⟩ := same g (valid i b).of_cons (valid j c).of_cons
      (by have := bound i b; have := bound j c; omega) h
    rw [lq,lq] at l
    cases b with
    | none =>
      cases c with
      | none => exact Prod.ext (Subtype.ext h) rfl
      | some c => simp only at l; omega
    | some b =>
      cases c with
      | none => simp only at l; omega
      | some c =>
        rw [prev,prev] at hp'
        obtain rfl : i=j := Subtype.ext hp'
        change f i b = f i c at h
        cases b <;> cases c
        · rfl
        · exact (ne i h).elim
        · exact (ne i h.symm).elim
        · rfl
  · intro i j z h ne
    change z ∈ ((p i).concat (adj i j)).support at h
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at h
    exact h.resolve_right ne

end FarCycles.Star

namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
variable {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

theorem obstruction {r : ℕ} {family : Fin r → (cycleGraph (2*n)).Copy G} (A : V → Finset (DyadicCover.Mark family)) {K : ℕ} (size : ∀ x, (A x).card ≤ K)
    (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D) (F : Finset V) (U : Finset (V × DyadicCover.Mark family)) (t : Port n) :
    ∃ B : Finset (V × DyadicCover.Mark family), B.card ≤ U.card+F.card*(2*n)*K ∧
      ∀ (D : DyadicCover.Mark family) (i : Port n), ((D (i+t),D) ∈ U ∨ ∃ j, D j ∈ F) → (D i,D) ∈ B := by
  classical
  let endMark := fun x (D : DyadicCover.Mark family) => (D (Function.invFun D x - t),D)
  let marks := U.image (Function.uncurry endMark)
  let allMarks := fun D : DyadicCover.Mark family => univ.image fun i => (D i,D)
  let whole := fun x => (A x).biUnion allMarks

  have a (D : DyadicCover.Mark family) : (allMarks D).card ≤ 2*n := by
    apply card_image_le.trans
    rw [card_univ,Fintype.card_fin]
  have w (x : V) : (whole x).card ≤ K*(2*n) := by
    exact (FarCycles.Hit.union_bound (A x) allMarks _ (fun D _ => a D)).trans
      (Nat.mul_le_mul_right _ (size _))
  refine ⟨marks ∪ F.biUnion whole,?_,?_⟩
  · have cU : marks.card ≤ U.card := card_image_le
    have cF := FarCycles.Hit.union_bound F whole _ (fun v _ => w v)
    exact (card_union_le _ _).trans ((Nat.add_le_add cU cF).trans_eq (by ring))
  intro D i bad
  have live (j : Port n) : D ∈ A (D j) := (mem _ _).mpr ⟨j,rfl⟩
  rcases bad with exitBad | ⟨j,hj⟩
  · refine mem_union_left _ (mem_image.mpr ⟨_,exitBad,?_⟩)
    have eq : Function.invFun D (D (i+t)) = i+t := Function.leftInverse_invFun D.injective _
    simp only [Function.uncurry,endMark,eq,add_sub_cancel_right]
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,hj,mem_biUnion.mpr
      ⟨D,live _,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩⟩)

end FarCycles.Star


namespace OddSignedFactor
abbrev Port (n : ℕ) := Fin (2*n+1)
variable {n : ℕ}
def distance (p q : Port n) : ℕ := min (q-p).val (p-q).val
def arcLength (p q : Port n) (long : Bool) : ℕ :=
  if long then 2*n+1-distance p q else distance p q
def turn (t : ℕ) : ℕ := if t%2=0 then 1 else 2
end OddSignedFactor

namespace OddSignedFactor
theorem distance_bound {n : ℕ} (p q : Port n) : distance p q ≤ n := by
  unfold distance
  rw [show p-q = -(q-p) by abel, Fin.val_neg]
  split
  · rw [‹q-p=0›, Fin.val_zero]; simp
  · omega
end OddSignedFactor

/- Variable-length arcs for a cycle of odd length. -/
namespace OddSignedFactor
open SimpleGraph
open Fin.NatCast
variable {n : ℕ}

theorem next_port [NeZero n] (p : Port n) : (cycleGraph (2*n+1)).Adj p (p+1) := by
  have hn := NeZero.pos n
  apply cycleGraph_adj'.mpr
  right
  rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2*n+1)]

theorem port_adj_iff [NeZero n] (p q : Port n) :
    (cycleGraph (2*n+1)).Adj p q ↔ q = p+1 ∨ q = p-1 := by
  have h := NeZero.pos n
  constructor
  · intro e
    have eq : p-q = 1 ∨ q-p = 1 := by
      simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2*n+1)] using
        cycleGraph_adj'.mp e
    rcases eq with hp|hq
    · right
      rw [← hp, sub_sub_cancel]
    · left
      rw [← hq, add_sub_cancel]
  · rintro (rfl|rfl)
    · exact next_port p
    · have he := (next_port (p-1)).symm
      rw [show p-1+1 = p by abel] at he
      exact he

def forward (p q : Port n) : List (Port n) :=
  List.ofFn fun t : Fin ((q-p).val+1) => p + (t.val : Port n)

theorem forward_head (p q : Port n) : (forward p q).head? = some p := by
  rw [forward, List.ofFn_succ]
  simp

theorem forward_last (p q : Port n) : (forward p q).getLast? = some q := by
  rw [forward, List.ofFn_succ_last]
  simp

theorem forward_simple (p q : Port n) : (forward p q).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j heq
  have hi : i.val < 2*n+1 := by have := (q-p).isLt; omega
  have hj : j.val < 2*n+1 := by have := (q-p).isLt; omega
  have e : (i.val : Port n) = (j.val : Port n) := add_left_cancel heq
  exact Fin.ext (by simpa only [Fin.val_cast_of_lt hi, Fin.val_cast_of_lt hj] using congrArg Fin.val e)

theorem forward_chain [NeZero n] (p q : Port n) :
    (forward p q).IsChain (cycleGraph (2*n+1)).Adj := by
  apply List.isChain_ofFn.mpr
  intro i _
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc]
  exact next_port _

def arc (p q : Port n) (long : Bool) :=
  if ((q-p).val ≤ (p-q).val) ↔ (long = false) then forward p q
  else (forward q p).reverse

theorem arc_head (p q : Port n) (long : Bool) : (arc p q long).head? = some p := by
  unfold arc
  split <;> simp only [List.head?_reverse,forward_head,forward_last]

theorem arc_last (p q : Port n) (long : Bool) : (arc p q long).getLast? = some q := by
  unfold arc
  split <;> simp only [List.getLast?_reverse,forward_head,forward_last]

theorem arc_nonempty (p q : Port n) (long : Bool) : arc p q long ≠ [] := by
  intro e
  have h := arc_head p q long
  rw [e] at h
  contradiction

theorem arc_nodup (p q : Port n) (long : Bool) : (arc p q long).Nodup := by
  unfold arc
  split <;> simp only [List.nodup_reverse, forward_simple]

theorem arc_chain [NeZero n] (p q : Port n) (long : Bool) :
    (arc p q long).IsChain (cycleGraph (2*n+1)).Adj := by
  unfold arc
  split
  · exact forward_chain _ _
  · apply List.isChain_reverse.mpr
    exact (forward_chain q p).imp (fun _ _ h => h.symm)

theorem arc_short (p q : Port n) :
    (arc p q false).length = distance p q + 1 := by
  by_cases h : (q-p).val ≤ (p-q).val
  · simp [arc,h,forward,distance]
  · simp [arc,h,forward,distance,min_eq_right (le_of_not_ge h)]

theorem arc_length (p q : Port n) (hne : p ≠ q) (long : Bool) :
    (arc p q long).length = arcLength p q long + 1 := by
  cases long
  · exact arc_short p q
  have hneq : q-p ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsum : (p-q).val = 2*n+1 - (q-p).val := by
    rw [show p-q = -(q-p) by abel, Fin.val_neg, if_neg hneq]
  have hlim := (q-p).isLt
  by_cases h : (q-p).val ≤ (p-q).val
  · simp [arc,arcLength,h,forward,distance]
    omega
  · simp [arc,arcLength,h,forward,distance,min_eq_right (le_of_not_ge h)]
    omega

theorem arc_mem_entry (p q : Port n) (long : Bool) : p ∈ arc p q long :=
  List.mem_of_mem_head? (by rw [arc_head]; rfl)

end OddSignedFactor

/- Generalization of the circular list and independent arc construction in
janusnode PR245631. The port count is now an arbitrary positive odd number. -/
namespace OddSignedFactor
open SimpleGraph Function
open Fin.NatCast

/-- An injective circular adjacency list gives a cycle copy with exactly that vertex range. -/
theorem cycle_of_circular_list {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
    ∃ C : (cycleGraph l.length).Copy G, ∀ v, v ∈ Set.range C ↔ v ∈ l := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i + 1)) := by
    have val : (i + 1 : Fin l.length).val = (i.val + 1) % l.length := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
    by_cases inside : i.val + 1 < l.length
    · have eq : (i + 1 : Fin l.length).val = i.val + 1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem, eq] using path.getElem i.val inside
    · have last : i.val = l.length - 1 := by omega
      have start : (i + 1 : Fin l.length).val = 0 := by
        rw [val, show i.val + 1 = l.length by omega, Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem, last, start, List.head_eq_getElem,
        List.getLast_eq_getElem] using h
  have map : ∀ i j : Fin l.length, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
    intro i j adj
    have diff : i - j = 1 ∨ j - i = 1 := by
      simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
    rcases diff with h | h
    · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using (next j).symm
    · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using next i
  refine ⟨⟨⟨l.get, fun {i j} h => map i j h⟩, distinct.injective_get⟩, ?_⟩
  intro v
  change (∃ i : Fin l.length, l.get i = v) ↔ v ∈ l
  exact List.mem_iff_get.symm

end OddSignedFactor

/- Arithmetic for unique 2n-cycle factors. The original alternating-turn idea is
attributed to Jonas Jakob Gebendorfer for n=6. This general argument uses the
much longer ring forced separately by counting signed choices of each turn. -/
namespace OddLargeFactorArithmetic

theorem dyadic_interval (s : ℕ) (hs : 2 ≤ s) :
    ∃ k : ℕ, s ≤ 2^k ∧ 2^k < 2*s := by
  let k := Nat.clog 2 s
  have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
  have hlo : s ≤ 2^k := Nat.le_pow_clog (by decide) s
  have hp : 2^(k-1)<s := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  refine ⟨k,hlo,?_⟩
  calc
    2^k = 2^(k-1)*2 := by rw [show k=k-1+1 by omega, pow_succ, Nat.add_sub_cancel]
    _ < 2*s := by omega

end OddLargeFactorArithmetic

/- A block has room for two independently flippable arcs. Path lengths
in Routes count vertices, so disjoint paths joined by an edge add. -/
namespace OddFarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def Route (G : SimpleGraph V) (S : Finset V) (x y : V) (l : ℕ) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.length+1=l ∧ ∀ z ∈ p.support, z ∈ S

def Near (G : SimpleGraph V) (S : Finset V) (x y : V) (d : ℕ) : Prop :=
  ∃ p : G.Walk x y, p.length ≤ d ∧ ∀ z ∈ p.support, z ∈ S

structure Block (G : SimpleGraph V) (n : ℕ) where
  area : Finset V
  start : V
  stop : V
  size : area.card ≤ 6*n+4
  enters : start ∈ area
  leaves : stop ∈ area
  fromStart : ∀ v ∈ area, Near G area start v (5*n)
  toStop : ∀ v ∈ area, Near G area v stop (5*n)
  base : ℕ
  pos : 1 ≤ base
  short : base ≤ 2*n+6
  routes : ∀ x y : ℕ, x ≤ 1 → y ≤ 1 →
    Route G area start stop (base + ((2*n-3)*x + (2*n-1)*y))

def Fresh (G : SimpleGraph V) (d : ℕ) (u w : V) (F : Finset V) : Prop :=
  ∃ B : Finset V, B.card ≤ 2^(d-1) ∧ ∀ z (p : G.Walk w z) (h : G.Adj u w),
    (Walk.cons h p).IsPath → p.length = d → (∃ x ∈ p.support, x ∈ F) → z ∈ B

def Clear (G : SimpleGraph V) (d : ℕ) (u w : V) (F : Finset V) : Prop :=
  ∃ B : Finset V, B.card ≤ 2^(d-1)+16*(d+2) ∧ ∀ z (p : G.Walk w z) (h : G.Adj u w),
    (Walk.cons h p).IsPath → p.length = d → (∃ x ∈ p.support, x ∈ F) → z ∈ B

end OddFarCycles

namespace OddFarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def Supply (G : SimpleGraph V) (n d : ℕ) : Prop :=
  ∀ (u w : V), G.Adj u w → ∀ F : Finset V, F.card ≤ 38*n*n → Clear G d u w F →
    ∃ (B : Block G n) (a : V), B.start = w ∧ G.Adj B.stop a ∧
      Disjoint B.area F ∧ ∀ T : Finset V, (∀ z ∈ T, z ∈ B.area ∨ z ∈ F) → Clear G d B.stop a T

theorem Route.join [DecidableEq V] {S T : Finset V} {x y z w : V} {l k : ℕ}
    (p : Route G S x y l) (q : Route G T z w k) (h : G.Adj y z)
    (hd : Disjoint S T) : Route G (S ∪ T) x w (l+k) := by
  obtain ⟨a,ha,la,sa⟩ := p
  obtain ⟨b,hb,lb,sb⟩ := q
  refine ⟨a.append (Walk.cons h b),?_,?_,?_⟩
  · rw [Walk.isPath_def,Walk.support_append,Walk.support_cons,List.tail_cons]
    refine List.nodup_append.mpr ⟨ha.support_nodup,hb.support_nodup,?_⟩
    rintro t ht _ ht' rfl
    exact Finset.disjoint_left.mp hd (sa t ht) (sb t ht')
  · rw [Walk.length_append,Walk.length_cons]; omega
  · rw [Walk.support_append,Walk.support_cons,List.tail_cons]
    intro t ht
    exact Finset.mem_union.mpr ((List.mem_append.mp ht).imp (sa t) (sb t))

end OddFarCycles

namespace OddFarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n : ℕ}

def LongGirth (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ v (p : G.Walk v v), p.IsCycle → 2*n+1 ≤ p.length

lemma LongGirth.unique (g : LongGirth G n) {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hl : p.length+q.length < 2*n+1) : p = q := by
  by_contra h
  obtain ⟨w,_,_,c,hc,hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq h
  have := g w c hc
  omega

lemma LongGirth.extend (g : LongGirth G n) {u v w : V} (e : G.Adj v w)
    (p : G.Walk u v) (hp : p.IsPath) (hlen : p.length+1 < 2*n+1) (hne : w ≠ p.penultimate) :
    (p.concat e).IsPath := by
  classical
  apply hp.concat _ e
  intro hmem
  have hm : w ∈ p.reverse.support := by simpa using hmem
  have he : e.toWalk.IsPath := by
    simp [SimpleGraph.Adj.toWalk,SimpleGraph.Walk.isPath_def,G.ne_of_adj e]
  have ht := p.reverse.length_takeUntil_le_length hm
  have neq := g.unique (hp.reverse.takeUntil hm) he (by
    rw [Walk.length_reverse] at ht
    have he' : e.toWalk.length = 1 := rfl
    omega)
  apply hne
  rw [← Walk.snd_reverse, ← Walk.snd_takeUntil e.symm.ne p.reverse hm, neq]
  rfl

/- Two forward choices in the cubic graph. Adapted from the parent
girth split's two_other_neighbors. -/
open scoped Classical in
lemma two_other_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ z, G.degree z = 3) {p v : V} (hpv : G.Adj p v) :
    ∃ f : Bool → V, (∀ bit, G.Adj v (f bit)) ∧ (∀ bit, f bit ≠ p) ∧ f false ≠ f true := by
  have hcard : ((G.neighborFinset v).erase p).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v p).mpr hpv.symm),
        SimpleGraph.card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
  have ha : a ≠ p ∧ a ∈ G.neighborFinset v := Finset.mem_erase.mp (by rw [heq]; simp)
  have hb : b ≠ p ∧ b ∈ G.neighborFinset v := Finset.mem_erase.mp (by rw [heq]; simp)
  refine ⟨fun bit => if bit then b else a, ?_, ?_, hab⟩
  · intro bit; cases bit
    · exact (G.mem_neighborFinset v a).mp ha.2
    · exact (G.mem_neighborFinset v b).mp hb.2
  · intro bit; cases bit
    · exact ha.1
    · exact hb.1

variable [Fintype V] [DecidableRel G.Adj]

theorem frontier (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    {u w : V} (e : G.Adj u w) (k : ℕ) (hk : k < n) :
    ∃ E : Finset V, E.card = 2^k ∧
      ∀ z ∈ E, ∃ p : G.Walk w z, (Walk.cons e p).IsPath ∧ p.length = k := by
  classical
  induction k with
  | zero =>
    refine ⟨{w},by simp,?_⟩
    intro z hz
    obtain rfl := Finset.mem_singleton.mp hz
    exact ⟨Walk.nil,by simp [Walk.isPath_def,e.ne],rfl⟩
  | succ k ih =>
    obtain ⟨E,card,paths⟩ := ih (by omega)
    have ex (x : E) : ∃ p : G.Walk w x.val, (Walk.cons e p).IsPath ∧ p.length = k :=
      paths x.val x.property
    choose p hp len using ex
    have options (x : E) := two_other_neighbors hd (Walk.adj_penultimate
      (p := Walk.cons e (p x)) (Walk.not_nil_iff_lt_length.mpr (by rw [Walk.length_cons]; omega)))
    choose f adj back ne using options
    let a := fun z : E × Bool => f z.1 z.2
    let q := fun z : E × Bool => (p z.1).concat (adj z.1 z.2)
    have valid (z : E × Bool) : (Walk.cons e (q z)).IsPath := by
      unfold q
      rw [← Walk.concat_cons]
      exact g.extend _ _ (hp _) (by rw [Walk.length_cons,len]; omega) (back _ _)
    have qlen (z : E × Bool) : (q z).length = k+1 := by
      unfold q
      rw [Walk.length_concat,len]
    have inject : Function.Injective a := by
      intro i j eq
      have pre (v : V) (r s : G.Walk w v) (hr : (Walk.cons e r).IsPath)
          (hs : (Walk.cons e s).IsPath) (lr : r.length=k+1) (ls : s.length=k+1) :
          r.penultimate = s.penultimate := congrArg Walk.penultimate
            (g.unique hr.of_cons hs.of_cons (by omega))
      have eq' : (q i).penultimate = (q j).penultimate := by
        have rr := pre (a j) ((q i).copy rfl eq) (q j)
          (by rw [Walk.cons_isPath_iff,Walk.isPath_copy,Walk.support_copy]
              exact (Walk.cons_isPath_iff _ _).mp (valid i))
          (valid j) (by rw [Walk.length_copy]; exact qlen i) (qlen j)
        have pc {v t : V} (r : G.Walk w v) (h : v=t) :
            (r.copy rfl h).penultimate = r.penultimate := by subst t; rfl
        exact (pc _ eq).symm.trans rr
      unfold q at eq'
      rw [Walk.penultimate_concat, Walk.penultimate_concat] at eq'
      have he : i.1 = j.1 := Subtype.ext eq'
      obtain ⟨x,b⟩ := i
      obtain ⟨y,c⟩ := j
      change x = y at he
      subst y
      change f x b = f x c at eq
      cases b <;> cases c
      · rfl
      · exact (ne x eq).elim
      · exact (ne x eq.symm).elim
      · rfl
    refine ⟨Finset.univ.image a,?_,?_⟩
    · rw [Finset.card_image_of_injective _ inject,Finset.card_univ,Fintype.card_prod,
        Fintype.card_coe,Fintype.card_bool,card,pow_succ]
    · intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨q i,valid i,qlen i⟩

end OddFarCycles


namespace OddFarCycles
open SimpleGraph OddSignedFactor
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

lemma around (C : (cycleGraph (2*n+1)).Copy G) (i j : Port n) (b : Bool)
    (ne : b = true → i ≠ j) :
    ∃ p : G.Walk (C i) (C j), p.IsPath ∧ p.length = arcLength i j b ∧
      ∀ v ∈ p.support, v ∈ Set.range C := by
  let A := (arc i j b).map C
  have live : A ≠ [] := by simpa only [A,ne_eq,List.map_eq_nil_iff] using arc_nonempty i j b
  have head : A.head? = some (C i) := by simp only [A, List.head?_map, arc_head, Option.map_some]
  have last : A.getLast? = some (C j) := by simp only [A,List.getLast?_map,arc_last,Option.map_some]
  have hHead : A.head live = C i :=
    Option.some.inj ((List.head?_eq_some_head live).symm.trans head)
  have hLast : A.getLast live = C j :=
    Option.some.inj ((List.getLast?_eq_some_getLast live).symm.trans last)
  have chain : A.IsChain G.Adj :=
    List.isChain_map_of_isChain C (fun _ _ h => C.toHom.map_rel h) (arc_chain i j b)
  let p := Walk.ofSupport A live chain
  refine ⟨p.copy hHead hLast, ?_, ?_, ?_⟩
  · rw [Walk.isPath_copy, Walk.isPath_def]
    simp only [p,Walk.support_ofSupport]
    exact (arc_nodup i j b).map C.injective
  · simp only [Walk.length_copy, p, Walk.length_ofSupport, A, List.length_map]
    cases b with
    | false => rw [arc_short,Nat.add_sub_cancel]; rfl
    | true => rw [arc_length _ _ (ne rfl),Nat.add_sub_cancel]
  · simp only [Walk.support_copy,p,Walk.support_ofSupport]
    intro v hv
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨k,rfl⟩

lemma arc_shortest (C : (cycleGraph (2*n+1)).Copy G) (i j : Port n) :
    ∃ p : G.Walk (C i) (C j), p.IsPath ∧ p.length = distance i j ∧
      ∀ v ∈ p.support, v ∈ Set.range C :=
  around C i j false (by simp)

lemma exterior [Fintype V] [DecidableRel G.Adj] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x = 3) (C : (cycleGraph (2*n+1)).Copy G) (i : Port n) :
    ∃ a, G.Adj (C i) a ∧ a ∉ Set.range C := by
  classical
  by_contra h
  have sub : G.neighborFinset (C i) ⊆ ({C (i+1),C (i-1)} : Finset V) := by
    intro a ha
    have e := (G.mem_neighborFinset _ _).mp ha
    have mem : a ∈ Set.range C := Classical.byContradiction fun nm => h ⟨a,e,nm⟩
    obtain ⟨j,rfl⟩ := mem
    have path : e.toWalk.IsPath := by simp [Adj.toWalk,Walk.isPath_def,e.ne]
    obtain ⟨p,hp,lp,_⟩ := arc_shortest C i j
    have el : e.toWalk.length = 1 := rfl
    have eq := g.unique path hp (by have := distance_bound i j; omega)
    have d : 1 = min (j-i).val (i-j).val := el.symm.trans ((congrArg Walk.length eq).trans lp)
    have edge : (cycleGraph (2*n+1)).Adj i j := cycleGraph_adj'.mpr (by omega)
    rcases (port_adj_iff i j).mp edge with rfl|rfl <;> simp
  have card := Finset.card_le_card sub
  rw [card_neighborFinset_eq_degree,hd] at card
  have lim := Finset.card_insert_le (C (i+1)) ({C (i-1)} : Finset V)
  rw [Finset.card_singleton] at lim
  omega

omit [NeZero n] in
lemma exit_port (i : Port n) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ n) :
    ∃ j : Port n, i ≠ j ∧ distance i j = t := by
  let a : Port n := (t : Port n)
  have val : a.val = t := Fin.val_cast_of_lt (by omega : t < 2*n+1)
  have ne : a ≠ 0 := by intro eq; rw [eq,Fin.val_zero] at val; omega
  refine ⟨i+a,fun h => ne (add_left_cancel (a := i) (by rw [← h,add_zero])),?_⟩
  unfold distance
  rw [show i+a-i=a by abel,show i-(i+a) = -a by abel,Fin.val_neg,if_neg ne,val]
  omega

lemma paste {x y z : V} {p : G.Walk x y} {q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath) (h : ∀ v ∈ p.support, v ∈ q.support → v = y) :
    (p.append q).IsPath := by
  have ex : y ∉ q.support.tail := by
    cases q with
    | nil => simp
    | cons => exact ((Walk.cons_isPath_iff _ _).mp hq).2
  rw [Walk.isPath_def,Walk.support_append]
  refine List.nodup_append.mpr ⟨hp.support_nodup,hq.support_nodup.tail,?_⟩
  rintro v hv _ hv' rfl
  exact ex ((h v hv (List.mem_of_mem_tail hv')) ▸ hv')

lemma snd_first {x y z : V} (p : G.Walk x y) (q : G.Walk y z) (ne : x ≠ y) :
    (p.append q).snd = p.snd := by
  cases p with
  | nil => contradiction
  | cons => simp

end OddFarCycles

/- Stars at the last two levels of a binary frontier. -/
namespace OddFarCycles.Star
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} {n d : ℕ} {u w : V}

structure Fan (e : G.Adj u w) (d : ℕ) (I : Type) where
  point : I → Option Bool → V
  walk : ∀ i j, G.Walk w (point i j)
  valid : ∀ i j, (Walk.cons e (walk i j)).IsPath
  length : ∀ i j, (walk i j).length = match j with | none => d-1 | some _ => d
  parent : ∀ i j, (walk i (some j)).penultimate = point i none
  all : ∀ i v, G.Adj (point i none) v →
    v=(walk i none).penultimate ∨ v=point i (some true) ∨ v=point i (some false)
  inject : Function.Injective (Function.uncurry point)
  sub : ∀ i j z, z ∈ (walk i (some j)).support → z ≠ point i (some j) →
    z ∈ (walk i none).support

theorem same {x y : V} {p : G.Walk w x} {q : G.Walk w y} (g : LongGirth G n)
    (hp : p.IsPath) (hq : q.IsPath) (l : p.length+q.length < 2*n+1) (h : x=y) :
    p.length = q.length ∧ p.penultimate = q.penultimate := by
  subst y
  rw [g.unique hp hq l]
  exact ⟨rfl,rfl⟩

theorem cover [Fintype V] [DecidableRel G.Adj] (hd : ∀ x, G.degree x = 3)
    {v x y z : V} (hx : G.Adj v x) (hy : G.Adj v y) (hz : G.Adj v z)
    (hyx : y≠x) (hzx : z≠x) (hyz : y≠z) :
    ∀ t, G.Adj v t → t=x ∨ t=y ∨ t=z := by
  classical
  have he : ({x,y,z} : Finset V) = G.neighborFinset v := by
    apply eq_of_subset_of_card_le
    · intro t h
      simp only [mem_insert,mem_singleton] at h
      rw [G.mem_neighborFinset]
      rcases h with rfl|rfl|rfl <;> assumption
    rw [card_neighborFinset_eq_degree,hd]
    simp [Ne.symm hyx,Ne.symm hzx,hyz]
  intro t ht
  have h := (G.mem_neighborFinset v t).mpr ht
  rw [← he] at h
  simpa using h

theorem stars [Fintype V] [DecidableRel G.Adj] (g : LongGirth G n)
    (hd : ∀ x, G.degree x = 3) (e : G.Adj u w) (lo : 2 ≤ d) (hi : d ≤ n) :
    ∃ E : Finset V, E.card = 2^(d-1) ∧ Nonempty (Fan e d E) := by
  classical
  obtain ⟨E,card,paths⟩ := frontier g hd e (d-1) (by omega)
  have ex (i : E) : ∃ p : G.Walk w i.val, (Walk.cons e p).IsPath ∧ p.length = d-1 :=
    paths i.val i.property
  choose p hp len using ex
  have live (i : E) : ¬ (p i).Nil := Walk.not_nil_iff_lt_length.mpr (by rw [len]; omega)
  have options (i : E) := two_other_neighbors hd (Walk.adj_penultimate (live i))
  choose f adj back ne using options
  let a : E → Option Bool → V := fun i o => Option.elim o i.val (f i)
  let q : ∀ i j, G.Walk w (a i j) := fun i j =>
    match j with
    | none => p i
    | some b => (p i).concat (adj i b)
  have valid (i : E) (j : Option Bool) : (Walk.cons e (q i j)).IsPath := by
    cases j with
    | none => exact hp _
    | some b =>
      change (Walk.cons e ((p i).concat (adj i b))).IsPath
      rw [← Walk.concat_cons]
      exact g.extend _ _ (hp _) (by rw [Walk.length_cons,len]; omega)
        (by rw [Walk.penultimate_cons_of_not_nil _ _ (live i)]; exact back i b)
  have lq (i : E) (j : Option Bool) :
      (q i j).length = match j with | none => d-1 | some _ => d := by
    cases j with
    | none => exact len _
    | some b =>
      change ((p i).concat (adj i b)).length=d
      rw [Walk.length_concat,len]; omega
  have prev (i : E) (j : Bool) : (q i (some j)).penultimate = a i none :=
    Walk.penultimate_concat _ _
  refine ⟨E,card,⟨a,q,valid,lq,prev,?_,?_,?_⟩⟩
  · intro i
    exact cover hd (Walk.adj_penultimate (live i)).symm (adj i true) (adj i false)
      (back i true) (back i false) (ne i).symm
  · rintro ⟨i,b⟩ ⟨j,c⟩ h
    change a i b = a j c at h
    have bound (x : E) (y : Option Bool) : (q x y).length ≤ d := by
      rw [lq]
      cases y <;> simp
    obtain ⟨l,hp'⟩ := same g (valid i b).of_cons (valid j c).of_cons
      (by have := bound i b; have := bound j c; omega) h
    rw [lq,lq] at l
    cases b with
    | none =>
      cases c with
      | none => exact Prod.ext (Subtype.ext h) rfl
      | some c => simp only at l; omega
    | some b =>
      cases c with
      | none => simp only at l; omega
      | some c =>
        rw [prev,prev] at hp'
        obtain rfl : i=j := Subtype.ext hp'
        change f i b = f i c at h
        cases b <;> cases c
        · rfl
        · exact (ne i h).elim
        · exact (ne i h.symm).elim
        · rfl
  · intro i j z h ne
    change z ∈ ((p i).concat (adj i j)).support at h
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at h
    exact h.resolve_right ne

end OddFarCycles.Star

namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
variable {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem obstruction {r : ℕ} {family : Fin r → (cycleGraph (2*n+1)).Copy G} (A : V → Finset (DyadicCover.Mark family)) {K : ℕ} (size : ∀ x, (A x).card ≤ K)
    (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D) (F : Finset V) (U : Finset (V × DyadicCover.Mark family)) (t : Port n) :
    ∃ B : Finset (V × DyadicCover.Mark family), B.card ≤ U.card+F.card*(2*n+1)*K ∧
      ∀ (D : DyadicCover.Mark family) (i : Port n), ((D (i+t),D) ∈ U ∨ ∃ j, D j ∈ F) → (D i,D) ∈ B := by
  classical
  let endMark := fun x (D : DyadicCover.Mark family) => (D (Function.invFun D x - t),D)
  let marks := U.image (Function.uncurry endMark)
  let allMarks := fun D : DyadicCover.Mark family => univ.image fun i => (D i,D)
  let whole := fun x => (A x).biUnion allMarks

  have a (D : DyadicCover.Mark family) : (allMarks D).card ≤ 2*n+1 := by
    apply card_image_le.trans
    rw [card_univ,Fintype.card_fin]
  have w (x : V) : (whole x).card ≤ K*(2*n+1) := by
    exact (FarCycles.Hit.union_bound (A x) allMarks _ (fun D _ => a D)).trans
      (Nat.mul_le_mul_right _ (size _))
  refine ⟨marks ∪ F.biUnion whole,?_,?_⟩
  · have cU : marks.card ≤ U.card := card_image_le
    have cF := FarCycles.Hit.union_bound F whole _ (fun v _ => w v)
    exact (card_union_le _ _).trans ((Nat.add_le_add cU cF).trans_eq (by ring))
  intro D i bad
  have live (j : Port n) : D ∈ A (D j) := (mem _ _).mpr ⟨j,rfl⟩
  rcases bad with exitBad | ⟨j,hj⟩
  · refine mem_union_left _ (mem_image.mpr ⟨_,exitBad,?_⟩)
    have eq : Function.invFun D (D (i+t)) = i+t := Function.leftInverse_invFun D.injective _
    simp only [Function.uncurry,endMark,eq,add_sub_cancel_right]
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,hj,mem_biUnion.mpr
      ⟨D,live _,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩⟩)

end OddFarCycles.Star

end

section

namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}
lemma trim_to {a b : V} (S : Set V) (hb : b ∈ S) (p : G.Walk a b) (hp : p.IsPath) :
    ∃ x ∈ S, ∃ q : G.Walk a x, q.IsPath ∧ q.length ≤ p.length ∧
      q.support ⊆ p.support ∧ ∀ y ∈ q.support, y ∈ S → y = x := by
  induction p with
  | nil => exact ⟨_,hb,Walk.nil,hp,le_rfl,by simp,by simp⟩
  | @cons a v b h p ih =>
    by_cases ha : a ∈ S
    · exact ⟨_,ha,Walk.nil,Walk.IsPath.nil,Nat.zero_le _,by simp,by simp⟩
    obtain ⟨x,hx,q,hq,len,sub,only⟩ := ih hb hp.of_cons
    refine ⟨_,hx,Walk.cons h q,hq.cons (fun hm => ((Walk.cons_isPath_iff _ _).mp hp).2 (sub hm)),
      by simpa only [Walk.length_cons,Nat.add_le_add_iff_right] using len,
      List.cons_subset_cons _ sub,?_⟩
    intro y hy hys
    rcases List.mem_cons.mp hy with eq|mem
    · exact (ha (eq ▸ hys)).elim
    · exact only y mem hys

end FarCycles

namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
open Fin.NatCast
variable {V I : Type} {G : SimpleGraph V} {n d L r : ℕ} [NeZero n]
variable {family : Fin r → (cycleGraph (2*n)).Copy G}

/-- Once the entry mark and depth are fixed, there are at most two possible
endpoints on that cycle. The entire path has length below half the girth.
Its prefix realizes graph distance, and its suffix uses a shortest arc. -/
theorem shadow (g : LongGirth G n) (w : V) (depth : L+n < 2*n)
    (B : Finset (V × DyadicCover.Mark family)) :
    ∃ R : Finset (V × DyadicCover.Mark family), R.card ≤ B.card*2 ∧
      ∀ D : DyadicCover.Mark family, ∀ i j (p : G.Walk w (D j)), p.IsPath →
        p.length = L → D i ∈ p.support → (D i,D) ∈ B → (D j,D) ∈ R := by
  classical
  let possible := fun b : V × DyadicCover.Mark family =>
    let i := Function.invFun b.2 b.1
    let s : Port n := (L-G.dist w b.1 : ℕ)
    ({(b.2 (i+s),b.2), (b.2 (i-s),b.2)} : Finset (V × DyadicCover.Mark family))
  refine ⟨B.biUnion possible,FarCycles.Hit.union_bound _ _ _ ?_,?_⟩
  · intro b _
    unfold possible
    exact (card_insert_le _ _).trans (by rw [card_singleton])
  intro D i j p hp len hm hb
  obtain ⟨q,s,_,_,rfl⟩ := hp.mem_support_iff_exists_append.mp hm
  rw [Walk.length_append] at len
  have lq : q.length = G.dist w (D i) := by
    obtain ⟨p,hp',lp⟩ := (show G.Reachable w (D i) from ⟨q⟩).exists_path_of_dist
    have eq := g.unique hp.of_append_left hp' (by have := dist_le q; omega)
    exact (congrArg Walk.length eq).trans lp
  have ls : s.length = distance i j := by
    obtain ⟨p,hp',lp,_⟩ := arc_shortest D.cycle i j
    have eq := g.unique hp.of_append_right hp' (by have := distance_bound i j; omega)
    exact (congrArg Walk.length eq).trans lp
  refine mem_biUnion.mpr ⟨_,hb,?_⟩
  have hi := Function.leftInverse_invFun D.injective i
  have hs : L - G.dist w (D i) = distance i j := by omega
  simp only [possible,hi,hs,mem_insert,mem_singleton]
  by_cases h : (j-i).val ≤ (i-j).val
  · left
    rw [distance,min_eq_left h,Fin.cast_val_eq_self,add_sub_cancel]
  · right
    rw [distance,min_eq_right (le_of_not_ge h),Fin.cast_val_eq_self,sub_sub_cancel]

/-- Each supplied leaf has at least K marks. The upper bound M is needed
only at vertices of the old forbidden set or among the bad exits. -/
theorem select [Fintype I] (g : LongGirth G n) {w : V} (depth : L+n < 2*n)
    (A : V → Finset (DyadicCover.Mark family)) {K M : ℕ}
    (size : ∀ v, (A v).card ∈ Set.Icc K M)
    (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (F U : Finset V) (t : Port n) (a : I → V) (inj : Function.Injective a)
    (paths : ∀ i, ∃ p : G.Walk w (a i), p.IsPath ∧ p.length = L ∧
      ∀ z ∈ p.support, z ≠ a i → z ∉ F)
    (budget : (U.card*M+F.card*(2*n)*M)*2 < Fintype.card I*K) :
    ∃ (D : DyadicCover.Mark family) (i : Port n) (q : G.Walk w (D i)),
      q.IsPath ∧ q.length ≤ L ∧ (∀ z ∈ q.support, z ∉ F) ∧
      (∀ z ∈ q.support, z ∈ Set.range D → z = D i) ∧
      D (i+t) ∉ U ∧ ∀ l, D l ∉ F := by
  classical
  let bad := fun x => (A x).image (Prod.mk x)
  have cap := FarCycles.Hit.union_bound U bad M (fun x _ => card_image_le.trans (size x).2)
  obtain ⟨B,small,charge⟩ := obstruction A (fun x => (size x).2) mem F (U.biUnion bad) t
  obtain ⟨R,lim,hit⟩ := shadow g w depth B
  by_contra noneGood
  have inside (i : I) (D : DyadicCover.Mark family) (h : D ∈ A (a i)) :
      (a i,D) ∈ R := by
    obtain ⟨p,hp,len,avoid⟩ := paths i
    obtain ⟨j,hj⟩ := (mem _ _).mp h
    obtain ⟨_,⟨k,rfl⟩,q,hq,lq,sub,touch⟩ := FarCycles.trim_to (Set.range D) ((mem _ _).mp h) p hp
    have paid : (D k,D) ∈ B := by
      apply charge
      by_contra! good
      have away (l : Port n) : D l ∉ F := fun hf => good.2 l hf
      have fresh : D (k+t) ∉ U := fun hx =>
        good.1 (mem_biUnion.mpr ⟨_,hx,mem_image.mpr ⟨D,(mem _ _).mpr ⟨_,rfl⟩,rfl⟩⟩)
      apply noneGood
      refine ⟨D,k,q,hq,lq.trans_eq len,?_,touch,fresh,away⟩
      intro z hz
      by_cases he : z = a i
      · rw [he,← hj]
        exact away j
      · exact avoid z (sub hz) he
    rw [← hj]
    refine hit D k j (p.copy rfl hj.symm) ?_ ?_ ?_ paid
    · rwa [Walk.isPath_copy]
    · rwa [Walk.length_copy]
    · rw [Walk.support_copy]
      exact sub q.end_mem_support
  let f : (Σ i, ↥(A (a i))) → ↥R := fun p => ⟨_,inside p.1 p.2.val p.2.property⟩
  have one : Function.Injective f := by
    rintro ⟨i,⟨D,h⟩⟩ ⟨j,⟨E,k⟩⟩ eq
    have he : (a i,D) = (a j,E) := congrArg Subtype.val eq
    have hij : i=j := inj (Prod.mk.inj he).1
    have hD : D=E := (Prod.mk.inj he).2
    subst j E
    rfl
  have hi := Fintype.card_le_of_injective f one
  rw [Fintype.card_sigma,Fintype.card_coe] at hi
  simp only [Fintype.card_coe] at hi
  have low : Fintype.card I * K ≤ R.card := by
    apply le_trans _ hi
    simpa only [sum_const,card_univ,smul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => (size (a i)).1))
  exact not_lt_of_ge (low.trans (lim.trans (Nat.mul_le_mul_right _ (small.trans
    (Nat.add_le_add_right cap _))))) budget

end FarCycles.Star

namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
open Fin.NatCast
variable {V I : Type} {G : SimpleGraph V} {n d L r : ℕ} [NeZero n]
variable {family : Fin r → (cycleGraph (2*n+1)).Copy G}

/-- Once the entry mark and depth are fixed, there are at most two possible
endpoints on that cycle. The entire path has length below half the girth.
Its prefix realizes graph distance, and its suffix uses a shortest arc. -/
theorem shadow (g : LongGirth G n) (w : V) (depth : L+n < 2*n+1)
    (B : Finset (V × DyadicCover.Mark family)) :
    ∃ R : Finset (V × DyadicCover.Mark family), R.card ≤ B.card*2 ∧
      ∀ D : DyadicCover.Mark family, ∀ i j (p : G.Walk w (D j)), p.IsPath →
        p.length = L → D i ∈ p.support → (D i,D) ∈ B → (D j,D) ∈ R := by
  classical
  let possible := fun b : V × DyadicCover.Mark family =>
    let i := Function.invFun b.2 b.1
    let s : Port n := (L-G.dist w b.1 : ℕ)
    ({(b.2 (i+s),b.2), (b.2 (i-s),b.2)} : Finset (V × DyadicCover.Mark family))
  refine ⟨B.biUnion possible,FarCycles.Hit.union_bound _ _ _ ?_,?_⟩
  · intro b _
    unfold possible
    exact (card_insert_le _ _).trans (by rw [card_singleton])
  intro D i j p hp len hm hb
  obtain ⟨q,s,_,_,rfl⟩ := hp.mem_support_iff_exists_append.mp hm
  rw [Walk.length_append] at len
  have lq : q.length = G.dist w (D i) := by
    obtain ⟨p,hp',lp⟩ := (show G.Reachable w (D i) from ⟨q⟩).exists_path_of_dist
    have eq := g.unique hp.of_append_left hp' (by have := dist_le q; omega)
    exact (congrArg Walk.length eq).trans lp
  have ls : s.length = distance i j := by
    obtain ⟨p,hp',lp,_⟩ := arc_shortest D.cycle i j
    have eq := g.unique hp.of_append_right hp' (by have := distance_bound i j; omega)
    exact (congrArg Walk.length eq).trans lp
  refine mem_biUnion.mpr ⟨_,hb,?_⟩
  have hi := Function.leftInverse_invFun D.injective i
  have hs : L - G.dist w (D i) = distance i j := by omega
  simp only [possible,hi,hs,mem_insert,mem_singleton]
  by_cases h : (j-i).val ≤ (i-j).val
  · left
    rw [distance,min_eq_left h,Fin.cast_val_eq_self,add_sub_cancel]
  · right
    rw [distance,min_eq_right (le_of_not_ge h),Fin.cast_val_eq_self,sub_sub_cancel]

/-- Each supplied leaf has at least K marks. The upper bound M is needed
only at vertices of the old forbidden set or among the bad exits. -/
theorem select [Fintype I] (g : LongGirth G n) {w : V} (depth : L+n < 2*n+1)
    (A : V → Finset (DyadicCover.Mark family)) {K M : ℕ}
    (size : ∀ v, (A v).card ∈ Set.Icc K M)
    (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (F U : Finset V) (t : Port n) (a : I → V) (inj : Function.Injective a)
    (paths : ∀ i, ∃ p : G.Walk w (a i), p.IsPath ∧ p.length = L ∧
      ∀ z ∈ p.support, z ≠ a i → z ∉ F)
    (budget : (U.card*M+F.card*(2*n+1)*M)*2 < Fintype.card I*K) :
    ∃ (D : DyadicCover.Mark family) (i : Port n) (q : G.Walk w (D i)),
      q.IsPath ∧ q.length ≤ L ∧ (∀ z ∈ q.support, z ∉ F) ∧
      (∀ z ∈ q.support, z ∈ Set.range D → z = D i) ∧
      D (i+t) ∉ U ∧ ∀ l, D l ∉ F := by
  classical
  let bad := fun x => (A x).image (Prod.mk x)
  have cap := FarCycles.Hit.union_bound U bad M (fun x _ => card_image_le.trans (size x).2)
  obtain ⟨B,small,charge⟩ := obstruction A (fun x => (size x).2) mem F (U.biUnion bad) t
  obtain ⟨R,lim,hit⟩ := shadow g w depth B
  by_contra noneGood
  have inside (i : I) (D : DyadicCover.Mark family) (h : D ∈ A (a i)) :
      (a i,D) ∈ R := by
    obtain ⟨p,hp,len,avoid⟩ := paths i
    obtain ⟨j,hj⟩ := (mem _ _).mp h
    obtain ⟨_,⟨k,rfl⟩,q,hq,lq,sub,touch⟩ := FarCycles.trim_to (Set.range D) ((mem _ _).mp h) p hp
    have paid : (D k,D) ∈ B := by
      apply charge
      by_contra! good
      have away (l : Port n) : D l ∉ F := fun hf => good.2 l hf
      have fresh : D (k+t) ∉ U := fun hx =>
        good.1 (mem_biUnion.mpr ⟨_,hx,mem_image.mpr ⟨D,(mem _ _).mpr ⟨_,rfl⟩,rfl⟩⟩)
      apply noneGood
      refine ⟨D,k,q,hq,lq.trans_eq len,?_,touch,fresh,away⟩
      intro z hz
      by_cases he : z = a i
      · rw [he,← hj]
        exact away j
      · exact avoid z (sub hz) he
    rw [← hj]
    refine hit D k j (p.copy rfl hj.symm) ?_ ?_ ?_ paid
    · rwa [Walk.isPath_copy]
    · rwa [Walk.length_copy]
    · rw [Walk.support_copy]
      exact sub q.end_mem_support
  let f : (Σ i, ↥(A (a i))) → ↥R := fun p => ⟨_,inside p.1 p.2.val p.2.property⟩
  have one : Function.Injective f := by
    rintro ⟨i,⟨D,h⟩⟩ ⟨j,⟨E,k⟩⟩ eq
    have he : (a i,D) = (a j,E) := congrArg Subtype.val eq
    have hij : i=j := inj (Prod.mk.inj he).1
    have hD : D=E := (Prod.mk.inj he).2
    subst j E
    rfl
  have hi := Fintype.card_le_of_injective f one
  rw [Fintype.card_sigma,Fintype.card_coe] at hi
  simp only [Fintype.card_coe] at hi
  have low : Fintype.card I * K ≤ R.card := by
    apply le_trans _ hi
    simpa only [sum_const,card_univ,smul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => (size (a i)).1))
  exact not_lt_of_ge (low.trans (lim.trans (Nat.mul_le_mul_right _ (small.trans
    (Nat.add_le_add_right cap _))))) budget

end OddFarCycles.Star
end

section

namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
open Fin.NatCast
variable {V I : Type} {G : SimpleGraph V} {n d : ℕ} {u w : V} {e : G.Adj u w}

/-- Test only paths to the centers of stars against the blocked set.
A chosen child endpoint will lie on a cycle disjoint from the old set. -/
theorem clean [Fintype I] (T : Fan e (d+1) I) {F : Finset V} (safe : Clear G d u w F) :
    ∃ X : Finset I, Fintype.card I ≤ X.card + 2^(d-1)+16*(d+2) ∧
      ∀ i ∈ X, ∀ j z, z ∈ (T.walk i j).support → z ≠ T.point i j → z ∉ F := by
  classical
  obtain ⟨B,lim,blocked⟩ := safe
  let X := univ.filter fun i => T.point i none ∉ B
  let Y := univ \ X
  have bad (i : Y) : T.point i.val none ∈ B := Classical.byContradiction fun h =>
    (mem_sdiff.mp i.property).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  let code := fun i : Y => (⟨_,bad i⟩ : B)
  have inj : Function.Injective code := by
    intro i j h
    have hev : T.point i.val none = T.point j.val none := congrArg Subtype.val h
    have he : (i.val,(none : Option Bool)) = (j.val,none) := T.inject hev
    exact Subtype.ext (Prod.mk.inj he).1
  have count := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe,Fintype.card_coe] at count
  have split : Y.card+X.card = Fintype.card I :=
    (card_sdiff_add_card_eq_card (subset_univ X)).trans card_univ
  refine ⟨X,by omega,?_⟩
  intro i hi j z hz ne badZ
  have center : z ∈ (T.walk i none).support := by
    cases j with
    | none => exact hz
    | some b => exact T.sub i b z hz ne
  exact (mem_filter.mp hi).2 (blocked _ _ e (T.valid i none)
    (by rw [T.length]; simp) ⟨z,center,badZ⟩)

variable [NeZero n]

theorem shift (i : Port n) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ n) :
    i ≠ i+(t : Port n) ∧ distance i (i+(t : Port n))=t := by
  let a : Port n := (t : Port n)
  have val : a.val = t := Fin.val_cast_of_lt (by omega : t < 2*n)
  have ne : a ≠ 0 := by intro eq; rw [eq,Fin.val_zero] at val; omega
  refine ⟨fun h => ne (add_left_cancel (a := i) (by rw [← h,add_zero])),?_⟩
  change distance i (i+a) = t
  unfold distance
  rw [show i+a-i=a by abel,show i-(i+a) = -a by abel,Fin.val_neg,if_neg ne,val]
  omega

variable [Fintype V] [DecidableRel G.Adj]

theorem step (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    {K M : ℕ} (window : DyadicCover.Window G (2*n) K M) (room : DyadicCover.Room n K M)
    (big : 23 ≤ n) (eq : d+2=n) (edge : G.Adj u w) (F : Finset V)
    (small : F.card ≤ 50*n*n)
    (safe : Clear G d u w F) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 2) :
    ∃ (D : (cycleGraph (2*n)).Copy G) (i j : Port n) (q : G.Walk w (D i)),
      q.IsPath ∧ q.length ≤ d+1 ∧ (∀ z ∈ q.support, z ∉ F) ∧
      (∀ z ∈ q.support, z ∈ Set.range D → z = D i) ∧
      (∀ k, D k ∉ F) ∧ i ≠ j ∧ distance i j = t ∧ ∀ a ∉ Set.range D, Fresh G d (D j) a F := by
  classical
  obtain ⟨E,ce,⟨T⟩⟩ := stars g hd edge (by omega : 2 ≤ d+1) (by omega)
  obtain ⟨X,cx,free⟩ := clean T safe
  obtain ⟨r,family,A,sz,mem⟩ := DyadicCover.realize window
  obtain ⟨R,cr,reach⟩ := FarCycles.hit_count G hd d F
  obtain ⟨U,cu,_,ready⟩ := FarCycles.scarce F R d (by omega) cr
  have loss : U.card+F.card*(2*n) ≤ 450*n*n*n := by
    apply le_trans (Nat.add_le_add_right cu _)
    rw [← mul_add]
    apply (Nat.mul_le_mul small (by omega : 1+6*(d+2)+2*n ≤ 9*n)).trans_eq
    ring
  have rem : 2^(n-3) ≤ Fintype.card X+16*(n+1) := by
    rw [Fintype.card_coe]
    rw [Fintype.card_coe,ce,Nat.add_sub_cancel,
      show 2^d=2^(d-1)*2 by rw [← pow_succ,show d-1+1=d by omega]] at cx
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n-3 ≤ d-1)
    omega
  have overall : (U.card*M+F.card*(2*n)*M)*2 < Fintype.card (X × Bool)*K := by
    have long := lt_of_lt_of_le room (Nat.mul_le_mul_right K rem)
    rw [add_mul] at long
    have short := Nat.lt_of_add_lt_add_right long
    rw [Fintype.card_prod,Fintype.card_bool,Nat.mul_right_comm _ 2 K,← add_mul]
    exact Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_right _ loss).trans_lt short) (by decide)
  let a := fun i : X × Bool => T.point i.1.val (some i.2)
  have inj : Function.Injective a := by
    intro i j h
    have he : (i.1.val,some i.2)=(j.1.val,some j.2) := T.inject h
    exact Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Option.some.inj (Prod.mk.inj he).2)
  have paths (i : X × Bool) : ∃ p : G.Walk w (a i), p.IsPath ∧ p.length=d+1 ∧
      ∀ z ∈ p.support, z ≠ a i → z ∉ F := by
    refine ⟨T.walk _ _,(T.valid i.1.val (some i.2)).of_cons,?_,free _ i.1.property _⟩
    rw [T.length]
  obtain ⟨D,k,p,hp,lp,avoid,touch,good,live⟩ :=
    select g (by omega : d+1+n < 2*n) A sz mem F U (t : Port n) a inj paths overall
  obtain ⟨ne,dt⟩ := shift k t lo (by omega)
  refine ⟨D.cycle,k,k+(t : Port n),p,hp,lp,avoid,touch,live,ne,dt,?_⟩
  intro b _
  obtain ⟨Z,zc,ok⟩ := ready _ good
  refine ⟨Z,zc,?_⟩
  rintro z q e hq lq ⟨v,hv,hF⟩
  exact ok z (reach _ _ (Walk.cons e q) hq (by rw [Walk.length_cons,lq])
    ⟨v,List.mem_cons_of_mem _ hv,hF⟩)

end FarCycles.Star

namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
open Fin.NatCast
variable {V I : Type} {G : SimpleGraph V} {n d : ℕ} {u w : V} {e : G.Adj u w}

/-- Test only paths to the centers of stars against the blocked set.
A chosen child endpoint will lie on a cycle disjoint from the old set. -/
theorem clean [Fintype I] (T : Fan e (d+1) I) {F : Finset V} (safe : Clear G d u w F) :
    ∃ X : Finset I, Fintype.card I ≤ X.card + 2^(d-1)+16*(d+2) ∧
      ∀ i ∈ X, ∀ j z, z ∈ (T.walk i j).support → z ≠ T.point i j → z ∉ F := by
  classical
  obtain ⟨B,lim,blocked⟩ := safe
  let X := univ.filter fun i => T.point i none ∉ B
  let Y := univ \ X
  have bad (i : Y) : T.point i.val none ∈ B := Classical.byContradiction fun h =>
    (mem_sdiff.mp i.property).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  let code := fun i : Y => (⟨_,bad i⟩ : B)
  have inj : Function.Injective code := by
    intro i j h
    have hev : T.point i.val none = T.point j.val none := congrArg Subtype.val h
    have he : (i.val,(none : Option Bool)) = (j.val,none) := T.inject hev
    exact Subtype.ext (Prod.mk.inj he).1
  have count := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe,Fintype.card_coe] at count
  have split : Y.card+X.card = Fintype.card I :=
    (card_sdiff_add_card_eq_card (subset_univ X)).trans card_univ
  refine ⟨X,by omega,?_⟩
  intro i hi j z hz ne badZ
  have center : z ∈ (T.walk i none).support := by
    cases j with
    | none => exact hz
    | some b => exact T.sub i b z hz ne
  exact (mem_filter.mp hi).2 (blocked _ _ e (T.valid i none)
    (by rw [T.length]; simp) ⟨z,center,badZ⟩)

variable [NeZero n]

omit [NeZero n] in
theorem shift (i : Port n) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ n) :
    i ≠ i+(t : Port n) ∧ distance i (i+(t : Port n))=t := by
  let a : Port n := (t : Port n)
  have val : a.val = t := Fin.val_cast_of_lt (by omega : t < 2*n+1)
  have ne : a ≠ 0 := by intro eq; rw [eq,Fin.val_zero] at val; omega
  refine ⟨fun h => ne (add_left_cancel (a := i) (by rw [← h,add_zero])),?_⟩
  change distance i (i+a) = t
  unfold distance
  rw [show i+a-i=a by abel,show i-(i+a) = -a by abel,Fin.val_neg,if_neg ne,val]
  omega

variable [Fintype V] [DecidableRel G.Adj]

theorem step (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    {K M : ℕ} (window : DyadicCover.Window G (2*n+1) K M) (room : DyadicCover.Room n K M)
    (big : 23 ≤ n) (eq : d+1=n) (edge : G.Adj u w) (F : Finset V)
    (small : F.card ≤ 50*n*n)
    (safe : Clear G d u w F) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 2) :
    ∃ (D : (cycleGraph (2*n+1)).Copy G) (i j : Port n) (q : G.Walk w (D i)),
      q.IsPath ∧ q.length ≤ d+1 ∧ (∀ z ∈ q.support, z ∉ F) ∧
      (∀ z ∈ q.support, z ∈ Set.range D → z = D i) ∧
      (∀ k, D k ∉ F) ∧ i ≠ j ∧ distance i j = t ∧ ∀ a ∉ Set.range D, Fresh G d (D j) a F := by
  classical
  obtain ⟨E,ce,⟨T⟩⟩ := stars g hd edge (by omega : 2 ≤ d+1) (by omega)
  obtain ⟨X,cx,free⟩ := clean T safe
  obtain ⟨r,family,A,sz,mem⟩ := DyadicCover.realize window
  obtain ⟨R,cr,reach⟩ := FarCycles.hit_count G hd d F
  obtain ⟨U,cu,_,ready⟩ := FarCycles.scarce F R d (by omega) cr
  have loss : U.card+F.card*(2*n+1) ≤ 450*n*n*n := by
    apply le_trans (Nat.add_le_add_right cu _)
    rw [← mul_add]
    apply (Nat.mul_le_mul small (by omega : 1+6*(d+2)+(2*n+1) ≤ 9*n)).trans_eq
    ring
  have rem : 2^(n-3) ≤ Fintype.card X+16*(n+1) := by
    rw [Fintype.card_coe]
    rw [Fintype.card_coe,ce,Nat.add_sub_cancel,
      show 2^d=2^(d-1)*2 by rw [← pow_succ,show d-1+1=d by omega]] at cx
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n-3 ≤ d-1)
    omega
  have overall : (U.card*M+F.card*(2*n+1)*M)*2 < Fintype.card (X × Bool)*K := by
    have long := lt_of_lt_of_le room (Nat.mul_le_mul_right K rem)
    rw [add_mul] at long
    have short := Nat.lt_of_add_lt_add_right long
    rw [Fintype.card_prod,Fintype.card_bool,Nat.mul_right_comm _ 2 K,← add_mul]
    exact Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_right _ loss).trans_lt short) (by decide)
  let a := fun i : X × Bool => T.point i.1.val (some i.2)
  have inj : Function.Injective a := by
    intro i j h
    have he : (i.1.val,some i.2)=(j.1.val,some j.2) := T.inject h
    exact Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Option.some.inj (Prod.mk.inj he).2)
  have paths (i : X × Bool) : ∃ p : G.Walk w (a i), p.IsPath ∧ p.length=d+1 ∧
      ∀ z ∈ p.support, z ≠ a i → z ∉ F := by
    refine ⟨T.walk _ _,(T.valid i.1.val (some i.2)).of_cons,?_,free _ i.1.property _⟩
    rw [T.length]
  obtain ⟨D,k,p,hp,lp,avoid,touch,good,live⟩ :=
    select g (by omega : d+1+n < 2*n+1) A sz mem F U (t : Port n) a inj paths overall
  obtain ⟨ne,dt⟩ := shift k t lo (by omega)
  refine ⟨D.cycle,k,k+(t : Port n),p,hp,lp,avoid,touch,live,ne,dt,?_⟩
  intro b _
  obtain ⟨Z,zc,ok⟩ := ready _ good
  refine ⟨Z,zc,?_⟩
  rintro z q e hq lq ⟨v,hv,hF⟩
  exact ok z (reach _ _ (Walk.cons e q) hq (by rw [Walk.length_cons,lq])
    ⟨v,List.mem_cons_of_mem _ hv,hF⟩)

end OddFarCycles.Star

end

section


/- The connector and its terminal cycle have short internal paths to
their vertices. A fresh exterior edge at the exit cannot re-enter this
set too soon, by uniqueness of short paths. -/
namespace FarCycles
open SimpleGraph SignedFactor
variable {V : Type} {G : SimpleGraph V} {n d : ℕ} [NeZero n]

lemma returns {w : V} (C : (cycleGraph (2*n)).Copy G) {i j : Port n} (ne : j ≠ i) (dt : distance i j ≤ 2)
    (q : G.Walk w (C i)) (hq : q.IsPath) (lq : q.length ≤ d+1)
    (touch : ∀ z ∈ q.support, z ∈ Set.range C → z = C i)
    (v : V) (hv : v ∈ Set.range C ∨ v ∈ q.support) :
    ∃ p : G.Walk (C j) v, p.IsPath ∧ p.length ≤ max n (d+3) ∧
      p.snd ∈ Set.range C ∧ ∀ z ∈ p.support, z ∈ Set.range C ∨ z ∈ q.support := by
  classical
  rcases hv with ⟨k,rfl⟩ | mem
  · obtain ⟨p,hp,lp,ins⟩ := arc_shortest C j k
    refine ⟨p,hp,by have := distance_bound j k; omega,?_,fun z hz => Or.inl (ins z hz)⟩
    exact ins _ (p.getVert_mem_support 1)
  · obtain ⟨p,hp,lp,ins⟩ := arc_shortest C j i
    have vm : v ∈ q.reverse.support := by simpa using mem
    let r := q.reverse.takeUntil v vm
    have sub (z : V) (hz : z ∈ r.support) : z ∈ q.support := by
      simpa using q.reverse.support_takeUntil_subset_support vm hz
    have bound : r.length ≤ q.length := by
      simpa only [Walk.length_reverse] using q.reverse.length_takeUntil_le_length vm
    refine ⟨p.append r,paste hp (hq.reverse.takeUntil vm)
      (fun z h h' => touch z (sub z h') (ins z h)),?_,?_,?_⟩
    · rw [Walk.length_append]; have := (show distance j i = distance i j by simp [distance,min_comm]); omega
    · rw [snd_first p r (C.injective.ne ne)]
      exact ins _ (p.getVert_mem_support 1)
    · intro z hz
      exact ((Walk.mem_support_append_iff p r).mp hz).imp (ins z) (sub z)

/-- If an exit returns to its own sector at this greater depth,
the endpoint is in that sector or one step away. Charge its entire
closed neighborhood to the clearance allowance. -/
lemma protection [Fintype V] [DecidableRel G.Adj] (g : LongGirth G n) (hd : ∀ x, G.degree x=3) (eq : d+2=n) {w : V}
    (C : (cycleGraph (2*n)).Copy G) {i j : Port n} (ne : j ≠ i) (dt : distance i j ≤ 2)
    (q : G.Walk w (C i)) (hq : q.IsPath) (lq : q.length ≤ d+1)
    (touch : ∀ z ∈ q.support, z ∈ Set.range C → z = C i) {a : V} (outside : a ∉ Set.range C)
    {F : Finset V} (safe : Fresh G d (C j) a F)
    (A : Finset V) (sz : A.card ≤ 4*(d+2))
    (cover : ∀ z, z ∈ Set.range C ∨ z ∈ q.support → z ∈ A)
    (T : Finset V) (sub : ∀ z ∈ T, (z ∈ Set.range C ∨ z ∈ q.support) ∨ z ∈ F) :
    Clear G d (C j) a T := by
  classical
  obtain ⟨B,small,miss⟩ := safe
  let nbr := fun v => insert v (G.neighborFinset v)
  have bnd (v : V) : (nbr v).card ≤ 4 := by
    apply (Finset.card_insert_le _ _).trans
    rw [card_neighborFinset_eq_degree,hd]
  have one {v z : V} (p : G.Walk v z) (h : p.length ≤ 1) : z ∈ nbr v := by
    cases p with
    | nil => exact Finset.mem_insert_self _ _
    | cons e p =>
      cases p with
      | nil => exact Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr e)
      | cons => simp at h
  have cap := FarCycles.Hit.union_bound A nbr _ (fun x _ => bnd x)
  refine ⟨B ∪ A.biUnion nbr,(Finset.card_union_le _ _).trans (by omega),?_⟩
  rintro z p e hp len ⟨v,hv,hT⟩
  rcases sub v hT with inside|bad
  · obtain ⟨r,hr,lr,snd,_⟩ := returns C ne dt q hq lq touch v inside
    let s := p.takeUntil v hv
    have ls : s.length ≤ p.length := p.length_takeUntil_le_length hv
    have hs : (Walk.cons e s).IsPath := (hp.of_cons.takeUntil hv).cons
      (fun h => ((Walk.cons_isPath_iff _ _).mp hp).2 (p.support_takeUntil_subset_support hv h))
    have long : 2*n ≤ (Walk.cons e s).length+r.length := by
      apply le_of_not_gt
      intro h
      have same := g.unique hs hr h
      rw [← same,Walk.snd_cons] at snd
      exact outside snd
    have split : s.length+(p.dropUntil v hv).length=p.length := by
      rw [← Walk.length_append]
      exact congrArg Walk.length (p.take_spec hv)
    rw [Walk.length_cons] at long
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨v,cover _ inside,one (p.dropUntil v hv) (by omega)⟩)
  · exact Finset.mem_union_left _ (miss _ p e hp len ⟨v,hv,bad⟩)

lemma variations {w : V} (C : (cycleGraph (2*n)).Copy G) {i j : Port n} (ne : i ≠ j)
    (q : G.Walk w (C i)) (hq : q.IsPath)
    (touch : ∀ z ∈ q.support, z ∈ Set.range C → z = C i)
    (A : Finset V) (subset : ∀ z, z ∈ Set.range C ∨ z ∈ q.support → z ∈ A)
    (t : ℕ) (ht : distance i j = t) (x : ℕ) (hx : x ≤ 1) :
    Route G A w (C j) (q.length+t+1+2*((n-t)*x)) := by
  obtain ⟨p,hp,lp,ins⟩ := around C i j (decide (x=1)) (fun _ => ne)
  refine ⟨q.append p,paste hq hp (fun z hm h => touch z hm (ins z h)),?_,?_⟩
  · rw [Walk.length_append,lp,arcLength,ht]
    have := distance_bound i j
    interval_cases x <;> simp
    omega
  · intro z hz
    exact subset _ (((Walk.mem_support_append_iff q p).mp hz).symm.imp (ins _) id)

end FarCycles

namespace FarCycles
open SimpleGraph SignedFactor
variable {V : Type} {G : SimpleGraph V} {n d : ℕ}

structure Sector (G : SimpleGraph V) (n d t : ℕ) (w : V) where
  area : Finset V
  stop : V
  size : area.card ≤ 3*n
  enters : w ∈ area
  leaves : stop ∈ area
  fromStart : ∀ v ∈ area, Near G area w v (2*n)
  toStop : ∀ v ∈ area, Near G area v stop (2*n)
  base : ℕ
  pos : 1 ≤ base
  short : base ≤ d+4
  vary : ∀ x : ℕ, x ≤ 1 → Route G area w stop (base + 2*((n-t)*x))

variable [Fintype V] [DecidableRel G.Adj] [NeZero n]

theorem sector (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    {K M : ℕ} (window : DyadicCover.Window G (2*n) K M) (room : DyadicCover.Room n K M)
    (big : 23 ≤ n) (eq : d+2=n)
    {u w : V} (e : G.Adj u w) (F : Finset V) (small : F.card ≤ 50*n*n)
    (safe : Clear G d u w F) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 2) :
    ∃ (S : Sector G n d t w) (a : V), G.Adj S.stop a ∧ Disjoint S.area F ∧
      ∀ T : Finset V, (∀ z ∈ T, z ∈ S.area ∨ z ∈ F) → Clear G d S.stop a T := by
  classical
  obtain ⟨D,i,j,q,hq,lq,avoid,touch,free,ne,dt,far⟩ :=
    Star.step g hd window room big eq e F small safe t lo hi
  obtain ⟨a,ea,ha⟩ := exterior g (by omega) hd D j
  let A := Finset.univ.image D ∪ q.support.toFinset
  have mem (z : V) : z ∈ A ↔ z ∈ Set.range D ∨ z ∈ q.support := by
    simp [A,Set.mem_range]
  have size : A.card ≤ 3*n := by
    have hc := Finset.card_image_le (s := (Finset.univ : Finset (Fin (2*n)))) (f := D)
    rw [Finset.card_univ,Fintype.card_fin] at hc
    have hp := List.toFinset_card_le (l := q.support)
    rw [Walk.length_support] at hp
    exact (Finset.card_union_le _ _).trans (by omega)
  have forward (z : V) (hz : z ∈ A) : Near G A w z (2*n) := by
    rcases (mem z).mp hz with ⟨k,rfl⟩|v
    · obtain ⟨p,_,lp,hp⟩ := arc_shortest D i k
      refine ⟨q.append p,by rw [Walk.length_append]; have := distance_bound i k; omega,?_⟩
      intro x hx
      exact (mem x).mpr (((Walk.mem_support_append_iff q p).mp hx).symm.imp (hp x) id)
    · exact ⟨q.takeUntil z v,(q.length_takeUntil_le_length v).trans (by omega),
        fun x hx => (mem x).mpr (Or.inr (q.support_takeUntil_subset_support v hx))⟩
  have back (z : V) (hz : z ∈ A) : Near G A z (D j) (2*n) := by
    obtain ⟨p,_,lp,_,ins⟩ := returns D ne.symm (dt.le.trans hi) q hq lq touch z ((mem z).mp hz)
    refine ⟨p.reverse,by rw [Walk.length_reverse]; omega,?_⟩
    exact fun x hx => (mem x).mpr (ins x (by simpa using hx))
  let S : Sector G n d t w :=
    ⟨A,D j,size,(mem w).mpr (Or.inr q.start_mem_support),
      (mem _).mpr (Or.inl ⟨j,rfl⟩),forward,back,q.length+t+1,by omega,by omega,
      variations D ne q hq touch A (fun z => (mem z).mpr) t dt⟩
  refine ⟨S,a,ea,Finset.disjoint_left.mpr ?_,?_⟩
  · intro z hz f
    rcases (mem z).mp hz with ⟨k,rfl⟩|v
    · exact free k f
    · exact avoid z v f
  · intro T sub
    exact protection g hd eq D ne.symm (dt.le.trans hi) q hq lq touch ha (far a ha)
      A (by omega) (fun z => (mem z).mpr) T
      (fun z hz => (sub z hz).imp (mem z).mp id)

end FarCycles

namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n d : ℕ}

lemma Near.weaken {S T : Finset V} {x y : V} {a b : ℕ}
    (p : Near G S x y a) (sub : S ⊆ T) (le : a ≤ b) : Near G T x y b := by
  obtain ⟨p,l,h⟩ := p
  exact ⟨p,l.trans le,fun z hz => sub (h z hz)⟩

lemma Near.cross [DecidableEq V] {S T : Finset V} {x y z w : V} {a b c : ℕ}
    (p : Near G S x y a) (q : Near G T z w b) (e : G.Adj y z)
    (le : a+b+1 ≤ c) : Near G (S ∪ T) x w c := by
  obtain ⟨p,lp,hp⟩ := p
  obtain ⟨q,lq,hq⟩ := q
  refine ⟨p.append (Walk.cons e q),by rw [Walk.length_append,Walk.length_cons]; omega,?_⟩
  rw [Walk.support_append,Walk.support_cons,List.tail_cons]
  exact fun v hv => Finset.mem_union.mpr ((List.mem_append.mp hv).imp (hp v) (hq v))

variable [Fintype V] [DecidableRel G.Adj] [NeZero n]

def Rich (G : SimpleGraph V) (n d cap : ℕ) : Prop :=
  ∀ (u w : V), G.Adj u w → ∀ F : Finset V, F.card ≤ cap*n*n → Clear G d u w F →
    ∃ (B : Block G n) (a : V), B.start = w ∧ G.Adj B.stop a ∧
      Disjoint B.area F ∧ ∀ T : Finset V, (∀ z ∈ T, z ∈ B.area ∨ z ∈ F) → Clear G d B.stop a T

theorem supply (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    {K M : ℕ} (window : DyadicCover.Window G (2*n) K M) (room : DyadicCover.Room n K M)
    (big : 23 ≤ n) (eq : d+2=n) (cap : ℕ)
    (bound : cap ≤ 49) : Rich G n d cap := by
  classical
  intro u w e F small safe
  have lim (f : ℕ) (h : f ≤ cap*n*n + 3*n+2) : f ≤ 50*n*n := by
    have le := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n bound)
    nlinarith
  obtain ⟨S,a,h,hs,next⟩ := sector g hd window room big eq e F (lim _ (by omega)) safe 2 (by decide) le_rfl
  have sz := S.size
  have sz2 : (S.area ∪ F).card ≤ cap*n*n+3*n :=
    (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨T,b,hb,hb',ready⟩ := sector g hd window room big eq h (S.area ∪ F) (lim _ (by omega))
    (next _ (fun _ => Finset.mem_union.mp)) 1 le_rfl (by decide)
  obtain ⟨sep,tf⟩ := Finset.disjoint_union_right.mp hb'
  let A := S.area ∪ T.area
  have size : A.card ≤ 6*n := (Finset.card_union_le _ _).trans (by have := T.size; omega)
  have enter : w ∈ A := Finset.mem_union_left _ S.enters
  have leave : T.stop ∈ A := Finset.mem_union_right _ T.leaves
  have fromA (v : V) (hv : v ∈ A) : Near G A w v (5*n) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (S.fromStart v s).weaken Finset.subset_union_left (by omega)
    · exact (S.fromStart _ S.leaves).cross (T.fromStart _ t) h (by omega)
  have toA (v : V) (hv : v ∈ A) : Near G A v T.stop (5*n) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (S.toStop _ s).cross (T.toStop _ T.enters) h (by omega)
    · exact (T.toStop v t).weaken Finset.subset_union_right (by omega)
  have routes (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
      Route G A w T.stop (S.base+T.base+2*((n-2)*x+(n-1)*y)) := by
    have r := (S.vary x hx).join (T.vary y hy) h sep.symm
    rw [show S.base+T.base+2*((n-2)*x+(n-1)*y) =
      S.base+2*((n-2)*x)+(T.base+2*((n-1)*y)) by ring]
    exact r
  let B : Block G n := ⟨A,w,T.stop,size,enter,leave,fromA,toA,S.base+T.base,
    by have := S.pos; omega,by have := S.short; have := T.short; omega,routes⟩
  refine ⟨B,b,rfl,hb,Finset.disjoint_union_left.mpr ⟨hs,tf⟩,?_⟩
  intro U sub
  apply ready
  intro z hz
  rcases sub z hz with ha|hf
  · exact (Finset.mem_union.mp ha).elim (fun s => Or.inr (Finset.mem_union_left _ s)) Or.inl
  · exact Or.inr (Finset.mem_union_right _ hf)

end FarCycles

section

/- The connector and its terminal cycle have short internal paths to
their vertices. A fresh exterior edge at the exit cannot re-enter this
set too soon, by uniqueness of short paths. -/
namespace OddFarCycles
open SimpleGraph OddSignedFactor
variable {V : Type} {G : SimpleGraph V} {n d : ℕ} [NeZero n]

lemma returns {w : V} (C : (cycleGraph (2*n+1)).Copy G) {i j : Port n} (ne : j ≠ i) (dt : distance i j ≤ 2)
    (q : G.Walk w (C i)) (hq : q.IsPath) (lq : q.length ≤ d+1)
    (touch : ∀ z ∈ q.support, z ∈ Set.range C → z = C i)
    (v : V) (hv : v ∈ Set.range C ∨ v ∈ q.support) :
    ∃ p : G.Walk (C j) v, p.IsPath ∧ p.length ≤ max n (d+3) ∧
      p.snd ∈ Set.range C ∧ ∀ z ∈ p.support, z ∈ Set.range C ∨ z ∈ q.support := by
  classical
  rcases hv with ⟨k,rfl⟩ | mem
  · obtain ⟨p,hp,lp,ins⟩ := arc_shortest C j k
    refine ⟨p,hp,by have := distance_bound j k; omega,?_,fun z hz => Or.inl (ins z hz)⟩
    exact ins _ (p.getVert_mem_support 1)
  · obtain ⟨p,hp,lp,ins⟩ := arc_shortest C j i
    have vm : v ∈ q.reverse.support := by simpa using mem
    let r := q.reverse.takeUntil v vm
    have sub (z : V) (hz : z ∈ r.support) : z ∈ q.support := by
      simpa using q.reverse.support_takeUntil_subset_support vm hz
    have bound : r.length ≤ q.length := by
      simpa only [Walk.length_reverse] using q.reverse.length_takeUntil_le_length vm
    refine ⟨p.append r,paste hp (hq.reverse.takeUntil vm)
      (fun z h h' => touch z (sub z h') (ins z h)),?_,?_,?_⟩
    · rw [Walk.length_append]; have := (show distance j i = distance i j by simp [distance,min_comm]); omega
    · rw [snd_first p r (C.injective.ne ne)]
      exact ins _ (p.getVert_mem_support 1)
    · intro z hz
      exact ((Walk.mem_support_append_iff p r).mp hz).imp (ins z) (sub z)

/-- If an exit returns to its own sector at this greater depth,
the endpoint is in that sector or one step away. Charge its entire
closed neighborhood to the clearance allowance. -/
lemma protection [Fintype V] [DecidableRel G.Adj] (g : LongGirth G n) (hd : ∀ x, G.degree x=3) (eq : d+1=n) {w : V}
    (C : (cycleGraph (2*n+1)).Copy G) {i j : Port n} (ne : j ≠ i) (dt : distance i j ≤ 2)
    (q : G.Walk w (C i)) (hq : q.IsPath) (lq : q.length ≤ d+1)
    (touch : ∀ z ∈ q.support, z ∈ Set.range C → z = C i) {a : V} (outside : a ∉ Set.range C)
    {F : Finset V} (safe : Fresh G d (C j) a F)
    (A : Finset V) (sz : A.card ≤ 4*(d+2))
    (cover : ∀ z, z ∈ Set.range C ∨ z ∈ q.support → z ∈ A)
    (T : Finset V) (sub : ∀ z ∈ T, (z ∈ Set.range C ∨ z ∈ q.support) ∨ z ∈ F) :
    Clear G d (C j) a T := by
  classical
  obtain ⟨B,small,miss⟩ := safe
  let nbr := fun v => insert v (G.neighborFinset v)
  have bnd (v : V) : (nbr v).card ≤ 4 := by
    apply (Finset.card_insert_le _ _).trans
    rw [card_neighborFinset_eq_degree,hd]
  have one {v z : V} (p : G.Walk v z) (h : p.length ≤ 1) : z ∈ nbr v := by
    cases p with
    | nil => exact Finset.mem_insert_self _ _
    | cons e p =>
      cases p with
      | nil => exact Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr e)
      | cons => simp at h
  have cap := FarCycles.Hit.union_bound A nbr _ (fun x _ => bnd x)
  refine ⟨B ∪ A.biUnion nbr,(Finset.card_union_le _ _).trans (by omega),?_⟩
  rintro z p e hp len ⟨v,hv,hT⟩
  rcases sub v hT with inside|bad
  · obtain ⟨r,hr,lr,snd,_⟩ := returns C ne dt q hq lq touch v inside
    let s := p.takeUntil v hv
    have ls : s.length ≤ p.length := p.length_takeUntil_le_length hv
    have hs : (Walk.cons e s).IsPath := (hp.of_cons.takeUntil hv).cons
      (fun h => ((Walk.cons_isPath_iff _ _).mp hp).2 (p.support_takeUntil_subset_support hv h))
    have long : 2*n+1 ≤ (Walk.cons e s).length+r.length := by
      apply le_of_not_gt
      intro h
      have same := g.unique hs hr h
      rw [← same,Walk.snd_cons] at snd
      exact outside snd
    have split : s.length+(p.dropUntil v hv).length=p.length := by
      rw [← Walk.length_append]
      exact congrArg Walk.length (p.take_spec hv)
    rw [Walk.length_cons] at long
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨v,cover _ inside,one (p.dropUntil v hv) (by omega)⟩)
  · exact Finset.mem_union_left _ (miss _ p e hp len ⟨v,hv,bad⟩)

lemma variations {w : V} (C : (cycleGraph (2*n+1)).Copy G) {i j : Port n} (ne : i ≠ j)
    (q : G.Walk w (C i)) (hq : q.IsPath)
    (touch : ∀ z ∈ q.support, z ∈ Set.range C → z = C i)
    (A : Finset V) (subset : ∀ z, z ∈ Set.range C ∨ z ∈ q.support → z ∈ A)
    (t : ℕ) (ht : distance i j = t) (x : ℕ) (hx : x ≤ 1) :
    Route G A w (C j) (q.length+t+1+(2*n+1-2*t)*x) := by
  obtain ⟨p,hp,lp,ins⟩ := around C i j (decide (x=1)) (fun _ => ne)
  refine ⟨q.append p,paste hq hp (fun z hm h => touch z hm (ins z h)),?_,?_⟩
  · rw [Walk.length_append,lp,arcLength,ht]
    have := distance_bound i j
    interval_cases x <;> simp
    omega
  · intro z hz
    exact subset _ (((Walk.mem_support_append_iff q p).mp hz).symm.imp (ins _) id)

end OddFarCycles

namespace OddFarCycles
open SimpleGraph OddSignedFactor
variable {V : Type} {G : SimpleGraph V} {n d : ℕ}

structure Sector (G : SimpleGraph V) (n d t : ℕ) (w : V) where
  area : Finset V
  stop : V
  size : area.card ≤ 3*n+2
  enters : w ∈ area
  leaves : stop ∈ area
  fromStart : ∀ v ∈ area, Near G area w v (2*n)
  toStop : ∀ v ∈ area, Near G area v stop (2*n)
  base : ℕ
  pos : 1 ≤ base
  short : base ≤ d+4
  vary : ∀ x : ℕ, x ≤ 1 → Route G area w stop (base + (2*n+1-2*t)*x)

variable [Fintype V] [DecidableRel G.Adj] [NeZero n]

theorem sector (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    {K M : ℕ} (window : DyadicCover.Window G (2*n+1) K M) (room : DyadicCover.Room n K M)
    (big : 23 ≤ n) (eq : d+1=n)
    {u w : V} (e : G.Adj u w) (F : Finset V) (small : F.card ≤ 50*n*n)
    (safe : Clear G d u w F) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 2) :
    ∃ (S : Sector G n d t w) (a : V), G.Adj S.stop a ∧ Disjoint S.area F ∧
      ∀ T : Finset V, (∀ z ∈ T, z ∈ S.area ∨ z ∈ F) → Clear G d S.stop a T := by
  classical
  obtain ⟨D,i,j,q,hq,lq,avoid,touch,free,ne,dt,far⟩ :=
    Star.step g hd window room big eq e F small safe t lo hi
  obtain ⟨a,ea,ha⟩ := exterior g (by omega) hd D j
  let A := Finset.univ.image D ∪ q.support.toFinset
  have mem (z : V) : z ∈ A ↔ z ∈ Set.range D ∨ z ∈ q.support := by
    simp [A,Set.mem_range]
  have size : A.card ≤ 3*n+2 := by
    have hc := Finset.card_image_le (s := (Finset.univ : Finset (Fin (2*n+1)))) (f := D)
    rw [Finset.card_univ,Fintype.card_fin] at hc
    have hp := List.toFinset_card_le (l := q.support)
    rw [Walk.length_support] at hp
    exact (Finset.card_union_le _ _).trans (by omega)
  have forward (z : V) (hz : z ∈ A) : Near G A w z (2*n) := by
    rcases (mem z).mp hz with ⟨k,rfl⟩|v
    · obtain ⟨p,_,lp,hp⟩ := arc_shortest D i k
      refine ⟨q.append p,by rw [Walk.length_append]; have := distance_bound i k; omega,?_⟩
      intro x hx
      exact (mem x).mpr (((Walk.mem_support_append_iff q p).mp hx).symm.imp (hp x) id)
    · exact ⟨q.takeUntil z v,(q.length_takeUntil_le_length v).trans (by omega),
        fun x hx => (mem x).mpr (Or.inr (q.support_takeUntil_subset_support v hx))⟩
  have back (z : V) (hz : z ∈ A) : Near G A z (D j) (2*n) := by
    obtain ⟨p,_,lp,_,ins⟩ := returns D ne.symm (dt.le.trans hi) q hq lq touch z ((mem z).mp hz)
    refine ⟨p.reverse,by rw [Walk.length_reverse]; omega,?_⟩
    exact fun x hx => (mem x).mpr (ins x (by simpa using hx))
  let S : Sector G n d t w :=
    ⟨A,D j,size,(mem w).mpr (Or.inr q.start_mem_support),
      (mem _).mpr (Or.inl ⟨j,rfl⟩),forward,back,q.length+t+1,by omega,by omega,
      variations D ne q hq touch A (fun z => (mem z).mpr) t dt⟩
  refine ⟨S,a,ea,Finset.disjoint_left.mpr ?_,?_⟩
  · intro z hz f
    rcases (mem z).mp hz with ⟨k,rfl⟩|v
    · exact free k f
    · exact avoid z v f
  · intro T sub
    exact protection g hd eq D ne.symm (dt.le.trans hi) q hq lq touch ha (far a ha)
      A (by omega) (fun z => (mem z).mpr) T
      (fun z hz => (sub z hz).imp (mem z).mp id)

end OddFarCycles

namespace OddFarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n d : ℕ}

lemma Near.weaken {S T : Finset V} {x y : V} {a b : ℕ}
    (p : Near G S x y a) (sub : S ⊆ T) (le : a ≤ b) : Near G T x y b := by
  obtain ⟨p,l,h⟩ := p
  exact ⟨p,l.trans le,fun z hz => sub (h z hz)⟩

lemma Near.cross [DecidableEq V] {S T : Finset V} {x y z w : V} {a b c : ℕ}
    (p : Near G S x y a) (q : Near G T z w b) (e : G.Adj y z)
    (le : a+b+1 ≤ c) : Near G (S ∪ T) x w c := by
  obtain ⟨p,lp,hp⟩ := p
  obtain ⟨q,lq,hq⟩ := q
  refine ⟨p.append (Walk.cons e q),by rw [Walk.length_append,Walk.length_cons]; omega,?_⟩
  rw [Walk.support_append,Walk.support_cons,List.tail_cons]
  exact fun v hv => Finset.mem_union.mpr ((List.mem_append.mp hv).imp (hp v) (hq v))

variable [Fintype V] [DecidableRel G.Adj] [NeZero n]

def Rich (G : SimpleGraph V) (n d cap : ℕ) : Prop :=
  ∀ (u w : V), G.Adj u w → ∀ F : Finset V, F.card ≤ cap*n*n → Clear G d u w F →
    ∃ (B : Block G n) (a : V), B.start = w ∧ G.Adj B.stop a ∧
      Disjoint B.area F ∧ ∀ T : Finset V, (∀ z ∈ T, z ∈ B.area ∨ z ∈ F) → Clear G d B.stop a T

theorem supply (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    {K M : ℕ} (window : DyadicCover.Window G (2*n+1) K M) (room : DyadicCover.Room n K M)
    (big : 23 ≤ n) (eq : d+1=n) (cap : ℕ)
    (bound : cap ≤ 49) : Rich G n d cap := by
  classical
  intro u w e F small safe
  have lim (f : ℕ) (h : f ≤ cap*n*n + 3*n+2) : f ≤ 50*n*n := by
    have le := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n bound)
    nlinarith
  obtain ⟨S,a,h,hs,next⟩ := sector g hd window room big eq e F (lim _ (by omega)) safe 2 (by decide) le_rfl
  have sz := S.size
  have sz2 : (S.area ∪ F).card ≤ cap*n*n+3*n+2 :=
    (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨T,b,hb,hb',ready⟩ := sector g hd window room big eq h (S.area ∪ F) (lim _ (by omega))
    (next _ (fun _ => Finset.mem_union.mp)) 1 le_rfl (by decide)
  obtain ⟨sep,tf⟩ := Finset.disjoint_union_right.mp hb'
  let A := S.area ∪ T.area
  have size : A.card ≤ 6*n+4 := (Finset.card_union_le _ _).trans (by have := T.size; omega)
  have enter : w ∈ A := Finset.mem_union_left _ S.enters
  have leave : T.stop ∈ A := Finset.mem_union_right _ T.leaves
  have fromA (v : V) (hv : v ∈ A) : Near G A w v (5*n) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (S.fromStart v s).weaken Finset.subset_union_left (by omega)
    · exact (S.fromStart _ S.leaves).cross (T.fromStart _ t) h (by omega)
  have toA (v : V) (hv : v ∈ A) : Near G A v T.stop (5*n) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (S.toStop _ s).cross (T.toStop _ T.enters) h (by omega)
    · exact (T.toStop v t).weaken Finset.subset_union_right (by omega)
  have routes (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
      Route G A w T.stop (S.base+T.base+((2*n-3)*x+(2*n-1)*y)) := by
    have r := (S.vary x hx).join (T.vary y hy) h sep.symm
    rw [show S.base+T.base+((2*n-3)*x+(2*n-1)*y) =
      S.base+(2*n-3)*x+(T.base+(2*n-1)*y) by ring]
    exact r
  let B : Block G n := ⟨A,w,T.stop,size,enter,leave,fromA,toA,S.base+T.base,
    by have := S.pos; omega,by have := S.short; have := T.short; omega,routes⟩
  refine ⟨B,b,rfl,hb,Finset.disjoint_union_left.mpr ⟨hs,tf⟩,?_⟩
  intro U sub
  apply ready
  intro z hz
  rcases sub z hz with ha|hf
  · exact (Finset.mem_union.mp ha).elim (fun s => Or.inr (Finset.mem_union_left _ s)) Or.inl
  · exact Or.inr (Finset.mem_union_right _ hf)

end OddFarCycles
end
end

section

namespace FarCycles

def reachCap (n : ℕ) := if n≤25 then 37 else 49
def span (n : ℕ) := if n≤25 then 3*n else 4*n
abbrev Plenty {V : Type} (G : SimpleGraph V) (n d : ℕ) := Rich G n d (reachCap n)

theorem cap_covers {n : ℕ} (hn : 24 ≤ n) :
    6*n*span n + (6*n*span n + 6*n) ≤ reachCap n*n*n := by
  unfold span reachCap
  split <;> nlinarith

end FarCycles

section

/- Consecutive increments give a sharp central interval even with an
individual cap on each coefficient. This shortens the required prefix. -/
namespace FarCycles.Chain
variable {n r z : ℕ}

/-- At most r coins suffice throughout the lower part. -/
theorem lower_interval (hn : 3 ≤ n) (hlo : (n-2)*(n-3) ≤ z) (hhi : z ≤ (n-2)*r) :
    ∃ x ≤ r, ∃ y ≤ r, z = (n-2)*x + (n-1)*y := by
  let q := z / (n-2)
  let u := z % (n-2)
  have pos : 0 < n-2 := by omega
  have hu : u < n-2 := Nat.mod_lt z pos
  have he : u + (n-2)*q = z := Nat.mod_add_div z (n-2)
  have hq : n-3 ≤ q := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rwa [mul_comm]
  have hqr : q ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ pos
    omega
  refine ⟨q-u,by omega,u,by omega,?_⟩
  rw [show n-1=n-2+1 by omega,Nat.mul_sub,Nat.add_mul,Nat.one_mul]
  have h := Nat.mul_le_mul_left (n-2) (by omega : u ≤ q)
  omega

/-- Reflect the lower part at the upper endpoint. The gap between the
two parts consists precisely of sums of r coins. -/
theorem central (hn : 3 ≤ n) (hlo : (n-2)*(n-3) ≤ z)
    (hhi : z+(n-2)*(n-3) ≤ (n-2)*r+(n-1)*r) :
    ∃ x ≤ r, ∃ y ≤ r, z = (n-2)*x + (n-1)*y := by
  by_cases h : z ≤ (n-2)*r
  · exact lower_interval hn hlo h
  by_cases h' : z ≤ (n-1)*r
  · let y := z - (n-2)*r
    have he : (n-1)*r=(n-2)*r+r := by
      rw [show n-1=n-2+1 by omega, Nat.add_mul,Nat.one_mul]
    have hy : y ≤ r := by dsimp [y]; omega
    refine ⟨r-y,by omega,y,hy,?_⟩
    rw [show n-1=n-2+1 by omega,Nat.mul_sub,Nat.add_mul,Nat.one_mul]
    have hmul := Nat.mul_le_mul_left (n-2) hy
    have hsum : y+(n-2)*r=z := by dsimp [y]; omega
    omega
  let w := (n-2)*r + (n-1)*r - z
  have low : (n-2)*(n-3) ≤ w := by dsimp [w]; omega
  have high : w ≤ (n-2)*r := by dsimp [w]; omega
  obtain ⟨x,hx,y,hy,hxy⟩ := lower_interval hn low high
  refine ⟨r-x,by omega,r-y,by omega,?_⟩
  rw [Nat.mul_sub,Nat.mul_sub]
  have hmx := Nat.mul_le_mul_left (n-2) hx
  have hmy := Nat.mul_le_mul_left (n-1) hy
  dsimp [w] at hxy
  omega

end FarCycles.Chain
end

section

/-
A partial route counts the vertices visited after leaving its initial vertex.
When it returns to that vertex, its length is the length of the resulting cycle.
-/
namespace FarCycles
open SimpleGraph
namespace Chain
variable {V : Type} {G : SimpleGraph V} {n : ℕ}

def Part (G : SimpleGraph V) (S : Finset V) (a b : V) (m : ℕ) : Prop :=
  (a = b ∧ m = 0) ∨ ∃ t, G.Adj a t ∧ Route G S t b m

variable {S T : Finset V} {a b c e : V} {m l : ℕ}

theorem Part.extend [DecidableEq V] (p : Part G S a b m) (q : Route G T c e l)
    (h : G.Adj b c) (hd : Disjoint S T) : Part G (S ∪ T) a e (m+l) := by
  right
  rcases p with ⟨rfl,rfl⟩ | ⟨t,ht,pp⟩
  · rw [zero_add]
    obtain ⟨w,hw,lw,sw⟩ := q
    exact ⟨c,h,w,hw,lw,fun z hz => Finset.mem_union.mpr (Or.inr (sw z hz))⟩
  · exact ⟨t,ht,pp.join q h hd⟩

theorem Part.close (p : Part G S a a m) (hm : 3 ≤ m) : cycleGraph m ⊑ G := by
  rcases p with ⟨_,h⟩ | ⟨t,ht,w,hw,lw,_⟩
  · omega
  have hl : w.support.length = m := w.length_support.trans lw
  obtain ⟨C,_⟩ := SignedFactor.cycle_of_circular_list G w.support (by omega)
    hw.support_nodup w.isChain_adj_support (fun _ => by simpa using ht)
  rw [← hl]
  exact ⟨C⟩
end Chain
end FarCycles
end

section

/- Blocks are listed from newest to oldest. A contact with the first old
block that meets a proposed extension leaves a long intervening prefix. -/
namespace FarCycles.Chain
open SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {n : ℕ}

def patch : List (Block G n) → Finset V
  | [] => ∅
  | B::xs => patch xs ∪ B.area

theorem patch_append (xs ys : List (Block G n)) : patch xs ⊆ patch (xs++ys) := by
  induction xs with
  | nil => simp [patch]
  | cons B xs ih =>
    simp only [List.cons_append,patch]
    exact Finset.union_subset_union ih (Finset.Subset.refl _)

theorem patch_head (xs ys : List (Block G n)) (A : Block G n) :
    A.area ⊆ patch (xs++A::ys) := by
  induction xs with
  | nil => exact Finset.subset_union_right
  | cons B xs ih => exact ih.trans Finset.subset_union_left

theorem patch_size (xs : List (Block G n)) : (patch xs).card ≤ 6*n*xs.length := by
  induction xs with
  | nil => simp [patch]
  | cons B xs ih =>
    rw [patch,List.length_cons,Nat.mul_succ]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih B.size)

theorem patch_prefix (xs ys : List (Block G n)) (A : Block G n) {k : ℕ}
    (h : xs.length < k) : A.area ⊆ patch ((xs++A::ys).take k) := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => omega
    | succ k => exact Finset.subset_union_right
  | cons B xs ih =>
    rw [List.length_cons] at h
    cases k with
    | zero => omega
    | succ k => exact (ih (k:=k) (by omega)).trans Finset.subset_union_left

end FarCycles.Chain
end

section

/- A segment has a base route and two independent counts of increments.
Each new block can contribute one increment of either kind, or both. -/
namespace FarCycles.Chain
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n r : ℕ} {a b : V} {S : Finset V}

def Choices (G : SimpleGraph V) (n : ℕ) (S : Finset V) (a b : V) (r : ℕ) : Prop :=
  ∃ m, r ≤ m ∧ m ≤ (2*n+4)*r ∧ ∀ x y : ℕ, x ≤ r → y ≤ r →
    Part G S a b (m + 2*((n-2)*x + (n-1)*y))

theorem split_count (x : ℕ) (hx : x ≤ r+1) : ∃ i j, i ≤ r ∧ j ≤ 1 ∧ x = i+j := by
  by_cases h : x ≤ r
  · exact ⟨x,0,h,by decide,rfl⟩
  · exact ⟨r,1,le_rfl,le_rfl,by omega⟩

theorem no_choices (G : SimpleGraph V) (n : ℕ) (S : Finset V) (b : V) :
    Choices G n S b b 0 := by
  refine ⟨0,le_rfl,Nat.zero_le _,?_⟩
  intro x y hx hy
  exact Or.inl ⟨rfl,by simp [Nat.eq_zero_of_le_zero hx,Nat.eq_zero_of_le_zero hy]⟩

variable [DecidableEq V]

theorem Choices.extend (hc : Choices G n S a b r) (B : Block G n)
    (h : G.Adj b B.start) (hd : Disjoint S B.area) :
    Choices G n (S ∪ B.area) a B.stop (r+1) := by
  obtain ⟨m,hm,hm',routes⟩ := hc
  refine ⟨m+B.base,Nat.add_le_add hm B.pos,?_,?_⟩
  · rw [Nat.mul_succ]
    exact Nat.add_le_add hm' B.short
  intro x y hx hy
  obtain ⟨i,j,hi,hj,rfl⟩ := split_count x hx
  obtain ⟨k,l,hk,hl,rfl⟩ := split_count y hy
  have p := (routes i k hi hk).extend (B.routes j l hj hl) h hd
  rw [show m+B.base + 2*((n-2)*(i+j) + (n-1)*(k+l)) =
    (m + 2*((n-2)*i + (n-1)*k)) + (B.base + 2*((n-2)*j + (n-1)*l)) by ring]
  exact p

/-- For each old block, the prefix strictly newer than it realizes all
the lengths given by its choices and avoids that old block. -/
structure Valid (xs : List (Block G n)) (b : V) : Prop where
  size : xs.length ≤ (patch xs).card
  segment : ∀ pre A post, xs = pre ++ A::post →
    Disjoint (patch pre) A.area ∧ Choices G n (patch pre) A.stop b pre.length

theorem valid_nil (b : V) : Valid (G:=G) (n:=n) [] b := by
  refine ⟨Nat.zero_le _,?_⟩
  intro pre A post h
  simp at h

theorem Valid.extend {xs : List (Block G n)} (hv : Valid xs b) (B : Block G n)
    (h : G.Adj b B.start) (hd : Disjoint B.area (patch xs)) :
    Valid (B::xs) B.stop := by
  constructor
  · rw [List.length_cons,patch,Finset.card_union_of_disjoint hd.symm]
    exact Nat.add_le_add hv.size (Finset.card_pos.mpr ⟨_,B.enters⟩)
  intro pre A post hpre
  cases pre with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at hpre
    obtain ⟨rfl,rfl⟩ := hpre
    exact ⟨by simp [patch],no_choices _ _ _ _⟩
  | cons C pre =>
    simp only [List.cons_append,List.cons.injEq] at hpre
    obtain ⟨rfl,rfl⟩ := hpre
    obtain ⟨sep,choices⟩ := hv.segment pre A post rfl
    have dA := Finset.disjoint_of_subset_right (patch_head pre post A) hd
    have dpre := Finset.disjoint_of_subset_right (patch_append pre (A::post)) hd
    exact ⟨Finset.disjoint_union_left.mpr ⟨sep,dA⟩, choices.extend B h dpre.symm⟩

end FarCycles.Chain
end

/- Switching two disjoint paths along a bridge. The total number of
vertices in the two new paths differs from the old sum by an even
number. No coloring assumption on the ambient graph is needed. -/
namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {S : Finset V}

lemma path_switch {a b c e x y : V} (p : G.Walk a b) (q : G.Walk c e)
    (hp : p.IsPath) (hq : q.IsPath) (sp : ∀ v ∈ p.support, v ∈ S)
    (sq : ∀ v ∈ q.support, v ∈ S) (sep : ∀ v ∈ p.support, v ∉ q.support)
    (r : G.Walk x y) (hr : r.IsPath) (sr : ∀ v ∈ r.support, v ∈ S)
    (hx : x ∈ p.support) (hy : y ∈ q.support)
    (left : ∀ v ∈ r.support, v ∈ p.support → v=x)
    (right : ∀ v ∈ r.support, v ∈ q.support → v=y) [DecidableEq V] :
    Route G S a e ((p.takeUntil x hx).length+r.length+(q.dropUntil y hy).length+1) := by
  let l := p.takeUntil x hx
  let t := q.dropUntil y hy
  have sl : l.support ⊆ p.support := p.support_takeUntil_subset_support hx
  have st : t.support ⊆ q.support := q.support_dropUntil_subset_support hy
  have hl := paste (hp.takeUntil hx) hr (fun v hv h => left v h (sl hv))
  have hlt : ((l.append r).append t).IsPath := by
    apply paste hl (hq.dropUntil hy)
    intro v hv ht
    rcases (Walk.mem_support_append_iff _ _).mp hv with h|h
    · exact (sep v (sl h) (st ht)).elim
    · exact right v h (st ht)
  refine ⟨_,hlt,by rw [Walk.length_append,Walk.length_append],?_⟩
  intro v hv
  rcases (Walk.mem_support_append_iff _ _).mp hv with h|h
  · exact ((Walk.mem_support_append_iff _ _).mp h).elim (fun hv => sp _ (sl hv)) (sr v)
  · exact sq _ (st h)

lemma cross {a b c e : V} {s t k : ℕ}
    (A B : Finset V) (sep : Disjoint A B)
    (pA : Route G A a b s) (qB : Route G B c e t) (sa : A ⊆ S) (sb : B ⊆ S)
    (link : Near G S a c k) :
    ∃ x y, x ≤ s+t+k ∧ y ≤ s+t+k ∧ (x+y)%2=(s+t)%2 ∧
      Route G S a e x ∧ Route G S c b y := by
  classical
  obtain ⟨p,hp,lp,ap⟩ := pA
  obtain ⟨q,hq,lq,bq⟩ := qB
  have sp : ∀ v ∈ p.support, v ∈ S := fun v h => sa (ap v h)
  have sq : ∀ v ∈ q.support, v ∈ S := fun v h => sb (bq v h)
  have dis : ∀ v ∈ p.support, v ∉ q.support :=
    fun v h h' => Finset.disjoint_left.mp sep (ap v h) (bq v h')
  obtain ⟨r,lr,sr⟩ := link
  let U : Set V := {v | v ∈ p.support}
  let W : Set V := {v | v ∈ q.support}
  obtain ⟨y,hy,r',hr',lr',sub',end'⟩ :=
    trim_to W q.start_mem_support r.bypass r.bypass_isPath
  obtain ⟨x,hx,w,hw,lw,sub,first⟩ :=
    trim_to U p.start_mem_support r'.reverse hr'.reverse
  have subw (v : V) (h : v ∈ w.support) : v ∈ r'.support := by simpa using sub h
  have sw (v : V) (h : v ∈ w.support) : v ∈ S :=
    sr v (r.support_bypass_subset_support (sub' (subw v h)))
  have endw : ∀ v ∈ w.support, v ∈ q.support → v = y :=
    fun v h => end' v (subw v h)
  have h1 := path_switch p q hp hq sp sq dis w.reverse hw.reverse
    (fun v h => sw v (by simpa using h)) hx hy
    (fun v h => first v (by simpa using h)) (fun v h => endw v (by simpa using h))
  have h2 := path_switch q p hq hp sq sp (fun v h h' => dis v h' h) w hw sw hy hx endw first
  rw [Walk.length_reverse] at h1 lw
  have l1 := congrArg Walk.length (p.take_spec (show x ∈ p.support from hx))
  have l2 := congrArg Walk.length (q.take_spec (show y ∈ q.support from hy))
  rw [Walk.length_append] at l1 l2
  have := r.length_bypass_le_length
  refine ⟨_,_,?_,?_,?_,h1,h2⟩ <;> omega

end FarCycles

namespace FarCycles.Chain
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n : ℕ}
variable [DecidableEq V]

/-- A run records the links between consecutive blocks. -/
inductive Run (G : SimpleGraph V) (n : ℕ) : List (Block G n) → V → Prop
  | empty (u : V) : Run G n [] u
  | push {xs : List (Block G n)} {b : V} (prev : Run G n xs b)
      (B : Block G n) (link : G.Adj b B.start) (sep : Disjoint B.area (patch xs)) :
      Run G n (B::xs) B.stop

variable {xs : List (Block G n)} {b : V}

theorem Run.valid (run : Run G n xs b) : Valid xs b := by
  induction run with
  | empty u => exact valid_nil u
  | push _ B h d ih => exact ih.extend B h d

lemma patch_cat (l r : List (Block G n)) : patch (l++r) = patch l ∪ patch r := by
  induction l with
  | nil => simp [patch]
  | cons A l ih => simp only [List.cons_append,patch,ih]; rw [Finset.union_right_comm]

lemma Run.cut (run : Run G n xs b) (l r : List (Block G n)) (B : Block G n)
    (eq : xs = l++B::r) :
    (∃ t, Run G n r t ∧ G.Adj t B.start) ∧
    Disjoint (patch l) (patch r ∪ B.area) ∧ Disjoint B.area (patch r) ∧
    Choices G n (patch l) B.stop b l.length := by
  have ch := (run.valid.segment l B r eq).2
  refine ⟨?_,?_,?_,ch⟩
  all_goals
    clear ch
    induction run generalizing l with
    | empty u => simp at eq
    | @push ys t prev C link sep ih =>
      cases l with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        first | exact ⟨t,prev,link⟩ | exact sep | simp [patch]
      | cons A l =>
        simp only [List.cons_append,List.cons.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        first
        | exact ih l rfl
        | rw [patch_cat,patch] at sep
          exact Finset.disjoint_union_left.mpr ⟨ih l rfl, Finset.disjoint_of_subset_right
            Finset.subset_union_right sep⟩

/-- The first hit leaves all the intervening blocks available. -/
def Touch (G : SimpleGraph V) (n : ℕ) (X : Finset V) (w : V) (A : Block G n) : Prop :=
  ∃ z ∈ A.area, ∃ p : G.Walk w z, p.length ≤ 7*n ∧ ∀ v ∈ p.support, v ∈ X → v=z

variable [Fintype V]

lemma Touch.toStop {A : Block G n} {X : Finset V} {w : V}
    (touch : Touch G n X w A) :
    ∃ m ≤ 12*n+1, Route G (Xᶜ ∪ A.area) w A.stop m := by
  obtain ⟨z,hz,p,lp,hp⟩ := touch
  obtain ⟨q,lq,hq⟩ := A.toStop z hz
  let r := p.append q
  have le := r.length_bypass_le_length
  rw [show r.length=p.length+q.length from Walk.length_append _ _] at le
  refine ⟨_,?_,r.bypass,r.bypass_isPath,rfl,?_⟩
  · omega
  · intro v hv
    rcases (Walk.mem_support_append_iff p q).mp (r.support_bypass_subset_support hv) with e|e
    · by_cases h : v ∈ X
      · exact Finset.mem_union_right _ ((hp v e h).symm ▸ hz)
      · exact Finset.mem_union_left _ (Finset.mem_compl.mpr h)
    · exact Finset.mem_union_right _ (hq v e)

lemma Touch.toStart {A : Block G n} {X : Finset V} {w : V}
    (touch : Touch G n X w A) :
    Near G (Xᶜ ∪ A.area) w A.start (12*n) := by
  obtain ⟨z,hz,p,lp,hp⟩ := touch
  obtain ⟨q,lq,hq⟩ := A.fromStart z hz
  refine ⟨p.append q.reverse,by rw [Walk.length_append,Walk.length_reverse]; omega,?_⟩
  intro v hv
  rcases (Walk.mem_support_append_iff _ _).mp hv with e|e
  · by_cases h : v ∈ X
    · exact Finset.mem_union_right _ ((hp v e h).symm ▸ hz)
    · exact Finset.mem_union_left _ (Finset.mem_compl.mpr h)
  · exact Finset.mem_union_right _ (hq v (by simpa using e))

end FarCycles.Chain

namespace FarCycles.Chain
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n r : ℕ} [DecidableEq V]

theorem four_gate {m : ℕ} (hn : 24 ≤ n) (hr : 4*n ≤ r)
    (hm : m ≤ (2*n+4)*r+32*n) (he : Even m) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ x ≤ r, ∃ y ≤ r,
      2^k = m + 2*((n-2)*x + (n-1)*y) := by
  let t := (n-2)*(n-3)
  have hnn := Nat.mul_le_mul_right n hn
  have ht : t = n*n - 5*n + 6 := by
    dsimp [t]
    rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub,mul_comm n 3]
    omega
  have hbound : m+6*t ≤ 2*((n-2)*r+(n-1)*r) := by
    have h1 := Nat.mul_le_mul_left (2*n-10) hr
    have h2 : (2*n-10)*(4*n) = 8*(n*n)-40*n := by
      rw [Nat.sub_mul,show 2*n*(4*n)=8*(n*n) by ring,show 10*(4*n)=40*n by ring]
    rw [h2,Nat.sub_mul,Nat.mul_assoc] at h1
    rw [Nat.add_mul, Nat.mul_assoc] at hm
    rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul]
    omega
  obtain ⟨u,hu⟩ := he
  obtain ⟨k,hlo,hhi⟩ := LargeFactorArithmetic.dyadic_interval (u+t) (by omega)
  have hz : t ≤ 2^k-u := by omega
  have hz' : 2^k-u+t ≤ (n-2)*r+(n-1)*r := by omega
  obtain ⟨x,hx,y,hy,hxy⟩ := central (by omega : 3 ≤ n) hz hz'
  have hk : 1 ≤ k := by
    by_contra h
    rw [show k=0 by omega, pow_zero] at hlo
    omega
  refine ⟨k+1, by omega, x,hx,y,hy,?_⟩
  rw [pow_succ, ← hxy]
  omega

/-- For n=24 or 25 and fewer than 100 blocks, 4096 and
8192 suffice as the two possible target lengths. -/
theorem long_gate {m : ℕ} (hn : 24 ≤ n) (hr : span n ≤ r)
    (hm : m ≤ (2*n+4)*r+32*n) (he : Even m) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ x ≤ r, ∃ y ≤ r,
      2^k = m + 2*((n-2)*x + (n-1)*y) := by
  by_cases h : 4*n ≤ r
  · exact four_gate hn h hm he
  have small : n≤25 := by unfold span at hr; split at hr <;> omega
  rw [span,if_pos small] at hr
  obtain ⟨u,hu⟩ := he
  have mlim := Nat.mul_le_mul_right r (by omega : 2*n+4 ≤ 54)
  have clim := Nat.mul_le_mul (by omega : n-2 ≤ 23) (by omega : n-3 ≤ 22)
  have dl := Nat.mul_le_mul_right r (by omega : 22 ≤ n-2)
  have dr := Nat.mul_le_mul_right r (by omega : 23 ≤ n-1)
  have ex : ∃ k : ℕ, 2 ≤ k ∧ u+506 ≤ 2^k ∧ 2^k+506 ≤ u+45*r := by
    by_cases low : u+506 ≤ 2048
    · exact ⟨11,by decide,by norm_num; omega,by norm_num; omega⟩
    · exact ⟨12,by decide,by norm_num; omega,by norm_num; omega⟩
  obtain ⟨k,hk,hlo,hhi⟩ := ex
  obtain ⟨x,hx,y,hy,hxy⟩ := central (by omega : 3 ≤ n)
    (by omega : (n-2)*(n-3) ≤ 2^k-u)
    (by omega : 2^k-u+(n-2)*(n-3) ≤ (n-2)*r+(n-1)*r)
  refine ⟨k+1,by omega,x,hx,y,hy,?_⟩
  rw [pow_succ,← hxy]
  omega

theorem Part.join {a b c : V} {S T : Finset V} {m l : ℕ} (p : Part G S a b m)
    (q : Part G T b c l) (sep : Disjoint S T) : Part G (S ∪ T) a c (m+l) := by
  rcases q with ⟨rfl,rfl⟩|⟨v,h,q⟩
  · rw [Nat.add_zero]
    rcases p with h|⟨w,e,p,sp,lp,hp⟩
    · exact Or.inl h
    · exact Or.inr ⟨w,e,p,sp,lp,fun z hz => Finset.mem_union_left _ (hp z hz)⟩
  · exact p.extend q h sep

lemma odd_if_lost (hn : 24 ≤ n) (hr : span n ≤ r)
    (none : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    {S T : Finset V} {a b c : V} {m l : ℕ} (lower : r ≤ m)
    (upper : m+l ≤ (2*n+4)*r+32*n)
    (motion : ∀ x y : ℕ, x ≤ r → y ≤ r →
      Part G S a b (m + 2*((n-2)*x + (n-1)*y)))
    (edge : G.Adj b c) (back : Route G T c a l) (sep : Disjoint S T) :
    (m+l)%2 = 1 := by
  by_contra bad
  have he : Even (m+l) := Nat.even_iff.mpr (by omega)
  obtain ⟨k,hk,x,hx,y,hy,eq⟩ := long_gate hn hr upper he
  have lowerSpan : 3*n ≤ span n := by unfold span; split <;> omega
  have hc := ((motion x y hx hy).extend back edge sep).close (by omega)
  rw [add_right_comm,← eq] at hc
  exact none ⟨k,hk,hc⟩

/-- Two remote contacts and the end of the chain determine three possible
closures. In a counterexample these would all have odd length. -/
lemma fork (hn : 24 ≤ n) {s : ℕ} (hr : span n ≤ r) (hs : span n ≤ s)
    (none : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    {S T U X : Finset V} {a b c e w t : V}
    {h k l j : ℕ} (sh : h ≤ 12*n+1) (sk : k ≤ 2*n+4)
    (sl : l ≤ 32*n) (sj : j ≤ 32*n)
    (par : (l+j)%2=(h+k)%2)
    (m1 : Choices G n S a b r) (e1 : G.Adj b c)
    (m2 : Choices G n T e t s) (e2 : G.Adj t w)
    (q : Route G U w a h) (p : Route G X c e k)
    (q' : Route G (U ∪ X) w e l) (p' : Route G (U ∪ X) c a j)
    (st : Disjoint S T) (su : Disjoint S (U ∪ X)) (tu : Disjoint T (U ∪ X))
    (ux : Disjoint U X) : False := by
  obtain ⟨m,lm,um,f⟩ := m1
  obtain ⟨m',lm',um',g⟩ := m2
  have h1 := odd_if_lost hn hr none lm (by omega : m+j ≤ _) f e1 p' su
  have h2 := odd_if_lost hn hs none lm' (by omega : m'+l ≤ _) g e2 q' tu
  have ss := Finset.disjoint_union_right.mp su
  have tt := Finset.disjoint_union_right.mp tu
  have motion (x y : ℕ) (hx : x ≤ r+s) (hy : y ≤ r+s) :
      Part G (S ∪ X ∪ T) a t (m+k+m'+2*((n-2)*x+(n-1)*y)) := by
    let i := min x r
    let u := min y r
    have xr : i ≤ r := min_le_right _ _
    have yr : u ≤ r := min_le_right _ _
    have xs : x-i ≤ s := by unfold i; omega
    have ys : y-u ≤ s := by unfold u; omega
    have z := ((f i u xr yr).extend p e1 ss.2).join (g (x-i) (y-u) xs ys)
      (Finset.disjoint_union_left.mpr ⟨st,tt.2.symm⟩)
    convert z using 1
    rw [Nat.mul_sub (n-2), Nat.mul_sub (n-1)]
    have hi := Nat.mul_le_mul_left (n-2) (show i ≤ x from min_le_left _ _)
    have hu := Nat.mul_le_mul_left (n-1) (show u ≤ y from min_le_left _ _)
    omega
  have h3 := odd_if_lost hn (by omega : span n ≤ r+s) none
    (by omega : r+s ≤ m+k+m') (by rw [Nat.mul_add]; omega : m+k+m'+h ≤ _)
    motion e2 q (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨ss.1,ux.symm⟩,tt.1⟩)
  omega

end FarCycles.Chain

namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n d : ℕ}

lemma Clear.mono {u w : V} {X Y : Finset V} (ok : Clear G d u w X) (sub : Y ⊆ X) :
    Clear G d u w Y := by
  obtain ⟨B,sz,h⟩ := ok
  refine ⟨B,sz,?_⟩
  rintro v p e hp lp ⟨x,hx,hy⟩
  exact h v p e hp lp ⟨x,hx,sub hy⟩

namespace Chain
variable [DecidableEq V]

def Live (G : SimpleGraph V) (n d : ℕ) (xs : List (Block G n)) (b w : V) : Prop :=
  Run G n xs b ∧ G.Adj b w ∧ Clear G d b w (patch xs)

lemma maximal [Fintype V] (n d : ℕ) {u w : V} (e : G.Adj u w) :
    ∃ (xs : List (Block G n)) (b a : V), Live G n d xs b a ∧
      ∀ (B : Block G n) (z : V), ¬ Live G n d (B::xs) B.stop z := by
  classical
  let P (k : ℕ) := ∃ (ys : List (Block G n)) (b a : V), Live G n d ys b a ∧ ys.length=k
  have zero : P 0 := by
    refine ⟨[],u,w,⟨.empty _,e,∅,by simp,?_⟩,rfl⟩
    simp [patch]
  let A := (Finset.range (Fintype.card V + 1)).filter P
  have ha : A.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨by simp,zero⟩⟩
  obtain ⟨xs,b,a,h,eq⟩ := (Finset.mem_filter.mp (A.max'_mem ha)).2
  refine ⟨xs,b,a,h,?_⟩
  intro B z hl
  have le := hl.1.valid.size.trans (Finset.card_le_univ _)
  have mem : (B::xs).length ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),_,_,_,hl,rfl⟩
  have hi : (B::xs).length ≤ A.max' ha := Finset.le_max' A _ mem
  rw [List.length_cons] at hi
  omega

/-- If adding a candidate fails, either it already meets the chain or
the next exit is blocked by it. In both cases a short path reaches the
old chain and avoids the set reserved for this application. -/
lemma approach (ld : d+2=n) (supply : Plenty G n d)
    {xs : List (Block G n)} {b w : V} (live : Live G n d xs b w)
    (maximality : ∀ (B : Block G n) (z : V), ¬ Live G n d (B::xs) B.stop z)
    (F : Finset V) (sub : F ⊆ patch xs) (sz : F.card ≤ reachCap n*n*n) :
    ∃ z ∈ patch xs, ∃ p : G.Walk w z, p.length ≤ 7*n ∧ ∀ v ∈ p.support, v ∉ F := by
  obtain ⟨run,adj,clear⟩ := live
  obtain ⟨B,a,rfl,edge,fresh,next⟩ := supply b w adj F sz (clear.mono sub)
  by_cases touch : Disjoint B.area (patch xs)
  · have blocked : ¬ Clear G d B.stop a (patch (B::xs)) :=
      fun ok => maximality B a ⟨run.push B adj touch,edge,ok⟩
    have clean := next (B.area ∪ F) (fun _ => Finset.mem_union.mp)
    obtain ⟨S,size,hs⟩ := clean
    have fail : ¬ ∀ z (p : G.Walk a z) (h : G.Adj B.stop a),
        (Walk.cons h p).IsPath → p.length = d →
        (∃ x ∈ p.support, x ∈ patch (B::xs)) → z ∈ S :=
      fun good => blocked ⟨S,size,good⟩
    push Not at fail
    obtain ⟨z,p,h,hp,lp,⟨x,hx,old⟩,bad⟩ := fail
    have av (y : V) (hy : y ∈ p.support) (hf : y ∈ B.area ∪ F) : False :=
      bad (hs z p h hp lp ⟨y,hy,hf⟩)
    have hx' : x ∈ patch xs :=
      (Finset.mem_union.mp old).resolve_right (fun hv => av x hx (Finset.mem_union_left _ hv))
    obtain ⟨q,lq,inside⟩ := B.fromStart _ B.leaves
    let r := p.takeUntil x hx
    refine ⟨x,hx',q.append (Walk.cons edge r),?_,?_⟩
    · have lr : r.length ≤ p.length := p.length_takeUntil_le_length hx
      rw [Walk.length_append,Walk.length_cons]
      omega
    · rw [Walk.support_append,Walk.support_cons,List.tail_cons]
      intro v hv
      rcases List.mem_append.mp hv with e|e
      · exact Finset.disjoint_left.mp fresh (inside _ e)
      · exact fun hf => av v (p.support_takeUntil_subset_support hx e) (Finset.mem_union_right _ hf)
  · obtain ⟨z,hz,hy⟩ := Finset.not_disjoint_iff.mp touch
    obtain ⟨p,l,inside⟩ := B.fromStart z hz
    exact ⟨z,hy,p,by omega,fun v hv => Finset.disjoint_left.mp fresh (inside v hv)⟩

lemma locate (xs : List (Block G n)) (z : V) (h : z ∈ patch xs) :
    ∃ pre A post, xs = pre++A::post ∧ z ∈ A.area := by
  induction xs with
  | nil => simp [patch] at h
  | cons B xs ih =>
    rcases Finset.mem_union.mp h with hx|hb
    · obtain ⟨pre,A,post,rfl,ha⟩ := ih hx
      exact ⟨B::pre,A,post,rfl,ha⟩
    · exact ⟨[],B,xs,rfl,hb⟩

lemma force (ld : d+2=n) (supply : Plenty G n d)
    {xs : List (Block G n)} {b w : V} (live : Live G n d xs b w)
    (maximality : ∀ (B : Block G n) (z : V), ¬ Live G n d (B::xs) B.stop z)
    (F : Finset V) (sub : F ⊆ patch xs) (sz : F.card ≤ reachCap n*n*n) :
    ∃ pre A post, xs = pre++A::post ∧ Touch G n (patch xs) w A ∧ ¬ A.area ⊆ F := by
  obtain ⟨z,hz,p,lp,free⟩ := approach ld supply live maximality F sub sz
  obtain ⟨x,hx,q,_,lq,subset,first⟩ :=
    trim_to (↑(patch xs) : Set V) hz p.bypass p.bypass_isPath
  obtain ⟨pre,A,post,eq,ha⟩ := locate xs x hx
  have le := p.length_bypass_le_length
  exact ⟨pre,A,post,eq,⟨x,ha,q,by omega,first⟩,
    fun h => free x (p.support_bypass_subset_support (subset q.end_mem_support)) (h ha)⟩

end Chain
end FarCycles

namespace FarCycles.Chain
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n d : ℕ} [DecidableEq V]

lemma subset_take (xs : List (Block G n)) (k : ℕ) : patch (xs.take k) ⊆ patch xs := by
  have h := patch_append (xs.take k) (xs.drop k)
  rw [List.take_append_drop] at h
  exact h

lemma split_at {α : Type} {a b c d : List α} (eq : a++b=c++d) (h : a.length ≤ c.length) :
    ∃ m, c = a++m ∧ b = m++d := by
  have first := congrArg (List.take a.length) eq
  rw [List.take_left,List.take_append_of_le_length h] at first
  have de : c = a ++ c.drop a.length := by simpa only [← first] using (List.take_append_drop a.length c).symm
  refine ⟨_,de,?_⟩
  apply List.append_cancel_left (as := a)
  rw [eq,← List.append_assoc,← de]

/-- A shortest eligible return fixes the first target block. Reserving
that block and a sufficiently long interval behind it forces a second
return. -/
theorem separated (hn : 24 ≤ n) (ld : d+2=n) (supply : Plenty G n d)
    {xs : List (Block G n)} {b w : V} (live : Live G n d xs b w)
    (maximality : ∀ (B : Block G n) (z : V), ¬ Live G n d (B::xs) B.stop z) :
    ∃ newer B mid A old, xs = newer++B::(mid++A::old) ∧
      span n ≤ newer.length ∧ span n ≤ mid.length ∧
      Touch G n (patch xs) w A ∧ Touch G n (patch xs) w B := by
  classical
  have cap := cap_covers hn
  let X := patch (xs.take (span n))
  have size : X.card ≤ 6*n*span n := by
    refine (patch_size _).trans ?_
    have h := Nat.mul_le_mul_left (6*n) (List.length_take_le (span n) xs)
    exact h.trans (le_of_eq (by ring))
  let P (i : ℕ) := ∃ pre B post, xs = pre++B::post ∧ pre.length=i ∧
      span n ≤ i ∧ Touch G n (patch xs) w B
  have occ : ∃ i, P i := by
    obtain ⟨pre,B,post,eq,hb,hx⟩ := force ld supply live maximality X
      (subset_take xs _) (by nlinarith)
    refine ⟨_,pre,B,post,eq,rfl,?_,hb⟩
    by_contra! h
    apply hx
    unfold X
    rw [eq]
    exact patch_prefix _ _ _ h
  obtain ⟨pre,B,post,eq,len,long,hb⟩ := Nat.find_spec occ
  let Y := patch ((B::post).take (span n+1))
  have sizeY : Y.card ≤ 6*n*span n+6*n := by
    refine (patch_size _).trans ?_
    exact (Nat.mul_le_mul_left _ (List.length_take_le _ _)).trans (le_of_eq (by ring))
  have sub : X ∪ Y ⊆ patch xs := by
    apply Finset.union_subset (subset_take _ _)
    rw [eq,patch_cat]
    exact (subset_take _ _).trans Finset.subset_union_right
  obtain ⟨l,A,r,eq',ha,avoid⟩ := force ld supply live maximality (X ∪ Y) sub
    ((Finset.card_union_le _ _).trans (by nlinarith))
  have minimum : span n ≤ l.length := by
    by_contra! h
    apply avoid
    apply Finset.Subset.trans _ Finset.subset_union_left
    unfold X
    rw [eq']
    exact patch_prefix _ _ _ h
  have le : pre.length ≤ l.length := len.trans_le
    (Nat.find_min' occ ⟨l,A,r,eq',rfl,minimum,ha⟩)
  obtain ⟨extra,split,rest⟩ := split_at (eq.symm.trans eq') le
  have le' : span n+1 ≤ extra.length := by
    by_contra! h
    apply avoid
    apply Finset.Subset.trans _ Finset.subset_union_right
    unfold Y
    rw [rest]
    exact patch_prefix _ _ _ h
  cases extra with
  | nil => simp at le'
  | cons C mid =>
    rw [List.cons_append,List.cons.injEq] at rest
    obtain ⟨rfl,rfl⟩ := rest
    exact ⟨pre,_,mid,A,r,eq,by omega,by simp only [List.length_cons] at le'; omega,ha,hb⟩

end FarCycles.Chain

namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n d : ℕ} [Fintype V]

namespace Chain
variable [DecidableEq V]

theorem resolve (hn : 24 ≤ n)
    (none : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    {xs : List (Block G n)} {b w : V}
    (run : Run G n xs b) (edge : G.Adj b w)
    (newer : List (Block G n)) (B : Block G n)
    (mid : List (Block G n)) (A : Block G n) (old : List (Block G n))
    (eq : xs = newer++B::(mid++A::old))
    (len : span n ≤ newer.length) (len' : span n ≤ mid.length)
    (ha : Touch G n (patch xs) w A) (hb : Touch G n (patch xs) w B) : False := by
  let U := (patch xs)ᶜ ∪ A.area
  obtain ⟨⟨t,prev,e⟩,d1,d2,cs⟩ := run.cut _ _ _ eq
  obtain ⟨_,d3,_,cm⟩ := prev.cut mid old A rfl
  rw [patch_cat,patch] at d1 d2
  have incl : patch xs = patch newer ∪ (patch mid ∪ (patch old ∪ A.area) ∪ B.area) := by
    rw [eq,patch_cat,patch,patch_cat,patch]
  have da : Disjoint (patch newer) B.area := (Finset.disjoint_union_right.mp d1).2
  have dn := Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp d1).1
  have db := Finset.disjoint_union_right.mp d2
  have dnA := (Finset.disjoint_union_right.mp dn.2).2
  have dbA := (Finset.disjoint_union_right.mp db.2).2
  have dmA := (Finset.disjoint_union_right.mp d3).2
  have out (Y : Finset V) (sub : Y ⊆ patch xs) : Disjoint Y (patch xs)ᶜ :=
    Finset.disjoint_left.mpr fun _ h h' => Finset.mem_compl.mp h' (sub h)
  have out1 := out (patch newer) (by rw [incl]; exact Finset.subset_union_left)
  have out2 := out (patch mid) (by
    rw [incl]
    exact Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_right))
  have out3 := out B.area (by
    rw [incl]
    exact Finset.subset_union_right.trans Finset.subset_union_right)
  have ux : Disjoint U B.area := Finset.disjoint_union_left.mpr ⟨out3.symm,dbA.symm⟩
  obtain ⟨h,sh,q⟩ := ha.toStop
  have p : Route G B.area B.start B.stop B.base := by
    simpa using B.routes 0 0 (by decide) (by decide)
  have link : Near G (U ∪ B.area) w B.start (12*n) :=
    hb.toStart.weaken (Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _)) le_rfl
  obtain ⟨l,j,sl,sj,par,q',p'⟩ :=
    cross U B.area ux q p Finset.subset_union_left Finset.subset_union_right link
  have sk := B.short
  exact fork hn len' len none sh sk (by omega : l ≤ 32*n) (by omega : j ≤ 32*n)
    par cm e cs edge q p q' p' dn.1.symm
    (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨out2,dmA⟩,db.1.symm⟩)
    (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨out1,dnA⟩,da⟩) ux

end Chain
open Chain in
theorem without_coloring (hn : 24 ≤ n) (ld : d+2=n) (supply : Plenty G n d)
    {u w : V} (h : G.Adj u w) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_contra none
  obtain ⟨xs,b,a,live,maximality⟩ := maximal n d h
  obtain ⟨pre,B,mid,A,old,eq,len,len',ha,hb⟩ :=
    separated hn ld supply live maximality
  exact resolve hn none live.1 live.2.1 pre B mid A old eq len len' ha hb

end FarCycles

namespace FarCycles
open SimpleGraph

/-- The cubic bounded-cover even-girth case above the stated
girth threshold, with no assumption on overlap of shortest cycles. -/
theorem even_high {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 3) {K M : ℕ}
    (window : DyadicCover.Window G G.girth K M) (room : DyadicCover.Room (G.girth/2) K M)
    (large : 48 ≤ G.girth) (even : Even G.girth) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  have cyclic : ¬ G.IsAcyclic := by
    intro h
    rw [girth_eq_zero.mpr h] at large
    omega
  obtain ⟨v,p,hp,he⟩ := exists_girth_eq_length.mpr cyclic
  obtain ⟨n,hn⟩ := even_iff_two_dvd.mp even
  let : NeZero n := ⟨by omega⟩
  have g : LongGirth G n := by
    intro z q hq
    rw [← hn]
    exact girth_le_length hq
  obtain ⟨C⟩ : cycleGraph (2*n) ⊑ G :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨v,p,hp,he.symm.trans hn⟩
  let d := n-2
  rw [hn] at window room
  rw [show 2*n/2=n by omega] at room
  have make := supply g hd window room (d := d) (by omega) (by dsimp [d]; omega)
    (reachCap n) (by unfold reachCap; split <;> decide)
  exact without_coloring (by omega) (show d+2=n by dsimp [d]; omega) make (C.toHom.map_rel (SignedFactor.next_port 0))

end FarCycles



section
namespace OddFarCycles.Chain
variable {a r q u z n : ℕ}

/-- A parity correction exchanges some of q small coins for larger ones
and, if needed, omits one small coin. -/
theorem adjust (odd : a%2 = 1) (hi : q ≤ r) (room : u+a < 2*q) :
    ∃ x ≤ r, ∃ y ≤ r, a*q+u = a*x+(a+2)*y := by
  by_cases h : u%2=0
  · let y := u/2
    have hy : 2*y=u := by dsimp [y]; omega
    have bound : y ≤ q := by omega
    refine ⟨q-y,by omega,y,by omega,?_⟩
    rw [Nat.mul_sub,Nat.add_mul]
    have hmul := Nat.mul_le_mul_left a bound
    omega
  · let y := (u+a)/2
    have hy : 2*y=u+a := by dsimp [y]; omega
    have bound : y+1 ≤ q := by omega
    refine ⟨q-(y+1),by omega,y,by omega,?_⟩
    rw [Nat.mul_sub,Nat.mul_succ,Nat.add_mul]
    have hmul := Nat.mul_le_mul_left a bound
    rw [Nat.mul_succ] at hmul
    omega

theorem lower (odd : a%2=1) (cap : a+1 ≤ r) (hlo : a*a ≤ z)
    (hhi : z ≤ (a+1)*r) :
    ∃ x ≤ r, ∃ y ≤ r, z = a*x+(a+2)*y := by
  by_cases h : z ≤ a*r
  · let q := z/a
    let u := z%a
    have pos : 0 < a := by omega
    have hu : u < a := Nat.mod_lt _ pos
    have he : a*q+u=z := Nat.div_add_mod z a
    have low : a ≤ q := (Nat.le_div_iff_mul_le pos).mpr hlo
    have high : q ≤ r := Nat.le_of_mul_le_mul_left (by omega : a*q ≤ a*r) pos
    rw [← he]
    exact adjust odd high (by omega)
  · let u := z-a*r
    have he : a*r+u=z := by dsimp [u]; omega
    rw [Nat.add_mul,Nat.one_mul] at hhi
    rw [← he]
    exact adjust odd le_rfl (by omega)

/-- Equal coefficient caps allow reflection about the midpoint. -/
theorem central (odd : a%2=1) (cap : a+1 ≤ r) (hlo : a*a ≤ z)
    (hhi : z+a*a ≤ a*r+(a+2)*r) :
    ∃ x ≤ r, ∃ y ≤ r, z = a*x+(a+2)*y := by
  by_cases h : z ≤ (a+1)*r
  · exact lower odd cap hlo h
  let w := a*r+(a+2)*r-z
  have he : a*r+(a+2)*r = 2*((a+1)*r) := by ring
  have low : a*a ≤ w := by dsimp [w]; omega
  have high : w ≤ (a+1)*r := by dsimp [w]; omega
  obtain ⟨x,hx,y,hy,hxy⟩ := lower odd cap low high
  refine ⟨r-x,by omega,r-y,by omega,?_⟩
  rw [Nat.mul_sub,Nat.mul_sub]
  have hmx := Nat.mul_le_mul_left a hx
  have hmy := Nat.mul_le_mul_left (a+2) hy
  dsimp [w] at hxy
  omega

/-- Enough complete blocks give a dyadic length independently of the
parity of the base route. -/
theorem gate {m : ℕ} (hn : 24 ≤ n) (hr : 6*n+24 ≤ r)
    (hm : m ≤ (2*n+6)*r+10*n+1) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ x ≤ r, ∃ y ≤ r,
      2^k = m + ((2*n-3)*x+(2*n-1)*y) := by
  let a := 2*n-3
  have hnn := Nat.mul_le_mul_right n hn
  have ht : a*a = 4*(n*n) - 12*n + 9 := by
    dsimp [a]
    rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub,
      show 2*n*(2*n)=4*(n*n) by ring,show 2*n*3=6*n by ring,show 3*(2*n)=6*n by ring]
    omega
  have hab : a+2=2*n-1 := by dsimp [a]; omega
  have hbound : m+3*(a*a) ≤ a*r+(a+2)*r := by
    have h1 := Nat.mul_le_mul_left (2*n-10) hr
    have h2 : (2*n-10)*(6*n+24) = 12*(n*n)+48*n-(60*n+240) := by
      rw [Nat.sub_mul,show 2*n*(6*n+24)=12*(n*n)+48*n by ring,show 10*(6*n+24)=60*n+240 by ring]
    rw [h2,Nat.sub_mul,Nat.mul_assoc] at h1
    rw [Nat.add_mul, Nat.mul_assoc] at hm
    rw [hab,show a*r=(2*n-3)*r from rfl,Nat.sub_mul (2*n) 3 r,Nat.sub_mul (2*n) 1 r,Nat.one_mul,Nat.mul_assoc 2 n r]
    omega
  obtain ⟨k,hlo,hhi⟩ := OddLargeFactorArithmetic.dyadic_interval (m+a*a) (by omega)
  have hz : a*a ≤ 2^k-m := by omega
  have hz' : 2^k-m+a*a ≤ a*r+(a+2)*r := by omega
  obtain ⟨x,hx,y,hy,hxy⟩ := central (by dsimp [a]; omega : a%2=1) (by omega) hz hz'
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at hlo <;> omega
  refine ⟨k,hk,x,hx,y,hy,?_⟩
  rw [← hab]
  change 2^k=m+(a*x+(a+2)*y)
  omega

end OddFarCycles.Chain
end

section
section

/-
A partial route counts the vertices visited after leaving its initial vertex.
When it returns to that vertex, its length is the length of the resulting cycle.
-/
namespace OddFarCycles
open SimpleGraph
namespace Chain
variable {V : Type} {G : SimpleGraph V} {n : ℕ}

def Part (G : SimpleGraph V) (S : Finset V) (a b : V) (m : ℕ) : Prop :=
  (a = b ∧ m = 0) ∨ ∃ t, G.Adj a t ∧ Route G S t b m

variable {S T : Finset V} {a b c e : V} {m l : ℕ}

theorem Part.extend [DecidableEq V] (p : Part G S a b m) (q : Route G T c e l)
    (h : G.Adj b c) (hd : Disjoint S T) : Part G (S ∪ T) a e (m+l) := by
  right
  rcases p with ⟨rfl,rfl⟩ | ⟨t,ht,pp⟩
  · rw [zero_add]
    obtain ⟨w,hw,lw,sw⟩ := q
    exact ⟨c,h,w,hw,lw,fun z hz => Finset.mem_union.mpr (Or.inr (sw z hz))⟩
  · exact ⟨t,ht,pp.join q h hd⟩

theorem Part.close (p : Part G S a a m) (hm : 3 ≤ m) : cycleGraph m ⊑ G := by
  rcases p with ⟨_,h⟩ | ⟨t,ht,w,hw,lw,_⟩
  · omega
  have hl : w.support.length = m := w.length_support.trans lw
  obtain ⟨C,_⟩ := OddSignedFactor.cycle_of_circular_list G w.support (by omega)
    hw.support_nodup w.isChain_adj_support (fun _ => by simpa using ht)
  rw [← hl]
  exact ⟨C⟩

theorem contact [DecidableEq V] (B A : Block G n) (h : ¬Disjoint B.area A.area) :
    ∃ q ≤ 10*n+1, Route G (B.area ∪ A.area) B.start A.stop q := by
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨p,lp,sp⟩ := B.fromStart z hz
  obtain ⟨q,lq,sq⟩ := A.toStop z hz'
  let w := p.append q
  have len : w.bypass.length ≤ p.length + q.length :=
    w.length_bypass_le_length.trans_eq (Walk.length_append p q)
  refine ⟨w.bypass.length+1, by omega, w.bypass, w.bypass_isPath, rfl, ?_⟩
  intro x hx
  have ha := (Walk.mem_support_append_iff p q).mp (w.support_bypass_subset_support hx)
  exact Finset.mem_union.mpr (ha.imp (sp x) (sq x))

end Chain
end OddFarCycles
end

section

/- Blocks are listed from newest to oldest. A contact with the first old
block that meets a proposed extension leaves a long intervening prefix. -/
namespace OddFarCycles.Chain
open SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {n : ℕ}

def patch : List (Block G n) → Finset V
  | [] => ∅
  | B::xs => patch xs ∪ B.area

theorem patch_append (xs ys : List (Block G n)) : patch xs ⊆ patch (xs++ys) := by
  induction xs with
  | nil => simp [patch]
  | cons B xs ih =>
    simp only [List.cons_append,patch]
    exact Finset.union_subset_union ih (Finset.Subset.refl _)

theorem patch_head (xs ys : List (Block G n)) (A : Block G n) :
    A.area ⊆ patch (xs++A::ys) := by
  induction xs with
  | nil => exact Finset.subset_union_right
  | cons B xs ih => exact ih.trans Finset.subset_union_left

theorem patch_take (xs : List (Block G n)) (k : ℕ) :
    patch (xs.take k) ⊆ patch (xs.take (k+1)) := by
  induction xs generalizing k with
  | nil => simp
  | cons B xs ih =>
    cases k with
    | zero => simp [patch]
    | succ k =>
      simp only [List.take_succ_cons,patch]
      exact Finset.union_subset_union (ih k) (Finset.Subset.refl _)

theorem patch_size (xs : List (Block G n)) : (patch xs).card ≤ (6*n+4)*xs.length := by
  induction xs with
  | nil => simp [patch]
  | cons B xs ih =>
    rw [patch,List.length_cons,Nat.mul_succ]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih B.size)

def recent (xs : List (Block G n)) := patch (xs.take (6*n+24))

theorem recent_size (hn : 24 ≤ n) (xs : List (Block G n)) : (recent xs).card ≤ 44*n*n := by
  unfold recent
  refine (patch_size _).trans ?_
  rw [List.length_take]
  refine (Nat.mul_le_mul_left _ (min_le_left _ _)).trans ?_
  have h := Nat.mul_le_mul_right n hn
  rw [show (6*n+4)*(6*n+24)=36*(n*n)+168*n+96 by ring,Nat.mul_assoc 44]
  omega

theorem recent_cons (B : Block G n) (xs : List (Block G n)) :
    ∀ z ∈ recent (B::xs), z ∈ B.area ∨ z ∈ recent xs := by
  unfold recent
  generalize 6*n+24=k
  cases k with
  | zero => simp [patch]
  | succ k =>
    rw [List.take_succ_cons,patch]
    intro z hz
    exact ((Finset.mem_union.mp hz).imp_left (fun h => patch_take xs k h)).symm

theorem patch_prefix (xs ys : List (Block G n)) (A : Block G n) {k : ℕ}
    (h : xs.length < k) : A.area ⊆ patch ((xs++A::ys).take k) := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => omega
    | succ k => exact Finset.subset_union_right
  | cons B xs ih =>
    rw [List.length_cons] at h
    cases k with
    | zero => omega
    | succ k => exact (ih (k:=k) (by omega)).trans Finset.subset_union_left

theorem first_contact (B : Block G n) (xs : List (Block G n))
    (touch : ¬ Disjoint B.area (patch xs)) :
    ∃ pre A post, xs = pre ++ A::post ∧ Disjoint (patch pre) B.area ∧
      ¬ Disjoint B.area A.area := by
  induction xs with
  | nil => simp [patch] at touch
  | cons C xs ih =>
    by_cases h : Disjoint B.area C.area
    · obtain ⟨pre,A,post,he,hd,ha⟩ :=
        ih (fun hp => touch (Finset.disjoint_union_right.mpr ⟨hp,h⟩))
      exact ⟨C::pre,A,post,congrArg (List.cons C) he,
        Finset.disjoint_union_left.mpr ⟨hd,h.symm⟩,ha⟩
    · exact ⟨[],C,xs,rfl,by simp [patch],h⟩

end OddFarCycles.Chain
end

section

/- A segment has a base route and two independent counts of increments.
Each new block can contribute one increment of either kind, or both. -/
namespace OddFarCycles.Chain
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n r : ℕ} {a b : V} {S : Finset V}

def Choices (G : SimpleGraph V) (n : ℕ) (S : Finset V) (a b : V) (r : ℕ) : Prop :=
  ∃ m, r ≤ m ∧ m ≤ (2*n+6)*r ∧ ∀ x y : ℕ, x ≤ r → y ≤ r →
    Part G S a b (m + ((2*n-3)*x + (2*n-1)*y))

theorem split_count (x : ℕ) (hx : x ≤ r+1) : ∃ i j, i ≤ r ∧ j ≤ 1 ∧ x = i+j := by
  by_cases h : x ≤ r
  · exact ⟨x,0,h,by decide,rfl⟩
  · exact ⟨r,1,le_rfl,le_rfl,by omega⟩

theorem no_choices (G : SimpleGraph V) (n : ℕ) (S : Finset V) (b : V) :
    Choices G n S b b 0 := by
  refine ⟨0,le_rfl,Nat.zero_le _,?_⟩
  intro x y hx hy
  exact Or.inl ⟨rfl,by simp [Nat.eq_zero_of_le_zero hx,Nat.eq_zero_of_le_zero hy]⟩

variable [DecidableEq V]

theorem Choices.extend (hc : Choices G n S a b r) (B : Block G n)
    (h : G.Adj b B.start) (hd : Disjoint S B.area) :
    Choices G n (S ∪ B.area) a B.stop (r+1) := by
  obtain ⟨m,hm,hm',routes⟩ := hc
  refine ⟨m+B.base,Nat.add_le_add hm B.pos,?_,?_⟩
  · rw [Nat.mul_succ]
    exact Nat.add_le_add hm' B.short
  intro x y hx hy
  obtain ⟨i,j,hi,hj,rfl⟩ := split_count x hx
  obtain ⟨k,l,hk,hl,rfl⟩ := split_count y hy
  have p := (routes i k hi hk).extend (B.routes j l hj hl) h hd
  rw [show m+B.base + ((2*n-3)*(i+j) + (2*n-1)*(k+l)) =
    (m + ((2*n-3)*i + (2*n-1)*k)) + (B.base + ((2*n-3)*j + (2*n-1)*l)) by ring]
  exact p

/-- For each old block, the prefix strictly newer than it realizes all
the lengths given by its choices and avoids that old block. -/
structure Valid (xs : List (Block G n)) (b : V) : Prop where
  size : xs.length ≤ (patch xs).card
  segment : ∀ pre A post, xs = pre ++ A::post →
    Disjoint (patch pre) A.area ∧ Choices G n (patch pre) A.stop b pre.length

theorem valid_nil (b : V) : Valid (G:=G) (n:=n) [] b := by
  refine ⟨Nat.zero_le _,?_⟩
  intro pre A post h
  simp at h

theorem Valid.extend {xs : List (Block G n)} (hv : Valid xs b) (B : Block G n)
    (h : G.Adj b B.start) (hd : Disjoint B.area (patch xs)) :
    Valid (B::xs) B.stop := by
  constructor
  · rw [List.length_cons,patch,Finset.card_union_of_disjoint hd.symm]
    exact Nat.add_le_add hv.size (Finset.card_pos.mpr ⟨_,B.enters⟩)
  intro pre A post hpre
  cases pre with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at hpre
    obtain ⟨rfl,rfl⟩ := hpre
    exact ⟨by simp [patch],no_choices _ _ _ _⟩
  | cons C pre =>
    simp only [List.cons_append,List.cons.injEq] at hpre
    obtain ⟨rfl,rfl⟩ := hpre
    obtain ⟨sep,choices⟩ := hv.segment pre A post rfl
    have dA := Finset.disjoint_of_subset_right (patch_head pre post A) hd
    have dpre := Finset.disjoint_of_subset_right (patch_append pre (A::post)) hd
    exact ⟨Finset.disjoint_union_left.mpr ⟨sep,dA⟩, choices.extend B h dpre.symm⟩

end OddFarCycles.Chain
end

section

/- The first contact cannot be recent, so the intervening segment has
enough choices of length. Finiteness forces a contact eventually. -/
namespace OddFarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n d : ℕ}

namespace Chain
variable [DecidableEq V]

theorem close_segment {b : V} {r : ℕ} {S : Finset V}
    (hn : 24 ≤ n) (B A : Block G n)
    (h : G.Adj b B.start) (meeting : ¬ Disjoint B.area A.area)
    (hr : 6*n+24 ≤ r) (choices : Choices G n S A.stop b r)
    (hd : Disjoint S (B.area ∪ A.area)) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨m,hm,hm',routes⟩ := choices
  obtain ⟨q,hq,back⟩ := contact B A meeting
  have cycles (x y : ℕ) (hx : x ≤ r) (hy : y ≤ r) :
      cycleGraph (m+q+((2*n-3)*x + (2*n-1)*y)) ⊑ G := by
    rw [add_right_comm m q]
    exact ((routes x y hx hy).extend back h hd).close (by omega)
  obtain ⟨k,hk,x,hx,y,hy,he⟩ := gate hn hr (by omega : m+q ≤ (2*n+6)*r+10*n+1)
  exact ⟨k,hk,he.symm ▸ cycles x y hx hy⟩

theorem collision {b : V} {xs : List (Block G n)}
    (hn : 24 ≤ n) (hv : Valid xs b)
    (B : Block G n) (h : G.Adj b B.start)
    (fresh : Disjoint B.area (recent xs)) (touch : ¬ Disjoint B.area (patch xs)) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨pre,A,post,rfl,hB,meeting⟩ := first_contact B xs touch
  obtain ⟨hA,choices⟩ := hv.segment pre A post rfl
  have hr : 6*n+24 ≤ pre.length := le_of_not_gt fun hlt =>
    meeting (Finset.disjoint_of_subset_right (patch_prefix pre post A hlt) fresh)
  exact close_segment hn B A h meeting hr choices (Finset.disjoint_union_right.mpr ⟨hB,hA⟩)

end Chain

open Chain in
theorem dyadic [Fintype V] (hn : 24 ≤ n) (supply : Rich G n d 44)
    {u w : V} (h : G.Adj u w) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_contra none
  have grow (l : ℕ) : ∃ (xs : List (Block G n)) (b c : V), xs.length = l ∧
      Valid xs b ∧ G.Adj b c ∧ Clear G d b c (recent xs) := by
    induction l with
    | zero =>
      refine ⟨[],u,w,rfl,valid_nil u,h,?_⟩
      refine ⟨∅,by simp,?_⟩
      simp [recent,patch]
    | succ l ih =>
      obtain ⟨xs,b,c,len,hv,adj,clear⟩ := ih
      obtain ⟨B,a,enters,exits,fresh,next⟩ :=
        supply b c adj (recent xs) (recent_size hn xs) clear
      have edge : G.Adj b B.start := enters.symm ▸ adj
      have sep : Disjoint B.area (patch xs) :=
        Classical.byContradiction fun hit => none (collision hn hv B edge fresh hit)
      exact ⟨B::xs,B.stop,a,by simp [len],hv.extend B edge sep,exits,next _ (recent_cons B xs)⟩
  obtain ⟨xs,b,_,len,hv,_,_⟩ := grow (Fintype.card V + 1)
  have large := hv.size.trans (Finset.card_le_univ _)
  omega

end OddFarCycles
end

namespace OddFarCycles
open SimpleGraph

/-- The cubic bounded-cover odd-girth case above the stated
girth threshold, with no assumption on overlap of shortest cycles. -/
theorem high {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 3) {K M : ℕ}
    (window : DyadicCover.Window G G.girth K M) (room : DyadicCover.Room (G.girth/2) K M)
    (large : 49 ≤ G.girth) (odd : Odd G.girth) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  have cyclic : ¬ G.IsAcyclic := by
    intro h
    rw [girth_eq_zero.mpr h] at large
    omega
  obtain ⟨v,p,hp,he⟩ := exists_girth_eq_length.mpr cyclic
  obtain ⟨n,hn⟩ := odd
  let : NeZero n := ⟨by omega⟩
  have g : LongGirth G n := by
    intro z q hq
    rw [← hn]
    exact girth_le_length hq
  obtain ⟨C⟩ : cycleGraph (2*n+1) ⊑ G :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨v,p,hp,he.symm.trans hn⟩
  let d := n-1
  rw [hn] at window room
  rw [show (2*n+1)/2=n by omega] at room
  have make := supply g hd window room (d := d) (by omega) (by dsimp [d]; omega)
    44 (by decide)
  exact dyadic (by omega) make (C.toHom.map_rel (OddSignedFactor.next_port 0))

end OddFarCycles

end

open SimpleGraph in
theorem cubic_large_girth_of_bounded_cover {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3) (large : 48 ≤ G.girth)
    {K M : ℕ} (window : DyadicCover.Window G G.girth K M)
    (room : DyadicCover.Room (G.girth/2) K M) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  rcases Nat.even_or_odd G.girth with even|odd
  · exact FarCycles.even_high G hd window room large even
  · have ne := Nat.odd_iff.mp odd
    exact OddFarCycles.high G hd window room (by omega) odd

end

section

open SimpleGraph
open scoped Classical

/-- An upper and a lower vertex load suffice. The ratio M/K may grow
exponentially with half the girth. -/
theorem cubic_large_girth_of_weighted_cover {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3) (large : 48 ≤ G.girth)
    {I : Type} [Fintype I] (f : I → (cycleGraph G.girth).Copy G)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {K M : ℝ} (pos : 0 < K) (le : K ≤ M)
    (room : DyadicCover.RoomR (G.girth/2) K M)
    (mass : ∀ x, ∑ i, (if x ∈ Set.range (f i) then w i else 0) ∈ Set.Icc K M) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨_,_,window,room⟩ := DyadicCover.of_real f w hw pos le room mass
  exact cubic_large_girth_of_bounded_cover G hd large window room

namespace DyadicCover
open Finset

variable {V : Type} {G : SimpleGraph V} {m t : ℕ}

theorem along (small : 2*(t+1) < m) (C : (cycleGraph m).Copy G) {x : V}
    (hx : x ∈ Set.range C) :
    ∃ (z : V) (p : G.Walk x z), p.IsPath ∧ p.length = t+1 ∧
      ∀ y ∈ p.support, y ∈ Set.range C := by
  rcases Nat.even_or_odd m with even|odd
  · obtain ⟨n,rfl⟩ := even_iff_two_dvd.mp even
    let : NeZero n := ⟨by omega⟩
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,_,h⟩ := FarCycles.exit_port i (t+1) (by omega) (by omega)
    obtain ⟨p,hp,lp,inside⟩ := FarCycles.arc_shortest C i j
    exact ⟨_,p,hp,lp.trans h,inside⟩
  · obtain ⟨n,rfl⟩ := odd
    let : NeZero n := ⟨by omega⟩
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,_,h⟩ := OddFarCycles.exit_port i (t+1) (by omega) (by omega)
    obtain ⟨p,hp,lp,inside⟩ := OddFarCycles.arc_shortest C i j
    exact ⟨_,p,hp,lp.trans h,inside⟩

/-- Distinct cycle vertex sets sharing the support of a path of length t+1.
Counting sets removes changes of starting point and direction. -/
def Many (G : SimpleGraph V) (t b : ℕ) : Prop :=
  ∃ (x z : V) (p : G.Walk x z) (S : Finset (Set V)),
    p.IsPath ∧ p.length = t+1 ∧ b < S.card ∧
    ∀ A ∈ S, (∃ C : (cycleGraph G.girth).Copy G, Set.range C = A) ∧
      ∀ y ∈ p.support, y ∈ A

variable [Fintype V] [DecidableRel G.Adj]

/-- Unless some path is in more than b shortest cycles, each vertex
belongs to at most 3·2^t·b of them. -/
theorem bounded_of_sparse (hd : ∀ x, G.degree x=3)
    (every : ∀ x, ∃ C : (cycleGraph G.girth).Copy G, x ∈ Set.range C)
    {b : ℕ} (small : 2*(t+1) < G.girth) (sparse : ¬ Many G t b) :
    Window G G.girth 1 (3*2^t*b) := by
  let I := {A : Set V // ∃ C : (cycleGraph G.girth).Copy G, Set.range C = A}
  let : Fintype I := Fintype.ofFinite I
  choose f hf using fun i : I => i.property
  apply of_indexed f
  intro x
  rw [sum_boole,Nat.cast_id]
  let A := univ.filter fun i => x ∈ Set.range (f i)
  have live : A.Nonempty := by
    obtain ⟨C,hC⟩ := every x
    let i : I := ⟨Set.range C,C,rfl⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [hf]; exact hC⟩⟩
  refine ⟨card_pos.mpr live,?_⟩
  obtain ⟨R,cr,reach⟩ := FarCycles.Hit.arms hd t x 0 (by omega)
  let Y := R.image Prod.snd
  let B := fun z => univ.filter fun i : I => ∃ p : G.Walk x z, p.IsPath ∧
    p.length = t+1 ∧ ∀ y ∈ p.support, y ∈ i.val
  have cap (z : V) : (B z).card ≤ b := by
    by_contra! h
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (B z).card)
    obtain ⟨p,hp,lp,_⟩ := (mem_filter.mp hi).2
    apply sparse
    refine ⟨x,z,p,(B z).image Subtype.val,hp,lp,?_,?_⟩
    · rwa [card_image_of_injective _ Subtype.val_injective]
    intro D hD
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hD
    obtain ⟨q,hq,lq,ins⟩ := (mem_filter.mp hj).2
    have same : p = q := by
      by_contra ne
      obtain ⟨_,_,_,_,cycle,len⟩ := hp.exists_isCycle_length_le_add_of_ne hq ne
      have := girth_le_length cycle
      omega
    exact ⟨j.property,same.symm ▸ ins⟩
  have sub : A ⊆ Y.biUnion B := by
    intro i hi
    obtain ⟨z,p,hp,lp,inside⟩ := along small (f i) (mem_filter.mp hi).2
    have mem := reach x z Walk.nil p (by simpa using hp) rfl (by simpa using lp)
    refine mem_biUnion.mpr ⟨z,mem_image.mpr ⟨(x,z),mem,rfl⟩,mem_filter.mpr
      ⟨mem_univ _,p,hp,lp,?_⟩⟩
    rw [hf] at inside
    exact inside
  exact (card_le_card sub).trans ((FarCycles.Hit.union_bound Y B b (fun z _ => cap z)).trans
    (Nat.mul_le_mul_right _ (card_image_le.trans cr)))

end DyadicCover

/-- If every vertex is covered and the quantitative room condition holds,
a counterexample has more than b distinct shortest cycles through one
common path of length t+1. -/
theorem cubic_dyadic_or_many {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3) (large : 48 ≤ G.girth)
    (every : ∀ x, ∃ C : (cycleGraph G.girth).Copy G, x ∈ Set.range C)
    {t b : ℕ} (small : 2*(t+1) < G.girth)
    (room : DyadicCover.Room (G.girth/2) 1 (3*2^t*b)) :
    (∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) ∨ DyadicCover.Many G t b := by
  apply or_iff_not_imp_right.mpr
  intro sparse
  exact cubic_large_girth_of_bounded_cover G hd large
    (DyadicCover.bounded_of_sparse hd every small sparse) room

end

section

open SimpleGraph

/-- A bit budget for sharing a path. The constant 14 accounts for the
coefficient 1350 and three powers of two in the frontier estimate. -/
theorem DyadicCover.room_log {n t h : ℕ} (large : 24 ≤ n)
    (budget : t+h+3*Nat.clog 2 n+14 ≤ n) :
    DyadicCover.Room n 1 (3*2^t*2^h) := by
  have le : n ≤ n^3 := by nlinarith [Nat.mul_le_mul_right n (by nlinarith : 1 ≤ n*n)]
  have poly : 1350*n^3 + 16*(n+1) < 2048*n^3 := by omega
  have factor : 0 < 2^(t+h) := by positivity
  unfold DyadicCover.Room
  rw [mul_one,mul_one]
  calc
    _ ≤ (1350*n^3 + 16*(n+1))*2^(t+h) := by
      rw [add_mul]
      apply Nat.add_le_add
      · exact le_of_eq (by rw [pow_add]; ring)
      · exact Nat.le_mul_of_pos_right _ factor
    _ < 2048*n^3*2^(t+h) := Nat.mul_lt_mul_of_pos_right poly factor
    _ ≤ 2048*(2^(Nat.clog 2 n))^3*2^(t+h) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) 3))
    _ = 2^(11+Nat.clog 2 n*3+(t+h)) := by
      rw [pow_add 2 (11+Nat.clog 2 n*3),pow_add 2 11,pow_mul,show (2 : ℕ)^11=2048 by decide]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- Without any transitivity or load assumption, if every vertex lies
on a shortest cycle, a counterexample has more than 2^h distinct shortest
cycles sharing one path of length t+1 for every split of this budget. -/
theorem cubic_dyadic_or_dense_overlap {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3) (large : 48 ≤ G.girth)
    (every : ∀ x, ∃ C : (cycleGraph G.girth).Copy G, x ∈ Set.range C)
    {t h : ℕ} (budget : t+h+3*Nat.clog 2 (G.girth/2)+14 ≤ G.girth/2) :
    (∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) ∨ DyadicCover.Many G t (2^h) :=
  cubic_dyadic_or_many G hd large every (by omega) (DyadicCover.room_log (by omega) budget)

end

end

section
namespace DyadicCover
open Finset SimpleGraph

/-- Bound the union of all shortest cycles meeting a prescribed set,
without assuming that every vertex lies on one. -/
theorem blocked {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hd : ∀ x, G.degree x=3) (large : 48 ≤ G.girth) {b : ℕ}
    (sparse : ¬ Many G 0 b) (U : Finset V) :
    ∃ B : Finset V, B.card ≤ U.card * (1+3*b*G.girth) ∧ U ⊆ B ∧
      ∀ C : (cycleGraph G.girth).Copy G, (∃ i, C i ∈ U) → ∀ j, C j ∈ B := by
  classical
  have small : 2*(0+1) < G.girth := by omega
  let I := {A : Set V // ∃ C : (cycleGraph G.girth).Copy G, Set.range C = A}
  let : Fintype I := Fintype.ofFinite I
  choose f hf using fun i : I => i.property
  let L (x : V) := univ.filter fun i : I => x ∈ Set.range (f i)
  have load (x : V) : (L x).card ≤ 3*b := by
    let A := L x
    obtain ⟨R,cr,reach⟩ := FarCycles.Hit.arms hd 0 x 0 (by omega)
    let Y := R.image Prod.snd
    let B := fun z => univ.filter fun i : I => ∃ p : G.Walk x z, p.IsPath ∧
      p.length = 0+1 ∧ ∀ y ∈ p.support, y ∈ i.val
    have cap (z : V) : (B z).card ≤ b := by
      by_contra! h
      obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (B z).card)
      obtain ⟨p,hp,lp,_⟩ := (mem_filter.mp hi).2
      apply sparse
      refine ⟨x,z,p,(B z).image Subtype.val,hp,lp,?_,?_⟩
      · rwa [card_image_of_injective _ Subtype.val_injective]
      intro D hD
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hD
      obtain ⟨q,hq,lq,ins⟩ := (mem_filter.mp hj).2
      have same : p = q := by
        by_contra ne
        obtain ⟨_,_,_,_,cycle,len⟩ := hp.exists_isCycle_length_le_add_of_ne hq ne
        have := girth_le_length cycle
        omega
      exact ⟨j.property,same.symm ▸ ins⟩
    have sub : A ⊆ Y.biUnion B := by
      intro i hi
      obtain ⟨z,p,hp,lp,inside⟩ := along small (f i) (mem_filter.mp hi).2
      have mem := reach x z Walk.nil p (by simpa using hp) rfl (by simpa using lp)
      refine mem_biUnion.mpr ⟨z,mem_image.mpr ⟨(x,z),mem,rfl⟩,mem_filter.mpr
        ⟨mem_univ _,p,hp,lp,?_⟩⟩
      rw [hf] at inside
      exact inside
    have bound := (card_le_card sub).trans ((FarCycles.Hit.union_bound Y B b (fun z _ => cap z)).trans
      (Nat.mul_le_mul_right _ (card_image_le.trans cr)))
    simpa only [pow_zero,mul_one] using bound
  let support := fun i : I => univ.image (fun j => f i j)
  have sz (i : I) : (support i).card ≤ G.girth := by
    simpa using (card_image_le (s := univ) (f := fun j => f i j))
  let blockedAt (x : V) := insert x ((L x).biUnion support)
  have bound (x : V) : (blockedAt x).card ≤ 1+3*b*G.girth := by
    have a := (FarCycles.Hit.union_bound (L x) support G.girth (fun i _ => sz i)).trans
      (Nat.mul_le_mul_right _ (load x))
    exact (card_insert_le _ _).trans (by omega)
  refine ⟨U.biUnion blockedAt, FarCycles.Hit.union_bound U blockedAt _ (fun x _ => bound x),?_,?_⟩
  · exact fun x hx => mem_biUnion.mpr ⟨x,hx,mem_insert_self _ _⟩
  intro C hit j
  obtain ⟨i,hi⟩ := hit
  let d : I := ⟨Set.range C,C,rfl⟩
  have mem (k : Fin G.girth) : C k ∈ Set.range (f d) := by
    rw [hf]
    exact ⟨k,rfl⟩
  refine mem_biUnion.mpr ⟨C i,hi,mem_insert_of_mem (mem_biUnion.mpr
    ⟨d,mem_filter.mpr ⟨mem_univ _,mem i⟩,?_⟩)⟩
  obtain ⟨k,hk⟩ := mem j
  exact mem_image.mpr ⟨k,mem_univ _,hk⟩

end DyadicCover

end

section
/-
# Reaching shortest cycles across uncovered regions

A clean frontier path need not end on a shortest cycle. Back up r
edges and use the covering-radius hypothesis at that earlier vertex.
Every vertex of this new suffix is within 2r of the old endpoint.
Avoiding a 2r-neighbourhood of the forbidden vertices and of all
shortest cycles through bad exits therefore suffices.
-/
namespace HoleCover
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} {m r b d : ℕ}

def Covered (G : SimpleGraph V) (m r : ℕ) :=
  ∀ x, ∃ y, G.Reachable x y ∧ G.dist x y ≤ r ∧
    ∃ C : (cycleGraph m).Copy G, y ∈ Set.range C

def Blocked (G : SimpleGraph V) (m b : ℕ) :=
  ∀ U : Finset V, ∃ B : Finset V, B.card ≤ U.card * (1+3*b*m) ∧ U ⊆ B ∧
    ∀ C : (cycleGraph m).Copy G, (∃ i, C i ∈ U) → ∀ j, C j ∈ B

section
variable [Fintype V] [DecidableRel G.Adj]

lemma ball (hd : ∀ x, G.degree x=3) (v : V) (R : ℕ) :
    ∃ A : Finset V, A.card ≤ 3*2^R ∧
      ∀ x (p : G.Walk v x), p.length ≤ R → x ∈ A := by
  classical
  induction R with
  | zero =>
    refine ⟨{v},by simp,?_⟩
    intro x p h
    cases p with
    | nil => simp
    | cons => simp at h
  | succ R ih =>
    obtain ⟨A,ha,inside⟩ := ih
    obtain ⟨S,hs,reach⟩ := FarCycles.Hit.arms hd R v 0 (by omega)
    refine ⟨A ∪ S.image Prod.snd,?_,?_⟩
    · apply (card_union_le _ _).trans
      rw [pow_succ]
      have hh : (S.image Prod.snd).card ≤ 3*2^R := card_image_le.trans hs
      omega
    intro x p h
    obtain ⟨q,hq,lq⟩ := (show G.Reachable v x from ⟨p⟩).exists_path_of_dist
    have le : q.length ≤ R+1 := lq.trans_le ((dist_le p).trans h)
    by_cases hi : q.length ≤ R
    · exact mem_union_left _ (inside _ q hi)
    have hit := reach v x Walk.nil q (by simpa using hq) rfl (by simp; omega)
    exact mem_union_right _ (mem_image.mpr ⟨(v,x),hit,rfl⟩)

lemma enlarge (hd : ∀ x, G.degree x=3) (B : Finset V) (R : ℕ) :
    ∃ A : Finset V, A.card ≤ B.card*(3*2^R) ∧
      ∀ x ∉ A, ∀ y ∈ B, ∀ p : G.Walk y x, p.length ≤ R → False := by
  classical
  choose sets size reach using fun v => ball hd v R
  refine ⟨B.biUnion sets,FarCycles.Hit.union_bound _ _ _ (fun v _ => size v),?_⟩
  exact fun x hx y hy p hp => hx (mem_biUnion.mpr ⟨y,hy,reach y x p hp⟩)

end

lemma connector (cov : Covered G m r) (hr : r ≤ d)
    {w x : V} (p : G.Walk w x) (len : p.length=d)
    {F B U : Finset V} (sub : F ⊆ U) (sub' : U ⊆ B)
    (avoid : ∀ z ∈ p.support, z ≠ x → z ∉ F)
    (far : ∀ y ∈ B, ∀ q : G.Walk y x, q.length ≤ 2*r → False)
    (blocked : ∀ C : (cycleGraph m).Copy G, (∃ i, C i ∈ U) → ∀ j, C j ∈ B) :
    ∃ (C : (cycleGraph m).Copy G) (i : Fin m) (q : G.Walk w (C i)),
      q.IsPath ∧ q.length ≤ d ∧ (∀ z ∈ q.support, z ∉ F) ∧
      (∀ z ∈ q.support, z ∈ Set.range C → z=C i) ∧ ∀ j, C j ∉ U := by
  classical
  obtain ⟨y,hy,dist,C,mem⟩ := cov (p.getVert (d-r))
  obtain ⟨q,_,eq⟩ := hy.exists_path_of_dist
  have lq : q.length ≤ r := eq.trans_le dist
  have fresh (z) (hz : z ∈ q.support) : z ∉ B := by
    intro bad
    apply far z bad ((q.takeUntil z hz).reverse.append (p.drop (d-r)))
    rw [Walk.length_append,Walk.length_reverse,Walk.drop_length]
    have := q.length_takeUntil_le_length hz
    omega
  have live (j) : C j ∉ U := by
    intro dead
    obtain ⟨i,hi⟩ := mem
    exact fresh y q.end_mem_support (hi ▸ blocked C ⟨j,dead⟩ i)
  let path := (p.take (d-r)).append q
  have short : path.length ≤ d := by
    unfold path
    rw [Walk.length_append,Walk.take_length,len]
    omega
  have clean (z) (hz : z ∈ path.support) : z ∉ F := by
    by_cases h : z=x
    · subst z
      exact fun hit => far x (sub' (sub hit)) Walk.nil (by simp)
    rcases (Walk.mem_support_append_iff _ _).mp hz with a|a
    · rw [Walk.support_take] at a
      exact avoid z (List.mem_of_mem_take a) h
    · exact fun hit => fresh z a (sub' (sub hit))
  obtain ⟨_,⟨i,rfl⟩,t,ht,lt,st,only⟩ :=
    FarCycles.trim_to (Set.range C) mem path.bypass path.bypass_isPath
  refine ⟨C,i,t,ht,lt.trans (path.length_bypass_le_length.trans short),?_,only,live⟩
  exact fun z hz => clean z (path.support_bypass_subset_support (st hz))

end HoleCover

end

section
/-
# Paying for the uncovered region

Only the old patch, the obstructed exits and the shortest cycles
through them have to be avoided. Enlarging this set by radius 2r
costs at most a factor 3 times two to the power 2r.
-/
namespace HoleCover
open SimpleGraph Finset
variable {V I : Type} {G : SimpleGraph V} {m n r b d h : ℕ}

def Room (n r b : ℕ) := r+2 ≤ n ∧
  350*n^3 * (1+3*b*(2*n+1)) * (3*2^(2*r)) + 16*(n+1) < 2^(n-3)

lemma room_log (hn : 24 ≤ n) (budget : h+2*r+4*Nat.clog 2 n+18 ≤ n) :
    Room n r (2^h) := by
  refine ⟨by omega,?_⟩
  have pos : 0 < 2^h := by positivity
  have more := Nat.mul_le_mul_left (2^h) hn
  have load : 1+3*2^h*(2*n+1) ≤ 8*2^h*n := by nlinarith
  have le : n ≤ n^4 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < n) (show 1 ≤ 4 by decide)
  have rest : 16*(n+1) ≤ 32*n^4*2^(h+2*r) := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^(h+2*r)))
    omega
  calc
    _ ≤ 350*n^3 * (8*2^h*n) * (3*2^(2*r)) + 32*n^4*2^(h+2*r) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ load)) rest
    _ = 8432*n^4*2^(h+2*r) := by rw [pow_add]; ring
    _ ≤ 16384*(2^(Nat.clog 2 n))^4*2^(h+2*r) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) n) _))
    _ = 2^(14+Nat.clog 2 n*4+(h+2*r)) := by
      rw [pow_add 2 (14+Nat.clog 2 n*4),pow_add 2 14,pow_mul,show (2:ℕ)^14=16384 by decide]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

variable [Fintype V] [DecidableRel G.Adj]

lemma available (hd : ∀ x, G.degree x=3) (cov : Covered G m r)
    (dead : Blocked G m b) (room : Room n r b) (hm : m ≤ 2*n+1)
    (hn : 23 ≤ n) (hdn : d+1 ≤ n) (hnd : n ≤ d+2)
    (F U : Finset V) (small : F.card ≤ 50*n*n) (sub : F ⊆ U)
    (cap : U.card ≤ F.card*(1+6*(d+2))) {w : V}
    [Fintype I] (rem : 2^(n-3) ≤ Fintype.card I+16*(n+1))
    (a : I → V) (inj : Function.Injective a)
    (paths : ∀ i, ∃ p : G.Walk w (a i), p.length=d ∧ ∀ z ∈ p.support, z ≠ a i → z ∉ F) :
    ∃ (C : (cycleGraph m).Copy G) (i : Fin m) (q : G.Walk w (C i)),
      q.IsPath ∧ q.length ≤ d ∧ (∀ z ∈ q.support, z ∉ F) ∧
      (∀ z ∈ q.support, z ∈ Set.range C → z=C i) ∧ ∀ j, C j ∉ U := by
  classical
  obtain ⟨B,smallB,sub',bad⟩ := dead U
  obtain ⟨A,smallA,out⟩ := enlarge hd B (2*r)
  have cu : U.card ≤ 350*n^3 := by
    exact (cap.trans (Nat.mul_le_mul small (by omega : 1+6*(d+2) ≤ 7*n))).trans_eq (by ring)
  have cb : B.card ≤ 350*n^3 * (1+3*b*(2*n+1)) :=
    smallB.trans (Nat.mul_le_mul cu (Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) _))
  obtain ⟨hr,lim⟩ := room
  have fewer : A.card < Fintype.card I := by
    have bound := smallA.trans (Nat.mul_le_mul_right _ cb)
    omega
  obtain ⟨i,hi⟩ : ∃ i, a i ∉ A := by
    by_contra! full
    let send : I → ↥A := fun i => ⟨a i,full i⟩
    have one : Function.Injective send := fun _ _ e => inj (congrArg Subtype.val e)
    have le := Fintype.card_le_of_injective send one
    rw [Fintype.card_coe] at le
    omega
  obtain ⟨p,hp,clean⟩ := paths i
  exact connector cov (by omega : r ≤ d) p hp sub sub' clean (out _ hi) bad

end HoleCover

end

section
/-
# Replacing the last part of a clean path

The star construction and the first-contact bounds are those of the
Janus nonuniform shortest-cycle proof. The new selection lemma uses
only the metric radius bound and the obstruction estimate.
-/

namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {n d : ℕ} {u w : V}
variable [Fintype V] [DecidableRel G.Adj] [NeZero n]
theorem hole_step (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    {r b : ℕ} (cov : HoleCover.Covered G (2*n) r)
    (dead : HoleCover.Blocked G (2*n) b) (room : HoleCover.Room n r b)
    (big : 23 ≤ n) (eq : d+2=n) (edge : G.Adj u w) (F : Finset V)
    (small : F.card ≤ 50*n*n)
    (safe : Clear G d u w F) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 2) :
    ∃ (D : (cycleGraph (2*n)).Copy G) (i j : Port n) (q : G.Walk w (D i)),
      q.IsPath ∧ q.length ≤ d+1 ∧ (∀ z ∈ q.support, z ∉ F) ∧
      (∀ z ∈ q.support, z ∈ Set.range D → z = D i) ∧
      (∀ k, D k ∉ F) ∧ i ≠ j ∧ distance i j = t ∧ ∀ a ∉ Set.range D, Fresh G d (D j) a F := by
  classical
  obtain ⟨E,ce,⟨T⟩⟩ := stars g hd edge (by omega : 2 ≤ d+1) (by omega)
  obtain ⟨X,cx,free⟩ := clean T safe
  obtain ⟨R,cr,reach⟩ := FarCycles.hit_count G hd d F
  obtain ⟨U,cu,sub,ready⟩ := FarCycles.scarce F R d (by omega) cr
  have rem : 2^(n-3) ≤ Fintype.card X+16*(n+1) := by
    rw [Fintype.card_coe]
    rw [Fintype.card_coe,ce,Nat.add_sub_cancel,
      show 2^d=2^(d-1)*2 by rw [← pow_succ,show d-1+1=d by omega]] at cx
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n-3 ≤ d-1)
    omega
  let a := fun i : X => T.point i.val none
  have inj : Function.Injective a := by
    intro i j h
    have he : (i.val,(none : Option Bool))=(j.val,none) := T.inject h
    exact Subtype.ext (Prod.mk.inj he).1
  have paths (i : X) : ∃ p : G.Walk w (a i), p.length=d ∧
      ∀ z ∈ p.support, z ≠ a i → z ∉ F := by
    refine ⟨T.walk _ _,?_,free _ i.property _⟩
    simp [T.length]
  obtain ⟨D,k,p,hp,lp,avoid,touch,live⟩ :=
    HoleCover.available hd cov dead room (by omega) big (by omega) (by omega)
      F U small sub cu rem a inj paths
  obtain ⟨ne,dt⟩ := shift k t lo (by omega)
  refine ⟨D,k,k+(t : Port n),p,hp,by omega,avoid,touch,fun i hi => live i (sub hi),ne,dt,?_⟩
  intro v _
  obtain ⟨Z,zc,ok⟩ := ready _ (live (k+(t : Port n)))
  refine ⟨Z,zc,?_⟩
  rintro z q e hq lq ⟨v,hv,hF⟩
  exact ok z (reach _ _ (Walk.cons e q) hq (by rw [Walk.length_cons,lq])
    ⟨v,List.mem_cons_of_mem _ hv,hF⟩)

end FarCycles.Star

namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {n d : ℕ} {u w : V}
variable [Fintype V] [DecidableRel G.Adj] [NeZero n]
omit [NeZero n] in
theorem hole_step (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    {r b : ℕ} (cov : HoleCover.Covered G (2*n+1) r)
    (dead : HoleCover.Blocked G (2*n+1) b) (room : HoleCover.Room n r b)
    (big : 23 ≤ n) (eq : d+1=n) (edge : G.Adj u w) (F : Finset V)
    (small : F.card ≤ 50*n*n)
    (safe : Clear G d u w F) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 2) :
    ∃ (D : (cycleGraph (2*n+1)).Copy G) (i j : Port n) (q : G.Walk w (D i)),
      q.IsPath ∧ q.length ≤ d+1 ∧ (∀ z ∈ q.support, z ∉ F) ∧
      (∀ z ∈ q.support, z ∈ Set.range D → z = D i) ∧
      (∀ k, D k ∉ F) ∧ i ≠ j ∧ distance i j = t ∧ ∀ a ∉ Set.range D, Fresh G d (D j) a F := by
  classical
  obtain ⟨E,ce,⟨T⟩⟩ := stars g hd edge (by omega : 2 ≤ d+1) (by omega)
  obtain ⟨X,cx,free⟩ := clean T safe
  obtain ⟨R,cr,reach⟩ := FarCycles.hit_count G hd d F
  obtain ⟨U,cu,sub,ready⟩ := FarCycles.scarce F R d (by omega) cr
  have rem : 2^(n-3) ≤ Fintype.card X+16*(n+1) := by
    rw [Fintype.card_coe]
    rw [Fintype.card_coe,ce,Nat.add_sub_cancel,
      show 2^d=2^(d-1)*2 by rw [← pow_succ,show d-1+1=d by omega]] at cx
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n-3 ≤ d-1)
    omega
  let a := fun i : X => T.point i.val none
  have inj : Function.Injective a := by
    intro i j h
    have he : (i.val,(none : Option Bool))=(j.val,none) := T.inject h
    exact Subtype.ext (Prod.mk.inj he).1
  have paths (i : X) : ∃ p : G.Walk w (a i), p.length=d ∧
      ∀ z ∈ p.support, z ≠ a i → z ∉ F := by
    refine ⟨T.walk _ _,?_,free _ i.property _⟩
    simp [T.length]
  obtain ⟨D,k,p,hp,lp,avoid,touch,live⟩ :=
    HoleCover.available hd cov dead room (by omega) big (by omega) (by omega)
      F U small sub cu rem a inj paths
  obtain ⟨ne,dt⟩ := shift k t lo (by omega)
  refine ⟨D,k,k+(t : Port n),p,hp,by omega,avoid,touch,fun i hi => live i (sub hi),ne,dt,?_⟩
  intro v _
  obtain ⟨Z,zc,ok⟩ := ready _ (live (k+(t : Port n)))
  refine ⟨Z,zc,?_⟩
  rintro z q e hq lq ⟨v,hv,hF⟩
  exact ok z (reach _ _ (Walk.cons e q) hq (by rw [Walk.length_cons,lq])
    ⟨v,List.mem_cons_of_mem _ hv,hF⟩)

end OddFarCycles.Star

end

section
/-
# Building blocks with the new entry rule

These geometric gluing lemmas specialize the Janus nonuniform proof to
the new metric selection argument. They use the same short and long
routes and the same protection near an exit.
-/

namespace FarCycles
open SimpleGraph SignedFactor
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {n d : ℕ}
variable [Fintype V] [DecidableRel G.Adj] [NeZero n]
theorem hole_sector (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    {r b : ℕ} (cov : HoleCover.Covered G (2*n) r)
    (dead : HoleCover.Blocked G (2*n) b) (room : HoleCover.Room n r b)
    (big : 23 ≤ n) (eq : d+2=n)
    {u w : V} (e : G.Adj u w) (F : Finset V) (small : F.card ≤ 50*n*n)
    (safe : Clear G d u w F) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 2) :
    ∃ (S : Sector G n d t w) (a : V), G.Adj S.stop a ∧ Disjoint S.area F ∧
      ∀ T : Finset V, (∀ z ∈ T, z ∈ S.area ∨ z ∈ F) → Clear G d S.stop a T := by
  classical
  obtain ⟨D,i,j,q,hq,lq,avoid,touch,free,ne,dt,far⟩ :=
    Star.hole_step g hd cov dead room big eq e F small safe t lo hi
  obtain ⟨a,ea,ha⟩ := exterior g (by omega) hd D j
  let A := Finset.univ.image D ∪ q.support.toFinset
  have mem (z : V) : z ∈ A ↔ z ∈ Set.range D ∨ z ∈ q.support := by
    simp [A,Set.mem_range]
  have size : A.card ≤ 3*n := by
    have hc := Finset.card_image_le (s := (Finset.univ : Finset (Fin (2*n)))) (f := D)
    rw [Finset.card_univ,Fintype.card_fin] at hc
    have hp := List.toFinset_card_le (l := q.support)
    rw [Walk.length_support] at hp
    exact (Finset.card_union_le _ _).trans (by omega)
  have forward (z : V) (hz : z ∈ A) : Near G A w z (2*n) := by
    rcases (mem z).mp hz with ⟨k,rfl⟩|v
    · obtain ⟨p,_,lp,hp⟩ := arc_shortest D i k
      refine ⟨q.append p,by rw [Walk.length_append]; have := distance_bound i k; omega,?_⟩
      intro x hx
      exact (mem x).mpr (((Walk.mem_support_append_iff q p).mp hx).symm.imp (hp x) id)
    · exact ⟨q.takeUntil z v,(q.length_takeUntil_le_length v).trans (by omega),
        fun x hx => (mem x).mpr (Or.inr (q.support_takeUntil_subset_support v hx))⟩
  have back (z : V) (hz : z ∈ A) : Near G A z (D j) (2*n) := by
    obtain ⟨p,_,lp,_,ins⟩ := returns D ne.symm (dt.le.trans hi) q hq lq touch z ((mem z).mp hz)
    refine ⟨p.reverse,by rw [Walk.length_reverse]; omega,?_⟩
    exact fun x hx => (mem x).mpr (ins x (by simpa using hx))
  let S : Sector G n d t w :=
    ⟨A,D j,size,(mem w).mpr (Or.inr q.start_mem_support),
      (mem _).mpr (Or.inl ⟨j,rfl⟩),forward,back,q.length+t+1,by omega,by omega,
      variations D ne q hq touch A (fun z => (mem z).mpr) t dt⟩
  refine ⟨S,a,ea,Finset.disjoint_left.mpr ?_,?_⟩
  · intro z hz f
    rcases (mem z).mp hz with ⟨k,rfl⟩|v
    · exact free k f
    · exact avoid z v f
  · intro T sub
    exact protection g hd eq D ne.symm (dt.le.trans hi) q hq lq touch ha (far a ha)
      A (by omega) (fun z => (mem z).mpr) T
      (fun z hz => (sub z hz).imp (mem z).mp id)

theorem hole_supply (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    {r b : ℕ} (cov : HoleCover.Covered G (2*n) r)
    (dead : HoleCover.Blocked G (2*n) b) (room : HoleCover.Room n r b)
    (big : 23 ≤ n) (eq : d+2=n) (cap : ℕ)
    (bound : cap ≤ 49) : Rich G n d cap := by
  classical
  intro u w e F small safe
  have lim (f : ℕ) (h : f ≤ cap*n*n + 3*n+2) : f ≤ 50*n*n := by
    have le := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n bound)
    nlinarith
  obtain ⟨S,a,h,hs,next⟩ := hole_sector g hd cov dead room big eq e F (lim _ (by omega)) safe 2 (by decide) le_rfl
  have sz := S.size
  have sz2 : (S.area ∪ F).card ≤ cap*n*n+3*n :=
    (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨T,b,hb,hb',ready⟩ := hole_sector g hd cov dead room big eq h (S.area ∪ F) (lim _ (by omega))
    (next _ (fun _ => Finset.mem_union.mp)) 1 le_rfl (by decide)
  obtain ⟨sep,tf⟩ := Finset.disjoint_union_right.mp hb'
  let A := S.area ∪ T.area
  have size : A.card ≤ 6*n := (Finset.card_union_le _ _).trans (by have := T.size; omega)
  have enter : w ∈ A := Finset.mem_union_left _ S.enters
  have leave : T.stop ∈ A := Finset.mem_union_right _ T.leaves
  have fromA (v : V) (hv : v ∈ A) : Near G A w v (5*n) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (S.fromStart v s).weaken Finset.subset_union_left (by omega)
    · exact (S.fromStart _ S.leaves).cross (T.fromStart _ t) h (by omega)
  have toA (v : V) (hv : v ∈ A) : Near G A v T.stop (5*n) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (S.toStop _ s).cross (T.toStop _ T.enters) h (by omega)
    · exact (T.toStop v t).weaken Finset.subset_union_right (by omega)
  have routes (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
      Route G A w T.stop (S.base+T.base+2*((n-2)*x+(n-1)*y)) := by
    have r := (S.vary x hx).join (T.vary y hy) h sep.symm
    rw [show S.base+T.base+2*((n-2)*x+(n-1)*y) =
      S.base+2*((n-2)*x)+(T.base+2*((n-1)*y)) by ring]
    exact r
  let B : Block G n := ⟨A,w,T.stop,size,enter,leave,fromA,toA,S.base+T.base,
    by have := S.pos; omega,by have := S.short; have := T.short; omega,routes⟩
  refine ⟨B,b,rfl,hb,Finset.disjoint_union_left.mpr ⟨hs,tf⟩,?_⟩
  intro U sub
  apply ready
  intro z hz
  rcases sub z hz with ha|hf
  · exact (Finset.mem_union.mp ha).elim (fun s => Or.inr (Finset.mem_union_left _ s)) Or.inl
  · exact Or.inr (Finset.mem_union_right _ hf)

end FarCycles

namespace OddFarCycles
open SimpleGraph OddSignedFactor
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {n d : ℕ}
variable [Fintype V] [DecidableRel G.Adj] [NeZero n]
theorem hole_sector (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    {r b : ℕ} (cov : HoleCover.Covered G (2*n+1) r)
    (dead : HoleCover.Blocked G (2*n+1) b) (room : HoleCover.Room n r b)
    (big : 23 ≤ n) (eq : d+1=n)
    {u w : V} (e : G.Adj u w) (F : Finset V) (small : F.card ≤ 50*n*n)
    (safe : Clear G d u w F) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 2) :
    ∃ (S : Sector G n d t w) (a : V), G.Adj S.stop a ∧ Disjoint S.area F ∧
      ∀ T : Finset V, (∀ z ∈ T, z ∈ S.area ∨ z ∈ F) → Clear G d S.stop a T := by
  classical
  obtain ⟨D,i,j,q,hq,lq,avoid,touch,free,ne,dt,far⟩ :=
    Star.hole_step g hd cov dead room big eq e F small safe t lo hi
  obtain ⟨a,ea,ha⟩ := exterior g (by omega) hd D j
  let A := Finset.univ.image D ∪ q.support.toFinset
  have mem (z : V) : z ∈ A ↔ z ∈ Set.range D ∨ z ∈ q.support := by
    simp [A,Set.mem_range]
  have size : A.card ≤ 3*n+2 := by
    have hc := Finset.card_image_le (s := (Finset.univ : Finset (Fin (2*n+1)))) (f := D)
    rw [Finset.card_univ,Fintype.card_fin] at hc
    have hp := List.toFinset_card_le (l := q.support)
    rw [Walk.length_support] at hp
    exact (Finset.card_union_le _ _).trans (by omega)
  have forward (z : V) (hz : z ∈ A) : Near G A w z (2*n) := by
    rcases (mem z).mp hz with ⟨k,rfl⟩|v
    · obtain ⟨p,_,lp,hp⟩ := arc_shortest D i k
      refine ⟨q.append p,by rw [Walk.length_append]; have := distance_bound i k; omega,?_⟩
      intro x hx
      exact (mem x).mpr (((Walk.mem_support_append_iff q p).mp hx).symm.imp (hp x) id)
    · exact ⟨q.takeUntil z v,(q.length_takeUntil_le_length v).trans (by omega),
        fun x hx => (mem x).mpr (Or.inr (q.support_takeUntil_subset_support v hx))⟩
  have back (z : V) (hz : z ∈ A) : Near G A z (D j) (2*n) := by
    obtain ⟨p,_,lp,_,ins⟩ := returns D ne.symm (dt.le.trans hi) q hq lq touch z ((mem z).mp hz)
    refine ⟨p.reverse,by rw [Walk.length_reverse]; omega,?_⟩
    exact fun x hx => (mem x).mpr (ins x (by simpa using hx))
  let S : Sector G n d t w :=
    ⟨A,D j,size,(mem w).mpr (Or.inr q.start_mem_support),
      (mem _).mpr (Or.inl ⟨j,rfl⟩),forward,back,q.length+t+1,by omega,by omega,
      variations D ne q hq touch A (fun z => (mem z).mpr) t dt⟩
  refine ⟨S,a,ea,Finset.disjoint_left.mpr ?_,?_⟩
  · intro z hz f
    rcases (mem z).mp hz with ⟨k,rfl⟩|v
    · exact free k f
    · exact avoid z v f
  · intro T sub
    exact protection g hd eq D ne.symm (dt.le.trans hi) q hq lq touch ha (far a ha)
      A (by omega) (fun z => (mem z).mpr) T
      (fun z hz => (sub z hz).imp (mem z).mp id)

theorem hole_supply (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    {r b : ℕ} (cov : HoleCover.Covered G (2*n+1) r)
    (dead : HoleCover.Blocked G (2*n+1) b) (room : HoleCover.Room n r b)
    (big : 23 ≤ n) (eq : d+1=n) (cap : ℕ)
    (bound : cap ≤ 49) : Rich G n d cap := by
  classical
  intro u w e F small safe
  have lim (f : ℕ) (h : f ≤ cap*n*n + 3*n+2) : f ≤ 50*n*n := by
    have le := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n bound)
    nlinarith
  obtain ⟨S,a,h,hs,next⟩ := hole_sector g hd cov dead room big eq e F (lim _ (by omega)) safe 2 (by decide) le_rfl
  have sz := S.size
  have sz2 : (S.area ∪ F).card ≤ cap*n*n+3*n+2 :=
    (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨T,b,hb,hb',ready⟩ := hole_sector g hd cov dead room big eq h (S.area ∪ F) (lim _ (by omega))
    (next _ (fun _ => Finset.mem_union.mp)) 1 le_rfl (by decide)
  obtain ⟨sep,tf⟩ := Finset.disjoint_union_right.mp hb'
  let A := S.area ∪ T.area
  have size : A.card ≤ 6*n+4 := (Finset.card_union_le _ _).trans (by have := T.size; omega)
  have enter : w ∈ A := Finset.mem_union_left _ S.enters
  have leave : T.stop ∈ A := Finset.mem_union_right _ T.leaves
  have fromA (v : V) (hv : v ∈ A) : Near G A w v (5*n) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (S.fromStart v s).weaken Finset.subset_union_left (by omega)
    · exact (S.fromStart _ S.leaves).cross (T.fromStart _ t) h (by omega)
  have toA (v : V) (hv : v ∈ A) : Near G A v T.stop (5*n) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (S.toStop _ s).cross (T.toStop _ T.enters) h (by omega)
    · exact (T.toStop v t).weaken Finset.subset_union_right (by omega)
  have routes (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
      Route G A w T.stop (S.base+T.base+((2*n-3)*x+(2*n-1)*y)) := by
    have r := (S.vary x hx).join (T.vary y hy) h sep.symm
    rw [show S.base+T.base+((2*n-3)*x+(2*n-1)*y) =
      S.base+(2*n-3)*x+(T.base+(2*n-1)*y) by ring]
    exact r
  let B : Block G n := ⟨A,w,T.stop,size,enter,leave,fromA,toA,S.base+T.base,
    by have := S.pos; omega,by have := S.short; have := T.short; omega,routes⟩
  refine ⟨B,b,rfl,hb,Finset.disjoint_union_left.mpr ⟨hs,tf⟩,?_⟩
  intro U sub
  apply ready
  intro z hz
  rcases sub z hz with ha|hf
  · exact (Finset.mem_union.mp ha).elim (fun s => Or.inr (Finset.mem_union_left _ s)) Or.inl
  · exact Or.inr (Finset.mem_union_right _ hf)

end OddFarCycles

end

section
namespace FarCycles
open SimpleGraph
theorem near_high {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 3) {r b : ℕ}
    (cov : HoleCover.Covered G G.girth r) (dead : HoleCover.Blocked G G.girth b)
    (room : HoleCover.Room (G.girth/2) r b)
    (large : 48 ≤ G.girth) (even : Even G.girth) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  have cyclic : ¬ G.IsAcyclic := by
    intro h
    rw [girth_eq_zero.mpr h] at large
    omega
  obtain ⟨v,p,hp,he⟩ := exists_girth_eq_length.mpr cyclic
  obtain ⟨n,hn⟩ := even_iff_two_dvd.mp even
  let : NeZero n := ⟨by omega⟩
  have g : LongGirth G n := by
    intro z q hq
    rw [← hn]
    exact girth_le_length hq
  obtain ⟨C⟩ : cycleGraph (2*n) ⊑ G :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨v,p,hp,he.symm.trans hn⟩
  let d := n-2
  rw [hn] at cov dead room
  rw [show 2*n/2=n by omega] at room
  have make := hole_supply g hd cov dead room (d := d) (by omega) (by dsimp [d]; omega)
    (reachCap n) (by unfold reachCap; split <;> decide)
  exact without_coloring (by omega) (show d+2=n by dsimp [d]; omega) make (C.toHom.map_rel (SignedFactor.next_port 0))

end FarCycles

namespace OddFarCycles
open SimpleGraph
theorem near_high {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 3) {r b : ℕ}
    (cov : HoleCover.Covered G G.girth r) (dead : HoleCover.Blocked G G.girth b)
    (room : HoleCover.Room (G.girth/2) r b)
    (large : 49 ≤ G.girth) (odd : Odd G.girth) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  have cyclic : ¬ G.IsAcyclic := by
    intro h
    rw [girth_eq_zero.mpr h] at large
    omega
  obtain ⟨v,p,hp,he⟩ := exists_girth_eq_length.mpr cyclic
  obtain ⟨n,hn⟩ := odd
  let : NeZero n := ⟨by omega⟩
  have g : LongGirth G n := by
    intro z q hq
    rw [← hn]
    exact girth_le_length hq
  obtain ⟨C⟩ : cycleGraph (2*n+1) ⊑ G :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨v,p,hp,he.symm.trans hn⟩
  let d := n-1
  rw [hn] at cov dead room
  rw [show (2*n+1)/2=n by omega] at room
  have make := hole_supply g hd cov dead room (d := d) (by omega) (by dsimp [d]; omega)
    44 (by decide)
  exact dyadic (by omega) make (C.toHom.map_rel (OddSignedFactor.next_port 0))

end OddFarCycles

open SimpleGraph in
/-- A finite cubic graph whose shortest cycles come within r steps of
every vertex contains a dyadic cycle or has a large family of distinct
shortest-cycle supports through a common edge. -/
theorem cubic_dyadic_or_dense_near {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3) (large : 48 ≤ G.girth)
    {r h : ℕ}
    (covered : ∀ x, ∃ y, G.Reachable x y ∧ G.dist x y ≤ r ∧
      ∃ C : (cycleGraph G.girth).Copy G, y ∈ Set.range C)
    (budget : h+2*r+4*Nat.clog 2 (G.girth/2)+18 ≤ G.girth/2) :
    (∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) ∨ DyadicCover.Many G 0 (2^h) := by
  apply or_iff_not_imp_right.mpr
  intro sparse
  have dead : HoleCover.Blocked G G.girth (2^h) := DyadicCover.blocked hd large sparse
  have room := HoleCover.room_log (by omega) budget
  rcases Nat.even_or_odd G.girth with even|odd
  · exact FarCycles.near_high G hd covered dead room large even
  · have := Nat.odd_iff.mp odd
    exact OddFarCycles.near_high G hd covered dead room (by omega) odd

end

section
/- # Prescribed rectangles from binary prefixes on opposing diagonals

Take records with two binary labels, separated by any complementary
prefix depths adding to n. Assume more than 2^(n−d) records and
200d + 600 ≤ n. At a box missing one of the four child combinations,
assign two directional weights averaging one on each separate bit.
Their product on any observed child is at least (6/5)^2. Summing
in each direction and applying the arithmetic-geometric mean
inequality bounds the total number of failed tests on a whole
anti-diagonal of depth pairs by (4d+5) times the number of records.

Only three neighbouring anti-diagonals are needed to schedule one
dyadic length. One choice of depths preserves half the records.
Common suffixes and a complete four-by-four bipartite subgraph on
the remaining prefixes yield all required combinations of child bits.
-/

section

namespace DensePairs

abbrev Word := ℕ → Bool

def Agree (d : ℕ) (x y : Word) : Prop := ∀ i < d, x i = y i

theorem Agree.refl (d : ℕ) (x : Word) : Agree d x x := fun _ _ => rfl

theorem Agree.symm {d : ℕ} {x y : Word} (h : Agree d x y) :
    Agree d y x := fun i hi => (h i hi).symm

theorem Agree.trans {d : ℕ} {x y z : Word} (h : Agree d x y) (k : Agree d y z) :
    Agree d x z := fun i hi => (h i hi).trans (k i hi)

theorem Agree.mono {d b : ℕ} {x y : Word} (h : Agree d x y) (le : b ≤ d) :
    Agree b x y := fun i hi => h i (hi.trans_le le)

/-- Each row and each column prescribes a common prefix. Each entry
admits all four pairs of next bits. Distinct row or column prefixes
already differ at depth n/32, ensuring disjoint paths in the two trees. -/
structure Pattern {E : Type} (l r : E → Word) (n k T : ℕ) where
  rows : Fin k → ℕ
  cols : Fin k → ℕ
  total : (∑ i, rows i) + (∑ j, cols j) = T
  row_depth : ∀ i, n/32 ≤ rows i ∧ rows i + 1 < n
  col_depth : ∀ j, n/32 ≤ cols j ∧ cols j + 1 < n
  w : Fin k → Fin k → Bool → Bool → E
  row : ∀ i j j' a b a' b', Agree (rows i) (l (w i j a b)) (l (w i j' a' b'))
  col : ∀ j i i' a b a' b', Agree (cols j) (r (w i j a b)) (r (w i' j a' b'))
  row_bit : ∀ i j a b, l (w i j a b) (rows i) = a
  col_bit : ∀ i j a b, r (w i j a b) (cols j) = b
  row_diff : ∀ i i' j j' a b a' b', i ≠ i' →
    ¬ Agree (n/32) (l (w i j a b)) (l (w i' j' a' b'))
  col_diff : ∀ j j' i i' a b a' b', j ≠ j' →
    ¬ Agree (n/32) (r (w i j a b)) (r (w i' j' a' b'))

end DensePairs
end

section

namespace DensePairs
open Finset
open scoped Classical

abbrev Bits (d : ℕ) := Fin d → Bool

def chunk (u d : ℕ) (x : Word) : Bits d := fun i => x (u+i.val)

theorem card_bits (d : ℕ) : Fintype.card (Bits d) = 2^d := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

theorem initial {i : ℕ} {x y : Word} (h : chunk 0 i x = chunk 0 i y) :
    Agree i x y := by
  intro d hd
  simpa only [chunk,zero_add] using congrFun h ⟨d,hd⟩

theorem Agree.append {i j : ℕ} {x y : Word} (h : Agree i x y)
    (e : chunk i (j-i) x = chunk i (j-i) y) : Agree j x y := by
  intro d hd
  by_cases lt : d < i
  · exact h _ lt
  have he : x (i+(d-i))=y (i+(d-i)) := congrFun e ⟨d-i,by omega⟩
  rwa [Nat.add_sub_of_le (by omega : i ≤ d)] at he

theorem Agree.step {i : ℕ} {x y : Word} (h : Agree i x y) (e : x i=y i) :
    Agree (i+1) x y := by
  intro d hd
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hd) with rfl|lt
  · exact e
  · exact h d lt

variable {E : Type} {l r : E → Word} {n i j m : ℕ}

def Separated (l r : E → Word) (n : ℕ) : Prop :=
  ∀ e f i j, i<n → j<n → i+j=n → Agree i (l e) (l f) → Agree j (r e) (r f) → e=f

def Box (l r : E → Word) (i j : ℕ) (S : Finset E) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, Agree i (l e) (l f) ∧ Agree j (r e) (r f)

/-- Extend the prefixes to complementary depths to encode each record. -/
theorem capacity (sep : Separated l r n) (hn : 2 ≤ n) (hi : i ≤ n/2) (hj : j ≤ n/2)
    {S : Finset E} (box : Box l r i j S) : S.card ≤ 2^(n-i-j) := by
  let p := n/2
  let q := n-p
  let f : S → (Bits (p-i) × Bits (q-j)) :=
    fun e => (chunk i (p-i) (l e.val),chunk j (q-j) (r e.val))
  have inj : Function.Injective f := by
    intro e e' eq
    obtain ⟨h1,h2⟩ := box _ e.property _ e'.property
    apply Subtype.ext
    apply sep _ _ p q (by unfold p; omega) (by unfold q p; omega) (by unfold q p; omega)
    · exact h1.append (congrArg Prod.fst eq)
    · exact h2.append (congrArg Prod.snd eq)
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_prod,card_bits,card_bits,← pow_add,
    show p-i+(q-j)=n-i-j by unfold q p; omega] at bound
  exact bound

/-- The two next bits can be prescribed independently within this record's box. -/
def Full (l r : E → Word) (i j : ℕ) (e : E) : Prop :=
  ∀ a b : Bool, ∃ f, Agree i (l e) (l f) ∧ Agree j (r e) (r f) ∧
    l f i = a ∧ r f j = b

theorem Agree.chunk_eq {d : ℕ} {x y : Word} (h : Agree d x y) :
    chunk 0 d x = chunk 0 d y := by
  funext i
  simpa only [chunk,zero_add] using h i.val i.isLt

theorem Separated.symm (sep : Separated l r n) : Separated r l n :=
  fun e f i j hi hj he hr hl => sep e f j i hj hi ((add_comm j i).trans he) hl hr

/-- In every non-full prefix box choose one absent combination. -/
theorem missing (l r : E → Word) (i j : ℕ) :
    ∃ H : E → Option (Bool × Bool),
      (∀ e f, Agree i (l e) (l f) → Agree j (r e) (r f) → H e = H f) ∧
      (∀ e, H e = none ↔ Full l r i j e) ∧
      ∀ e, H e ≠ some (l e i,r e j) := by
  let key := fun e => (chunk 0 i (l e),chunk 0 j (r e))
  let bit := fun e => (l e i,r e j)
  let U := fun p => {b | ∃ e, key e = p ∧ bit e = b}
  have ex (p : Bits i × Bits j) : ∃ h : Option (Bool × Bool),
      (h=none ↔ ∀ b, b ∈ U p) ∧ ∀ e, key e = p → h ≠ some (bit e) := by
    by_cases full : ∀ b, b ∈ U p
    · exact ⟨none,iff_of_true rfl full,fun _ _ => by simp⟩
    obtain ⟨b,hb⟩ := not_forall.mp full
    exact ⟨some b,iff_of_false (by simp) full,fun e h eq => hb ⟨e,h,(Option.some.inj eq).symm⟩⟩
  choose f hf ne using ex
  refine ⟨fun e => f (key e),?_,?_,fun e => ne _ e rfl⟩
  · intro e t hl hr
    exact congrArg f (Prod.ext hl.chunk_eq hr.chunk_eq)
  · intro e
    rw [hf]
    constructor
    · intro h a b
      obtain ⟨t,k,bits⟩ := h (a,b)
      exact ⟨t,initial (congrArg Prod.fst k.symm),initial (congrArg Prod.snd k.symm),
        (Prod.mk.inj bits).1,(Prod.mk.inj bits).2⟩
    · rintro h ⟨a,b⟩
      obtain ⟨t,hl,hr,h1,h2⟩ := h a b
      exact ⟨t,Prod.ext hl.chunk_eq.symm hr.chunk_eq.symm,Prod.ext h1 h2⟩

/-- A weight on one next bit has average one when the other word's
prefix, including the other next bit, is held fixed. -/
def Fair (l r : E → Word) (i j : ℕ) (w : E → ℚ) : Prop :=
  (∀ e, 0 ≤ w e) ∧ ∀ e, ∃ q : Bool → ℚ, (∀ a, 0 ≤ q a) ∧ q true+q false=2 ∧
    ∀ f, Agree i (l e) (l f) → Agree j (r e) (r f) → w f = q (l f i)

/-- Directional weights for an absent pair of bits. -/
def factor (h : Option (Bool × Bool)) (a b : Bool) : ℚ :=
  match h with
  | none => 1
  | some (x,y) => if a=x then (if b=y then 0 else 4/5) else (if b=y then 2 else 6/5)

theorem factor_pos (h : Option (Bool × Bool)) (a b : Bool) : 0 ≤ factor h a b := by
  rcases h with _|⟨x,y⟩
  · simp [factor]
  · simp only [factor]; split_ifs <;> norm_num

theorem factor_sum (h : Option (Bool × Bool)) (b : Bool) :
    factor h true b + factor h false b = 2 := by
  rcases h with _|⟨x,y⟩
  · norm_num [factor]
  · cases x <;> cases y <;> cases b <;> norm_num [factor]

theorem factor_gain (h : Option (Bool × Bool)) (a b : Bool) (ne : h ≠ some (a,b)) :
    ((6/5 : ℚ)^(if h=none then 0 else 1 : ℕ))^2 ≤
      factor h a b * factor (h.map Prod.swap) b a := by
  rcases h with _|⟨x,y⟩
  · norm_num [factor]
  · rw [if_neg (by simp : some (x,y) ≠ none)]
    cases x <;> cases y <;> cases a <;> cases b <;> first | contradiction | norm_num [factor]

theorem fair_factor {H : E → Option (Bool × Bool)} {b : ℕ} (small : j < b)
    (same : ∀ e f, Agree i (l e) (l f) → Agree j (r e) (r f) → H e = H f) :
    Fair l r i b (fun e => factor (H e) (l e i) (r e j)) := by
  refine ⟨fun _ => factor_pos _ _ _,?_⟩
  intro e
  refine ⟨fun a => factor (H e) a (r e j),fun _ => factor_pos _ _ _,factor_sum _ _,?_⟩
  intro f hl hr
  rw [same _ _ hl (hr.mono small.le),hr _ small]

theorem factors (l r : E → Word) {i j b : ℕ} (hi : i < b) (hj : j < b) :
    ∃ w z : E → ℚ, Fair l r i b w ∧ Fair r l j b z ∧
      ∀ e, ((6/5 : ℚ)^(if Full l r i j e then 0 else 1 : ℕ))^2 ≤ w e*z e := by
  obtain ⟨H,same,miss,ne⟩ := missing l r i j
  have rev (e f : E) (hr : Agree j (r e) (r f)) (hl : Agree i (l e) (l f)) :
      (H e).map Prod.swap = (H f).map Prod.swap := by rw [same e f hl hr]
  refine ⟨_,_,fair_factor hj same,fair_factor hi rev,?_⟩
  intro e
  have gain := factor_gain _ _ _ (ne e)
  by_cases h : Full l r i j e
  · rw [if_pos h]
    rwa [if_pos ((miss e).mpr h)] at gain
  · rw [if_neg h]
    rwa [if_neg (mt (miss e).mp h)] at gain

end DensePairs
end

section

namespace DensePairs
open Finset
open scoped Classical
variable {E : Type} {l r : E → Word} {n i j m : ℕ}

/-- With the right prefix fixed, fair factors preserve the capacity
bound at each successive split of the left prefix. -/
theorem fair_box (sep : Separated l r n) (hn : 2 ≤ n)
    (hi : i+m ≤ n/2) {S : Finset E} (box : Box l r i (n/2) S)
    (w : ℕ → E → ℚ) (fair : ∀ x < m, Fair l r (i+x) (n/2) (w x)) :
    ∑ e ∈ S, ∏ x ∈ range m, w x e ≤ 2^(n-i-n/2) := by
  induction m generalizing i S w with
  | zero =>
    have cap := capacity sep hn (by omega) le_rfl box
    simp only [range_zero,prod_empty,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast cap
  | succ m ih =>
    rcases S.eq_empty_or_nonempty with hS|⟨e,he⟩
    · rw [hS,sum_empty]
      positivity
    obtain ⟨q,pos,sum,eq⟩ := (fair 0 (by omega)).2 e
    let bit := fun f => l f i
    let tail := fun f => ∏ x ∈ range m, w (x+1) f
    let limit : ℚ := 2^(n-(i+1)-n/2)
    have child (a : Bool) : ∑ f ∈ S.filter (fun f => bit f=a), tail f ≤ limit := by
      apply ih (i:=i+1) (by omega) _ (fun x f => w (x+1) f)
      · intro x hx
        rw [show i+1+x=i+(x+1) by omega]
        exact fair _ (by omega)
      · intro u hu v hv
        obtain ⟨hu,bu⟩ := mem_filter.mp hu
        obtain ⟨hv,bv⟩ := mem_filter.mp hv
        exact ⟨(box _ hu _ hv).1.step (bu.trans bv.symm),(box _ hu _ hv).2⟩
    calc
      _ = ∑ f ∈ S, q (bit f)*tail f := by
        apply sum_congr rfl
        intro f hf
        rw [prod_range_succ',eq f (box _ he _ hf).1 (box _ he _ hf).2,mul_comm]
        rfl
      _ = ∑ a, ∑ f ∈ S.filter (fun f => bit f=a), q a*tail f := by
        rw [← sum_fiberwise S bit]
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro f hf
        rw [(mem_filter.mp hf).2]
      _ ≤ ∑ a, q a*limit := by
        apply sum_le_sum
        intro a _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (child a) (pos a)
      _ = _ := by
        unfold limit
        rw [Fintype.sum_bool,← add_mul,sum,← pow_succ']
        congr 1
        omega

variable [Fintype E]

theorem fair_total (sep : Separated l r n) (hn : 2 ≤ n)
    (hi : i+m ≤ n/2) (w : ℕ → E → ℚ)
    (fair : ∀ x < m, Fair l r (i+x) (n/2) (w x)) :
    ∑ e, ∏ x ∈ range m, w x e ≤ 2^n := by
  let p := fun e => (chunk 0 i (l e),chunk 0 (n/2) (r e))
  rw [← sum_fiberwise univ p]
  calc
    _ ≤ ∑ _ : Bits i × Bits (n/2), (2 : ℚ)^(n-i-n/2) := by
      apply sum_le_sum
      intro c _
      apply fair_box sep hn hi _ w fair
      intro e he f hf
      have eq : p e=p f := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
      exact ⟨initial (congrArg Prod.fst eq),initial (congrArg Prod.snd eq)⟩
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_prod,card_bits,card_bits,nsmul_eq_mul,
        Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_add,← pow_add,
        show i+n/2+(n-i-n/2)=n by omega]

noncomputable def defects (l r : E → Word) (i j m : ℕ) (e : E) : ℕ :=
  ∑ x ∈ range m, if Full l r (i+x) (j+(m-1-x)) e then 0 else 1

/-- The opposing directions are summed separately. The local product
bound and the arithmetic-geometric mean inequality combine them. -/
theorem anti_product (sep : Separated l r n) (hn : 2 ≤ n)
    (hi : i+m ≤ n/2) (hj : j+m ≤ n/2) :
    ∑ e, (6/5 : ℚ)^defects l r i j m e ≤ 2^n := by
  have ex (x : ℕ) (hx : x < m) :=
    factors l r (by omega : i+x < n/2) (by omega : j+(m-1-x) < n/2)
  choose! w z fw fz gain using ex
  let W := fun e => ∏ x ∈ range m, w x e
  let Z := fun e => ∏ x ∈ range m, z x e
  have sw : ∑ e, W e ≤ 2^n := fair_total sep hn hi w fw
  have sz : ∑ e, Z e ≤ 2^n := by
    have h := fair_total sep.symm hn hj (fun x => z (m-1-x)) (by
      intro x hx
      have f := fz (m-1-x) (by omega)
      rwa [show m-1-(m-1-x)=x by omega] at f)
    apply le_trans _ h
    apply le_of_eq
    apply sum_congr rfl
    intro e _
    exact (prod_range_reflect (fun x => z x e) m).symm
  have one (e : E) : 2*(6/5 : ℚ)^defects l r i j m e ≤ W e+Z e := by
    have ww : 0 ≤ W e := prod_nonneg fun x hx => (fw x (mem_range.mp hx)).1 e
    have zz : 0 ≤ Z e := prod_nonneg fun x hx => (fz x (mem_range.mp hx)).1 e
    have sq : ((6/5 : ℚ)^defects l r i j m e)^2 ≤ W e*Z e := by
      unfold W Z defects
      rw [← prod_pow_eq_pow_sum,← prod_pow,← prod_mul_distrib]
      exact prod_le_prod (fun _ _ => sq_nonneg _) (fun x hx => gain x (mem_range.mp hx) e)
    nlinarith [sq_nonneg (W e - Z e)]
  have h := sum_le_sum (s:=univ) (fun e _ => one e)
  rw [← mul_sum,sum_add_distrib] at h
  linarith

end DensePairs
end

section

namespace DensePairs
open Finset
open scoped Classical
variable {E : Type} [Fintype E] {l r : E → Word} {n i j m d : ℕ}

/-- A linear bound using Bernoulli above the threshold 4d. -/
theorem linear_charge (d t : ℕ) : (t : ℚ)*(6/5 : ℚ)^(4*d) ≤
    ↑(4*d : ℕ)*(6/5 : ℚ)^(4*d) + 5*(6/5 : ℚ)^t := by
  rcases le_or_gt t (4*d) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h.le
  have b := one_add_mul_le_pow (by norm_num : (-2 : ℚ) ≤ 1/5) u
  rw [show (1 : ℚ)+1/5=6/5 by norm_num] at b
  have le : (u : ℚ) ≤ 5*(6/5 : ℚ)^u := by linarith
  rw [Nat.cast_add,add_mul,pow_add]
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_right le (by positivity : (0 : ℚ) ≤ (6/5 : ℚ)^(4*d))).trans_eq
    (by ring)

theorem anti_bound (sep : Separated l r n) (hn : 200*d+600 ≤ n)
    (mass : 2^(n-d) < Fintype.card E)
    (hi : i+m ≤ n/2) (hj : j+m ≤ n/2) :
    ∑ e, defects l r i j m e ≤ (4*d+5)*Fintype.card E := by
  let W := (6/5 : ℚ)^(4*d)
  let D := defects l r i j m
  have pos : 0 < W := by unfold W; positivity
  have big : (2 : ℚ)^n ≤ W*Fintype.card E := by
    have le : (2 : ℚ)^d ≤ W := by
      unfold W
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hm : (2 : ℚ)^(n-d) ≤ Fintype.card E := by exact_mod_cast mass.le
    apply le_trans _ (mul_le_mul le hm (by positivity) pos.le)
    rw [← pow_add,show d+(n-d)=n by omega]
  have bound : ∑ e, (6/5 : ℚ)^D e ≤ W*Fintype.card E :=
    (anti_product sep (by omega) hi hj).trans big
  have sum := sum_le_sum (s := univ) (fun e _ => linear_charge d (D e))
  rw [← sum_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at sum
  have lim : (∑ e, (D e : ℚ)) ≤ (↑(4*d : ℕ)+5)*Fintype.card E := by
    apply le_of_mul_le_mul_right _ pos
    exact sum.trans ((add_le_add_right (mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℚ) ≤ 5))
      _).trans_eq (by unfold W; ring))
  exact_mod_cast lim

theorem charges (sep : Separated l r n) (hn : 200*d+600 ≤ n)
    (mass : 2^(n-d) < Fintype.card E)
    (hi : i+m ≤ n/2) (hj : j+m ≤ n/2) :
    ∃ P : Finset (Fin m × E), P.card ≤ (4*d+5)*Fintype.card E ∧
      ∀ x : Fin m, ∀ e, ¬ Full l r (i+x.val) (j+(m-1-x.val)) e → (x,e) ∈ P := by
  let S := fun e => univ.filter fun x : Fin m => ¬ Full l r (i+x.val) (j+(m-1-x.val)) e
  let T := univ.sigma S
  let f := fun x : Σ _ : E, Fin m => (x.2,x.1)
  have eq (e : E) : (S e).card = defects l r i j m e := by
    rw [← Nat.cast_id (S e).card]
    unfold S defects
    rw [← sum_boole,← Fin.sum_univ_eq_sum_range]
    simp only [ite_not]
  refine ⟨T.image f,card_image_le.trans ?_,?_⟩
  · unfold T
    rw [card_sigma]
    simp_rw [eq]
    exact anti_bound sep hn mass hi hj
  · intro x e h
    exact mem_image.mpr ⟨⟨e,x⟩,mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩,rfl⟩

theorem survives {A : Type} [Fintype A] (F : Finset (A × E))
    (small : 2*F.card < Fintype.card A * Fintype.card E) :
    ∃ x : A, ∃ S : Finset E, Fintype.card E < 2*S.card ∧ ∀ e ∈ S, (x,e) ∉ F := by
  let R := fun x => univ.filter fun e => (x,e) ∈ F
  let T := univ.sigma R
  let f : T → F := fun p => ⟨(p.val.1,p.val.2),(mem_filter.mp (mem_sigma.mp p.property).2).2⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨x,e⟩,h⟩ ⟨⟨y,g⟩,k⟩ eq
    have he : (x,e)=(y,g) := congrArg Subtype.val eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at bound
  have good : ∃ x, 2*(R x).card < Fintype.card E := by
    by_contra! bad
    apply not_le_of_gt small
    apply le_trans _ (Nat.mul_le_mul_left _ bound)
    unfold T
    rw [card_sigma,mul_sum]
    simpa only [sum_const,card_univ,smul_eq_mul] using
      (sum_le_sum (s:=univ) (fun x _ => bad x))
  obtain ⟨x,hx⟩ := good
  refine ⟨x,univ \ R x,?_,fun e h hit =>
    (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,hit⟩)⟩
  have split := card_sdiff_add_card_eq_card (subset_univ (R x))
  rw [card_univ] at split
  omega

/-- Use at most three neighbouring anti-diagonals, regardless of the
number of row and column pairs. -/
theorem retain (sep : Separated l r n) (hn : 200*d+600 ≤ n)
    (mass : 2^(n-d) < Fintype.card E)
    (hi : i+m ≤ n/2) (hj : j+2+m ≤ n/2) (room : 6*(4*d+5) < m) :
    ∃ (x : Fin m) (S : Finset E), Fintype.card E < 2*S.card ∧
      ∀ e ∈ S, ∀ t ≤ 2, Full l r (i+x.val) (j+t+(m-1-x.val)) e := by
  have ex (t : ℕ) (ht : t ∈ range 3) :=
    charges sep hn mass hi (by have := mem_range.mp ht; omega : j+t+m ≤ n/2)
  choose! P cap test using ex
  let F := (range 3).biUnion P
  have lim : F.card ≤ 3*((4*d+5)*Fintype.card E) := by
    apply card_biUnion_le.trans
    exact (sum_le_sum cap).trans_eq (by rw [sum_const,card_range,smul_eq_mul])
  have goal : 2*F.card < Fintype.card (Fin m)*Fintype.card E := by
    rw [Fintype.card_fin]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ lim)
    apply lt_of_eq_of_lt _ (Nat.mul_lt_mul_of_pos_right room (lt_trans (by positivity) mass))
    ring
  obtain ⟨x,S,big,avoid⟩ := survives F goal
  refine ⟨x,S,big,?_⟩
  intro e he t ht
  have t3 := mem_range.mpr (by omega : t < 3)
  by_contra h
  exact avoid e he (mem_biUnion.mpr ⟨t,t3,test t t3 x e h⟩)

end DensePairs
end

section

namespace DensePairs
open Finset
open scoped Classical

def scale (d : ℕ) := 2^(d+2)

theorem scale_large {n d : ℕ} (large : 200*d+600 ≤ n) :
    128*scale d^5 < Fintype.card (Bits (n/32)) := by
  rw [card_bits,scale,show 128=(2 : ℕ)^7 by decide,← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

variable {E : Type} [Fintype E] {l r : E → Word} {n a b d : ℕ}

theorem supported (n : ℕ) (a b : ℕ) (ab : a ≤ b) (hi : 2*b ≤ n) :
    Fintype.card (Bits (b-a) × Bits (b-a)) *
      (2 * Fintype.card (Bits a)^2 * 2^(n-b-b)) = 2^(n+1) := by
  rw [Fintype.card_prod,card_bits,card_bits,← pow_mul,
    ← pow_add,← pow_succ',← pow_add,← pow_add]
  congr 1
  omega

/-- Keep one common pair of suffixes on both sides. This permits a
simple bipartite graph on short prefixes, with no multiple edges or
repeated depth-a classes. -/
theorem compress (sep : Separated l r n) (hn : 200*d+600 ≤ n)
    (mass : 2^(n-d) < Fintype.card E)
    (S : Finset E) (live : Fintype.card E < 2*S.card)
    (ab : a ≤ b) (hi : 2*b ≤ n) :
    ∃ (c : Bits (b-a) × Bits (b-a)) (M : Finset (Bits a × Bits a)),
      2 * Fintype.card (Bits a)^2 < scale d * M.card ∧
      ∀ x y, (x,y) ∈ M → ∃ e ∈ S, chunk 0 a (l e) = x ∧ chunk 0 a (r e) = y ∧
        chunk a (b-a) (l e) = c.1 ∧ chunk a (b-a) (r e) = c.2 := by
  let tail := fun e => (chunk a (b-a) (l e),chunk a (b-a) (r e))
  let head := fun e => (chunk 0 a (l e),chunk 0 a (r e))
  let A := fun c => S.filter fun e => tail e = c
  let R := fun c => (A c).image head
  have cap (c : Bits (b-a) × Bits (b-a)) : (A c).card ≤ (R c).card * 2^(n-b-b) := by
    rw [card_eq_sum_card_image head (A c)]
    apply le_trans (b := ∑ _ ∈ R c, 2^(n-b-b))
    · apply sum_le_sum
      intro p _
      apply capacity sep (by omega) (by omega) (by omega)
      intro e he f hf
      obtain ⟨he,hp⟩ := mem_filter.mp he
      obtain ⟨hf,hq⟩ := mem_filter.mp hf
      have h1 : head e = head f := hp.trans hq.symm
      have h2 : tail e = tail f := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
      exact ⟨(initial (congrArg Prod.fst h1)).append (congrArg Prod.fst h2),
        (initial (congrArg Prod.snd h1)).append (congrArg Prod.snd h2)⟩
    · rw [sum_const,smul_eq_mul]
  have someDense : ∃ c, 2 * Fintype.card (Bits a)^2 < scale d * (R c).card := by
    by_contra! none
    have one (c : Bits (b-a) × Bits (b-a)) :
        scale d*(A c).card ≤ 2*Fintype.card (Bits a)^2 * 2^(n-b-b) := by
      apply (Nat.mul_le_mul_left _ (cap c)).trans
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (none c)
    have total : scale d*S.card ≤ 2^(n+1) := by
      have h := sum_le_sum (s:=univ) (fun c _ => one c)
      rw [← mul_sum,sum_const,card_univ,smul_eq_mul,supported n a b ab hi] at h
      rw [card_eq_sum_card_fiberwise (f:=tail) (t:=univ) (fun _ _ => mem_univ _)]
      exact h
    have lower := Nat.mul_lt_mul_of_pos_left (mass.trans live)
      (by unfold scale; positivity : 0 < scale d)
    have eq : scale d * 2^(n-d) = 2^(n+2) := by
      unfold scale
      rw [← pow_add,show d+2+(n-d)=n+2 by omega]
    rw [eq,show n+2=n+1+1 by omega,pow_succ,mul_left_comm] at lower
    omega
  obtain ⟨c,hc⟩ := someDense
  refine ⟨c,R c,hc,?_⟩
  intro x y hxy
  obtain ⟨e,he,heq⟩ := mem_image.mp hxy
  obtain ⟨hS,ht⟩ := mem_filter.mp he
  exact ⟨e,hS,(Prod.mk.inj heq).1,(Prod.mk.inj heq).2,congrArg Prod.fst ht,congrArg Prod.snd ht⟩

end DensePairs
end

section

namespace DensePairs
open Finset

/-- A complete bipartite pattern on short prefixes has witnesses with
two common suffixes. The retained tests then supply arbitrary child
directions without changing any prescribed prefix. -/
theorem fill {E : Type} {l r : E → Word} {n k T : ℕ}
    (rows cols : Fin k → ℕ)
    (total : (∑ i, rows i) + (∑ j, cols j) = T)
    (rd : ∀ i, n/32 ≤ rows i ∧ rows i < n/2)
    (cd : ∀ j, n/32 ≤ cols j ∧ cols j < n/2)
    {S : Finset E} (full : ∀ e ∈ S, ∀ i j, Full l r (rows i) (cols j) e)
    (u v : Fin k → Bits (n/32)) (iu : Function.Injective u) (iv : Function.Injective v)
    (c : Bits (n/2-n/32) × Bits (n/2-n/32))
    (ex : ∀ i j, ∃ e ∈ S, chunk 0 (n/32) (l e) = u i ∧ chunk 0 (n/32) (r e) = v j ∧
      chunk (n/32) (n/2-n/32) (l e) = c.1 ∧ chunk (n/32) (n/2-n/32) (r e) = c.2) :
    Nonempty (Pattern l r n k T) := by
  choose e inside left right lx rx using ex
  have left_agree (i j j' : Fin k) : Agree (rows i) (l (e i j)) (l (e i j')) :=
    (((initial ((left i j).trans (left i j').symm)).append
      (j:=n/2) ((lx i j).trans (lx i j').symm))).mono (rd i).2.le
  have right_agree (j i i' : Fin k) : Agree (cols j) (r (e i j)) (r (e i' j)) :=
    (((initial ((right i j).trans (right i' j).symm)).append
      (j:=n/2) ((rx i j).trans (rx i' j).symm))).mono (cd j).2.le
  have next (i j : Fin k) (a b : Bool) := full _ (inside i j) i j a b
  choose w wl wr bitl bitr using next
  refine ⟨rows,cols,total,fun i => ⟨(rd i).1,by have := rd i; omega⟩,
    fun j => ⟨(cd j).1,by have := cd j; omega⟩,w,?_,?_,bitl,bitr,?_,?_⟩
  · intro i j j' a b a' b'
    exact ((wl i j a b).symm.trans (left_agree i j j')).trans (wl i j' a' b')
  · intro j i i' a b a' b'
    exact ((wr i j a b).symm.trans (right_agree j i i')).trans (wr i' j a' b')
  · intro i i' j j' a b a' b' ne h
    have eq := (((wl i j a b).mono (rd i).1).trans h).trans
      ((wl i' j' a' b').mono (rd i').1).symm
    exact ne (iu ((left i j).symm.trans (eq.chunk_eq.trans (left i' j'))))
  · intro j j' i i' a b a' b' ne h
    have eq := (((wr i j a b).mono (cd j).1).trans h).trans
      ((wr i' j' a' b').mono (cd j').1).symm
    exact ne (iv ((right i j).symm.trans (eq.chunk_eq.trans (right i' j'))))

end DensePairs
end

section

/-
# A dense bipartite graph contains a four-by-four complete subgraph

The high-degree part on the right has more than N/L vertices. Each of
these vertices witnesses at least (floor(N/L)-3)^4 ordered injections of
four distinct left neighbours. If each injection had at most three
witnesses, double counting would contradict the size bound on N.
-/
namespace DensePairs
open Finset Function

private lemma many_heavy {X : Type} [Fintype X] (d : X → ℕ) {N L : ℕ}
    (size : Fintype.card X = N) (bd : ∀ x, d x ≤ N) (dense : 2*N^2 < L * ∑ x, d x) :
    N < L * #{x | N ≤ L*d x} := by
  classical
  by_contra! few
  let T : Finset X := {x | N ≤ L*d x}
  let U : Finset X := {x | ¬ N ≤ L*d x}
  have one : ∑ x ∈ T, L*d x ≤ N^2 := by
    calc
      _ ≤ ∑ _x ∈ T, L*N := Finset.sum_le_sum (fun x _ => Nat.mul_le_mul_left L (bd x))
      _ = L * #T * N := by simp [Nat.mul_comm,Nat.mul_assoc]
      _ ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul_right N few
  have two : ∑ x ∈ U, L*d x ≤ N^2 := by
    calc
      _ ≤ ∑ _x ∈ U, N := Finset.sum_le_sum (fun x h => le_of_not_ge (mem_filter.mp h).2)
      _ = #U * N := by simp
      _ ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul_right N ((card_le_univ U).trans_eq size)
  rw [Finset.mul_sum,← sum_filter_add_sum_filter_not _ (fun x => N ≤ L*d x)] at dense
  exact (Nat.not_lt.mpr ((Nat.add_le_add one two).trans_eq (two_mul (N^2)).symm)) dense

private lemma impossible_sparse {N L A : ℕ} (pos : 1 ≤ L) (big : 128*L^5 < N)
    (heavy : N < L*A) (small : A * (N/L+1-4)^4 ≤ N^4*3) : False := by
  have nn : 0<N := by omega
  have hl : L ≤ L^5 := by simpa using Nat.pow_le_pow_right pos (show 1 ≤ 5 by decide)
  have q : 7 ≤ N/L := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have step : N ≤ (2*L)*(N/L+1-4) := by
    calc
      _ ≤ (N/L + 1)*L := ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (N/L))).le
      _ ≤ (2*(N/L+1-4))*L := Nat.mul_le_mul_right L (by omega)
      _ = _ := by ring
  have stop : N*N^4 ≤ 48*L^5*N^4 := by
    calc
      _ ≤ L*A * ((2*L)*(N/L+1-4))^4 := Nat.mul_le_mul heavy.le (Nat.pow_le_pow_left step _)
      _ = L*(2*L)^4 * (A*(N/L+1-4)^4) := by ring
      _ ≤ L*(2*L)^4 * (N^4*3) := Nat.mul_le_mul_left _ small
      _ = _ := by ring
  exact (Nat.not_lt.mpr stop) (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos nn))

theorem biclique {X : Type} [Fintype X] (S : Finset (X × X)) {L : ℕ}
    (pos : 1 ≤ L) (big : 128*L^5 < Fintype.card X)
    (dense : 2*Fintype.card X^2 < L*S.card) :
    ∃ u v : Fin 4 → X, Injective u ∧ Injective v ∧ ∀ i j, (u i,v j) ∈ S := by
  classical
  let N := Fintype.card X
  let B (y : X) : Finset X := {x | (x,y) ∈ S}
  let T : Finset X := {y | N ≤ L * #(B y)}
  have edges : S.card ≤ ∑ y, #(B y) := by
    rw [card_eq_sum_card_fiberwise (f:=Prod.snd) (t:=univ) (s:=S) (by simp)]
    apply Finset.sum_le_sum
    intro y _
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,z⟩ h
      obtain ⟨hs,rfl⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _,hs⟩
    · intro x hx z hz he
      exact Prod.ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
  have heavy : N < L * #T := many_heavy (fun y => #(B y)) rfl
    (fun y => card_le_univ _) (dense.trans_le (Nat.mul_le_mul_left L edges))
  let R (y : X) (u : Fin 4 ↪ X) := ∀ i, (u i,y) ∈ S
  let U : Finset (Fin 4 ↪ X) := univ
  have lower : ∀ y ∈ T, (N/L+1-4)^4 ≤ #(U.bipartiteAbove R y) := by
    intro y hy
    have ey : N ≤ L * #(B y) := (mem_filter.mp hy).2
    have dy : N/L ≤ #(B y) := by
      apply Nat.lt_succ_iff.mp
      rw [Nat.div_lt_iff_lt_mul pos]
      exact ey.trans_lt (by rw [Nat.mul_comm, Nat.succ_mul]; omega)
    let send : (Fin 4 ↪ ↥(B y)) → ↥(U.bipartiteAbove R y) := fun u =>
      ⟨u.trans (Embedding.subtype _), (mem_bipartiteAbove _).mpr ⟨mem_univ _,
        fun i => (mem_filter.mp (u i).property).2⟩⟩
    have inj : Injective send := by
      intro u v e
      ext i
      exact congrArg (fun q : ↥(U.bipartiteAbove R y) => q.val i) e
    have card := Fintype.card_le_of_injective send inj
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at card
    exact (Nat.pow_sub_le_descFactorial _ _).trans ((Nat.descFactorial_le _ dy).trans card)
  by_cases exists4 : ∃ u ∈ U, 4 ≤ #(T.bipartiteBelow R u)
  · obtain ⟨u,_,hu⟩ := exists4
    obtain ⟨v,hv⟩ := Embedding.exists_of_card_le_finset (α:=Fin 4)
      (s:=T.bipartiteBelow R u) (by rwa [Fintype.card_fin])
    exact ⟨u,v,u.injective,v.injective,fun i j =>
      ((mem_bipartiteBelow _).mp (hv (Set.mem_range_self j))).2 i⟩
  push Not at exists4
  have upper : ∀ u ∈ U, #(T.bipartiteBelow R u) ≤ 3 := fun u h => Nat.le_of_lt_succ (exists4 u h)
  have counted := Finset.card_mul_le_card_mul R lower upper
  have total : #U ≤ N^4 := by
    rw [show U=univ from rfl,card_univ,Fintype.card_embedding_eq,Fintype.card_fin]
    exact Nat.descFactorial_le_pow _ _
  exact (impossible_sparse pos big heavy (counted.trans (Nat.mul_le_mul_right 3 total))).elim

end DensePairs
end

section

namespace DensePairs

/-- Choose one dyadic target and an even number of tree crossings.
The average branching depth stays away from both ends of the range. -/
theorem target {g n : ℕ} (half : n=g/2) (large : 600 ≤ n) :
    ∃ k d r h : ℕ, 2 ≤ k ∧ k ≤ 4 ∧ n/10 ≤ d+2 ∧ 5*d ≤ 2*n ∧ r < 2*k ∧
      2 ≤ h ∧ 2^h+2*(2*k*d+r) = 2*k*(g-1) := by
  let h := Nat.clog 2 (3*n)
  have hh : 0 < h := Nat.clog_pos (by decide) (by omega)
  have lo : 3*n ≤ 2^h := Nat.le_pow_clog (by decide) _
  have hi : 2^h < 6*n := by
    have small : 2^(h-1)<3*n := Nat.pow_pred_clog_lt_self (by decide) (by omega)
    rw [show h=h-1+1 by omega,pow_succ]
    omega
  by_cases a : 5*2^h < 18*n
  · refine ⟨2,(2*(g-1)-2^h)/4,(2*(g-1)-2^h)%4,h+1,?_⟩
    rw [pow_succ]
    omega
  by_cases b : 10*2^h < 51*n
  · refine ⟨3,(3*(g-1)-2^h)/6,(3*(g-1)-2^h)%6,h+1,?_⟩
    rw [pow_succ]
    omega
  · refine ⟨4,(4*(g-1)-2^h)/8,(4*(g-1)-2^h)%8,h+1,?_⟩
    rw [pow_succ]
    omega

def bump {k : ℕ} (s : ℕ) (j : Fin k) := min 2 (s-2*j.val)

theorem bump_sum {k s : ℕ} (lo : 2 ≤ k) (hi : k ≤ 4) (rem : s < 2*k) :
    ∑ j : Fin k, bump s j = s := by
  interval_cases k <;> simp [bump,Fin.sum_univ_succ] <;> omega

/-- The rows all have the same depth. Each column depth has a correction
of at most two. The schedules therefore probe only three anti-diagonals. -/
theorem pattern {g n d : ℕ} (half : n=g/2) (large : 200*d+600 ≤ n)
    {E : Type} [Fintype E] (l r : E → Word)
    (sep : ∀ e f i j, i<n → j<n → i+j=n → Agree i (l e) (l f) → Agree j (r e) (r f) → e=f)
    (mass : 2^(n-d)<Fintype.card E) :
    ∃ k T h : ℕ, 2≤k ∧ k≤4 ∧ 2≤h ∧ 2^h + 2*T = 2*k*(g-1) ∧ Nonempty (Pattern l r n k T) := by
  obtain ⟨k,p,s,h,lo,hi,low,high,rem,big,eq⟩ := target half (by omega)
  let m := n/8
  let a := p-m/2
  let b := p+m/2+1-m
  have ai : n/32 ≤ a ∧ a+m ≤ n/2 := by unfold a m; omega
  have bj : n/32 ≤ b ∧ b+2+m ≤ n/2 := by unfold b m; omega
  obtain ⟨x,S,live,good⟩ := retain (l:=l) (r:=r) sep large mass ai.2 bj.2 (by unfold m; omega)
  let rows := fun _ : Fin k => a+x.val
  let cols := fun j : Fin k => b+bump s j+(m-1-x.val)
  have rd (i : Fin k) : n/32 ≤ rows i ∧ rows i < n/2 := by unfold rows; omega
  have cd (j : Fin k) : n/32 ≤ cols j ∧ cols j < n/2 := by unfold cols bump; omega
  have total : (∑ i, rows i) + (∑ j, cols j) = 2*k*p+s := by
    rw [← Finset.sum_add_distrib]
    have pair (j : Fin k) : rows j+cols j=2*p+bump s j := by
      unfold rows cols a b
      have := x.isLt
      unfold m at *
      omega
    simp_rw [pair]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      bump_sum lo hi rem]
    ring
  have full (e : E) (he : e ∈ S) (i j : Fin k) : Full l r (rows i) (cols j) e :=
    good e he (bump s j) (min_le_left ..)
  obtain ⟨c,M,dense,cover⟩ := compress (l:=l) (r:=r) sep large mass S live
    (by omega : n/32 ≤ n/2) (by omega)
  obtain ⟨u,v,iu,iv,all⟩ := biclique M
    (show 0 < scale d by unfold scale; positivity) (scale_large large) dense
  let e := Fin.castLEEmb hi
  refine ⟨k,2*k*p+s,h,lo,hi,big,eq,fill rows cols total rd cd full (u ∘ e) (v ∘ e)
    (iu.comp e.injective) (iv.comp e.injective) c ?_⟩
  exact fun i j => cover _ _ (all (e i) (e j))

end DensePairs
end

section

namespace DensePairs

theorem log_room {n : ℕ} (large : 11800 ≤ n) :
    200*(3*Nat.clog 2 n+14)+600 ≤ n := by
  by_cases low : Nat.clog 2 n ≤ 14
  · omega
  have grow (k : ℕ) (hk : 14 ≤ k) : 200*(3*(k+1)+14)+600 ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      linarith
  have pred : (Nat.clog 2 n).pred = Nat.clog 2 n-1 := Nat.pred_eq_sub_one
  have h := grow (Nat.clog 2 n).pred (by omega)
  have p := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < n)
  omega

theorem ball_room {n r : ℕ} (large : 34000 ≤ n) (small : 800*r ≤ n) :
    200*(2*r+4*Nat.clog 2 n+18)+600 ≤ n := by
  by_cases low : Nat.clog 2 n ≤ 16
  · omega
  have grow (k : ℕ) (hk : 16 ≤ k) : 2*(200*(4*(k+1)+18)+600) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      linarith
  have pred : (Nat.clog 2 n).pred = Nat.clog 2 n-1 := Nat.pred_eq_sub_one
  have h := grow (Nat.clog 2 n).pred (by omega)
  have p := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < n)
  have eq : (Nat.clog 2 n).pred + 1 = Nat.clog 2 n := by omega
  rw [eq] at h
  linarith

end DensePairs
end

end

section
/- Binary forest encoding for dense overlaps. Erdős 64, janusnode, round 11. -/

namespace DensePairs
open SimpleGraph

/-- Selected girth cycles represented by a pair of disjoint rooted trees
and connectors between leaves at the last level. Prefix agreement is exact
vertex agreement at a common level. -/
structure Forest {V : Type} (G : SimpleGraph V) (n g : ℕ) (E : Type) where
  l : E → Word
  r : E → Word
  left : E → ℕ → V
  right : E → ℕ → V
  mid : E → V
  left_step : ∀ e i, i+1 < n → G.Adj (left e i) (left e (i+1))
  right_step : ∀ e i, i+1 < n → G.Adj (right e i) (right e (i+1))
  left_eq : ∀ e f i j, i < n → j < n → (left e i = left f j ↔ i=j ∧ Agree i (l e) (l f))
  right_eq : ∀ e f i j, i < n → j < n → (right e i = right f j ↔ i=j ∧ Agree i (r e) (r f))
  apart : ∀ e f i j, i < n → j < n → left e i ≠ right f j
  even_join : g=2*n → ∀ e, G.Adj (left e (n-1)) (right e (n-1))
  odd_left : g=2*n+1 → ∀ e, G.Adj (left e (n-1)) (mid e)
  odd_right : g=2*n+1 → ∀ e, G.Adj (mid e) (right e (n-1))
  mid_left : g=2*n+1 → ∀ e f i, i < n → mid e ≠ left f i
  mid_right : g=2*n+1 → ∀ e f i, i < n → mid e ≠ right f i
  mid_sep : g=2*n+1 → ∀ e f, mid e = mid f →
    left e (n-1) = left f (n-1) ∨ right e (n-1) = right f (n-1)
  sep : ∀ e f i j, i < n → j < n → i+j=n →
    Agree i (l e) (l f) → Agree j (r e) (r f) → e=f

end DensePairs

namespace DensePairs
open SimpleGraph
namespace Encoding
variable {V : Type} {G : SimpleGraph V} {x y : V} {f h : ℕ → V} {m n : ℕ}

/-- A path indexed from zero, with the last index equal to the number of edges. -/
structure Line (G : SimpleGraph V) (m : ℕ) (f : ℕ → V) : Prop where
  step : ∀ i, i < m → G.Adj (f i) (f (i+1))
  inj : ∀ i j, i ≤ m → j ≤ m → f i = f j → i = j

lemma realize (f : ℕ → V) (m : ℕ) (hs : ∀ i, i < m → G.Adj (f i) (f (i+1)))
    (hx : f 0 = x) (hy : f m = y) :
    ∃ p : G.Walk x y, p.length = m ∧ ∀ i, i ≤ m → p.getVert i = f i := by
  induction m generalizing x f with
  | zero =>
    subst x y
    exact ⟨.nil,rfl,fun i hi => by cases Nat.eq_zero_of_le_zero hi; rfl⟩
  | succ m ih =>
    obtain ⟨p,lp,qp⟩ := ih (x:=f 1) (fun i => f (i+1)) (fun i hi => hs _ (by omega)) rfl hy
    subst x
    refine ⟨.cons (hs 0 (by omega)) p, by simp [lp], ?_⟩
    rintro (_|i) hi
    · rfl
    · exact qp i (by omega)

lemma Line.walk (a : Line G m f) (hx : f 0 = x) (hy : f m = y) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = m ∧ ∀ i, i ≤ m → p.getVert i = f i := by
  obtain ⟨p,lp,qp⟩ := realize f m a.step hx hy
  refine ⟨p,(Walk.IsPath.getVert_injOn_iff p).mp ?_,lp,qp⟩
  intro i hi j hj e
  change i ≤ p.length at hi
  change j ≤ p.length at hj
  rw [lp] at hi hj
  exact a.inj i j hi hj ((qp i hi).symm.trans (e.trans (qp j hj)))

lemma Line.agree (a : Line G m f) (b : Line G n h)
    (hx : f 0 = h 0) (hy : f m = h n) (short : m+n < G.girth) :
    m=n ∧ ∀ i, i ≤ m → f i = h i := by
  obtain ⟨p,hp,lp,qp⟩ := a.walk hx hy
  obtain ⟨q,hq,lq,qq⟩ := b.walk rfl rfl
  have he : p=q := by
    by_contra ne
    obtain ⟨_,_,_,_,hc,hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq ne
    have := girth_le_length hc
    omega
  subst q
  exact ⟨by omega,fun i hi => (qp i hi).symm.trans (qq i (by omega))⟩

lemma Line.take (a : Line G m f) (hn : n ≤ m) : Line G n f :=
  ⟨fun i hi => a.step i (hi.trans_le hn), fun i j hi hj => a.inj i j (hi.trans hn) (hj.trans hn)⟩

lemma Line.slice (a : Line G m f) (k : ℕ) (hn : k+n ≤ m) :
    Line G n (fun i => f (k+i)) := by
  constructor
  · intro i hi
    exact a.step _ (by omega)
  · intro i j hi hj e
    exact Nat.add_left_cancel (a.inj _ _ (by omega) (by omega) e)

lemma Line.rev (a : Line G m f) : Line G m (fun i => f (m-i)) := by
  constructor
  · intro i hi
    have e := a.step (m-(i+1)) (by omega)
    rw [show m-(i+1)+1=m-i by omega] at e
    exact e.symm
  · intro i j hi hj h
    have := a.inj _ _ (Nat.sub_le _ _) (Nat.sub_le _ _) h
    omega

lemma Line.from_edge (a : Line G m f) (hy : f m = y) (ex : G.Adj y (f 0)) (hn : n < m) :
    Line G (n+1) (fun i => if i=0 then y else f (i-1)) := by
  constructor
  · rintro (_|i) hi
    · exact ex
    · simpa using a.step i (by omega)
  · rintro (_|i) (_|j) hi hj h
    · rfl
    · have hh : y = f j := by simpa using h
      have := a.inj _ _ le_rfl (by omega) (hy.trans hh)
      omega
    · have hh : f i = y := by simpa using h
      have := a.inj _ _ (by omega) le_rfl (hh.trans hy.symm)
      omega
    · have hh : f i = f j := by simpa using h
      have := a.inj _ _ (by omega) (by omega) hh
      omega

end Encoding
end DensePairs

namespace DensePairs.Encoding
open SimpleGraph Fin.NatCast

variable {V : Type} {G : SimpleGraph V} {x y : V} {g m : ℕ}

def Image (m : ℕ) (c : ℕ → V) : Set V := {z | ∃ t ≤ m, c t = z}

lemma image_rev (c : ℕ → V) (m : ℕ) : Image m (fun i => c (m-i)) = Image m c := by
  ext z
  constructor
  · rintro ⟨i,_,e⟩
    exact ⟨m-i, Nat.sub_le _ _,e⟩
  · rintro ⟨i,hi,e⟩
    exact ⟨m-i,Nat.sub_le _ _,by simpa [Nat.sub_sub_self hi] using e⟩

lemma spin (large : 2 ≤ g) (C : (cycleGraph g).Copy G) (x : Fin g) :
    ∃ c : ℕ → V, Line G (g-1) c ∧ c 0 = C x ∧
      (∀ y : Fin g, c (y-x).val = C y) ∧ Image (g-1) c = Set.range C := by
  let : NeZero g := ⟨by omega⟩
  let c := fun i : ℕ => C (x+i)
  have eq (y : Fin g) : c (y-x).val = C y := by simp [c]
  refine ⟨c,⟨?_,?_⟩,by simp [c],eq,?_⟩
  · intro i hi
    apply C.toHom.map_rel
    rw [Nat.cast_add,Nat.cast_one, ← add_assoc]
    apply cycleGraph_adj'.mpr
    right
    rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < g)]
  · intro i j hi hj e
    have h : (i : Fin g) = (j : Fin g) := add_left_cancel (C.injective e)
    have := congrArg Fin.val h
    simpa [Fin.val_natCast,Nat.mod_eq_of_lt (show i < g by omega),
      Nat.mod_eq_of_lt (show j < g by omega)] using this
  · ext z
    constructor
    · rintro ⟨i,_,e⟩
      exact ⟨x+i,e⟩
    · rintro ⟨j,rfl⟩
      exact ⟨_,by have := (j-x).isLt; omega,eq j⟩

/-- A girth cycle containing both endpoints of an edge uses that edge.
Index the complementary path from x to y. -/
lemma orient (large : 3 ≤ G.girth) (e : G.Adj x y)
    (C : (cycleGraph G.girth).Copy G) (hx : x ∈ Set.range C) (hy : y ∈ Set.range C) :
    ∃ c : ℕ → V, Line G (G.girth-1) c ∧ c 0=x ∧ c (G.girth-1)=y ∧
      Image (G.girth-1) c = Set.range C := by
  let : NeZero G.girth := ⟨by omega⟩
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  obtain ⟨c,lc,hc,kc,uc⟩ := spin (by omega) C i
  have lt := (j-i).isLt
  by_cases k : (j-i).val=G.girth-1
  · exact ⟨c,lc,hc,k ▸ kc j,uc⟩
  have edge : Line G 1 (fun t => if t=0 then C i else C j) := by
    constructor
    · intro t ht
      interval_cases t
      exact e
    · intro s t hs ht h
      interval_cases s <;> interval_cases t <;> simp [e.ne,e.ne.symm] at *
  have hk := ((lc.take (show (j-i).val ≤ G.girth-1 by omega)).agree edge hc
      (kc j) (by omega)).1
  obtain ⟨d,ld,hd,kd,ud⟩ := spin (by omega) C j
  have val : (i-j).val = G.girth-1 := by
    rw [← neg_sub, Fin.val_neg',hk,Nat.mod_eq_of_lt (by omega : G.girth-1 < G.girth)]
  refine ⟨_,ld.rev,?_,?_,(image_rev d _).trans ud⟩
  · rw [Nat.sub_zero, ← val]
    exact kd i
  · rwa [Nat.sub_self]

end DensePairs.Encoding

namespace DensePairs.Encoding
open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} {m : ℕ} {f h : ℕ → V} {b : V → V → V → Bool}

def Marks (G : SimpleGraph V) (b : V → V → V → Bool) : Prop :=
  ∀ p x u v, G.Adj x p → G.Adj x u → G.Adj x v → u ≠ p → v ≠ p →
    b p x u = b p x v → u=v

lemma mark [Fintype V] [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3) :
    ∃ b, Marks G b := by
  classical
  have pair (p x : V) : ∃ b : V → Bool, ∀ u v, G.Adj x p → G.Adj x u → G.Adj x v →
      u ≠ p → v ≠ p → b u = b v → u=v := by
    by_cases hp : G.Adj x p
    · have hc : ((G.neighborFinset x).erase p).card = 2 := by
        rw [card_erase_of_mem ((G.mem_neighborFinset x p).mpr hp),
          card_neighborFinset_eq_degree,hd]
      obtain ⟨u,v,huv,he⟩ := card_eq_two.mp hc
      have two {t} (ht : G.Adj x t) (ne : t ≠ p) : t=u ∨ t=v := by
        have e := mem_erase.mpr ⟨ne,(G.mem_neighborFinset x t).mpr ht⟩
        simpa [he] using e
      refine ⟨fun t => decide (t=u),?_⟩
      intro s t _ hs ht es et eq
      rcases two hs es with rfl|rfl <;> rcases two ht et with rfl|rfl <;>
        simp_all
    · exact ⟨fun _ => false,fun _ _ e => (hp e).elim⟩
  choose b hb using pair
  exact ⟨b,hb⟩

def prev (m : ℕ) (f : ℕ → V) (i : ℕ) := if i=0 then f m else f (i-1)

def bits (b : V → V → V → Bool) (m : ℕ) (f : ℕ → V) : Word :=
  fun i => b (prev m f i) (f i) (f (i+1))

lemma Line.other (a : Line G m f) (e : G.Adj (f 0) (f m)) {i : ℕ} (hi : i+1 < m) :
    G.Adj (f i) (prev m f i) ∧ f (i+1) ≠ prev m f i := by
  cases i with
  | zero =>
    refine ⟨e,fun h => ?_⟩
    have := a.inj 1 m (by omega) le_rfl h
    omega
  | succ i =>
    refine ⟨(a.step i (by omega)).symm,fun h => ?_⟩
    have := a.inj (i+1+1) i (by omega) (by omega) h
    omega

lemma Line.read (a : Line G m f) (c : Line G m h) (hb : Marks G b)
    (e : G.Adj (f 0) (f m)) (e₀ : f 0 = h 0) (e₁ : f m = h m)
    {i : ℕ} (hi : i < m) (eq : Agree i (bits b m f) (bits b m h)) : f i = h i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact e₀
    | succ i =>
      have eq' (t : ℕ) (ht : t ≤ i) : f t = h t :=
        ih t (by omega) (by omega) (eq.mono (by omega))
      have hp : prev m f i = prev m h i := by
        simp only [prev,eq' _ (Nat.sub_le i 1),e₁]
      obtain ⟨ha,na⟩ := a.other e hi
      have nc := (c.other (by rwa [← e₀,← e₁]) hi).2
      have ec := c.step i (by omega)
      have bit := eq i (by omega)
      unfold bits at bit
      rw [← hp,← eq' i le_rfl] at bit
      rw [← hp] at nc
      rw [← eq' i le_rfl] at ec
      exact hb _ _ _ _ ha (a.step i (by omega)) ec na nc bit

lemma Line.labels (a : Line G m f) (c : Line G m h) (hb : Marks G b)
    (e : G.Adj (f 0) (f m)) (e₀ : f 0 = h 0) (e₁ : f m = h m)
    {i j : ℕ} (hi : i < m) (hj : j < m) (short : i+j < G.girth) :
    f i = h j ↔ i=j ∧ Agree i (bits b m f) (bits b m h) := by
  constructor
  · intro he
    obtain ⟨eq,all⟩ := (a.take hi.le).agree (c.take hj.le) e₀ he short
    refine ⟨eq,fun k hk => ?_⟩
    simp only [bits,prev,all k hk.le,all (k+1) hk,all (k-1) (by omega),e₁]
  · rintro ⟨rfl,eq⟩
    exact a.read c hb e e₀ e₁ hi eq

lemma Line.apart (a : Line G m f) (c : Line G m h)
    (e : G.Adj (f 0) (h 0)) (e₀ : f m = h 0) (e₁ : h m = f 0)
    {i j : ℕ} (hi : i < m) (hj : j < m) (short : i+1+j < G.girth) : f i ≠ h j := by
  intro eq
  obtain ⟨len,all⟩ := (a.from_edge e₀ e.symm hi).agree (c.take hj.le) rfl eq short
  have H : f 0 = h 1 := all 1 (by omega)
  have := c.inj 1 m (by omega) le_rfl (H.symm.trans e₁.symm)
  omega

end DensePairs.Encoding

namespace DensePairs.Encoding
open SimpleGraph Finset

variable {V E : Type} {G : SimpleGraph V} {m n : ℕ} {f h : ℕ → V}

/-- Prefixes of total depth n leave complementary paths whose lengths sum
to less than the girth. The endpoints therefore determine both complements. -/
lemma Line.same (a : Line G m f) (c : Line G m h) (hm : m+1=G.girth)
    {i j : ℕ} (tot : i+j=G.girth/2)
    (left : f i = h i) (right : f (m-j) = h (m-j)) (src : f 0 = h 0) (dst : f m = h m)
    (hg : 6 ≤ G.girth) (hi : i < G.girth/2) (hj : j < G.girth/2) :
    Image m f = Image m h := by
  have l := ((a.take (show i ≤ m by omega)).agree (c.take (by omega)) src left (by omega)).2
  have r := ((a.rev.take (show j ≤ m by omega)).agree (c.rev.take (show j ≤ m by omega))
    dst right (by omega)).2
  let k := m-j-i
  have hl : i+k = m-j := by unfold k; omega
  have hk : i+k ≤ m := by omega
  have d := ((a.slice i hk).agree (c.slice i hk) (by simpa) (by simpa [hl])
    (by unfold k; omega)).2
  have eq (t : ℕ) (ht : t ≤ m) : f t = h t := by
    by_cases u : t ≤ i
    · exact l t u
    by_cases v : m-j ≤ t
    · simpa [Nat.sub_sub_self ht] using r (m-t) (by omega)
    simpa [Nat.add_sub_of_le (by omega : i ≤ t)] using d (t-i) (by omega)
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t,ht,(eq t ht).symm⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t,ht,eq t ht⟩

/-- In odd girth, a connector midpoint meeting two pairs of leaves
cannot see four distinct leaves, by cubicity. -/
lemma shared [Fintype V] [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3)
    {x a b c d : V} (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c) (h : G.Adj x d)
    (hab : a ≠ b) (had : a ≠ d) (hcb : c ≠ b) (hcd : c ≠ d) : a=c ∨ b=d := by
  classical
  by_contra! bad
  have sub : ({a,b,c,d} : Finset V) ⊆ G.neighborFinset x := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rw [mem_neighborFinset]
    rcases ht with rfl|rfl|rfl|rfl <;> assumption
  have le := card_le_card sub
  have size : ({a,b,c,d} : Finset V).card = 4 := by
    simp [hab,had,hcb.symm,hcd,bad.1,bad.2]
  rw [size,card_neighborFinset_eq_degree,hd] at le
  omega

end DensePairs.Encoding

namespace DensePairs.Encoding
open SimpleGraph

variable {V E : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}

lemma make (hd : ∀ x, G.degree x=3) (hg : 6 ≤ G.girth) (edge : G.Adj x y)
    (m n : ℕ) (hm : m+1=G.girth) (hn : n=G.girth/2) (c : E → ℕ → V)
    (hc : ∀ e, Line G m (c e)) (hx : ∀ e, c e 0=x) (hy : ∀ e, c e m=y)
    (distinct : ∀ e f, Image m (c e) = Image m (c f) → e=f) :
    Nonempty (Forest G n G.girth E) := by
  obtain ⟨b,hb⟩ := mark hd
  let d := fun (e : E) (i : ℕ) => c e (m-i)
  have rd (e : E) : Line G m (d e) := (hc e).rev
  have dy (e : E) : d e 0=y := hy e
  have dx (e : E) : d e m=x := by simp [d,hx]
  have lin (e f : E) (i j : ℕ) (hi : i < n) (hj : j < n) :
      c e i = c f j ↔ i=j ∧ Agree i (bits b m (c e)) (bits b m (c f)) :=
    (hc e).labels (hc f) hb (by rw [hx,hy]; exact edge) ((hx e).trans (hx f).symm)
      ((hy e).trans (hy f).symm) (by omega) (by omega) (by omega)
  have rin (e f : E) (i j : ℕ) (hi : i < n) (hj : j < n) :
      d e i = d f j ↔ i=j ∧ Agree i (bits b m (d e)) (bits b m (d f)) :=
    (rd e).labels (rd f) hb (by rw [dx,dy]; exact edge.symm) ((dy e).trans (dy f).symm)
      ((dx e).trans (dx f).symm) (by omega) (by omega) (by omega)
  have apart (e f : E) (i j : ℕ) (hi : i < n) (hj : j < n) : c e i ≠ d f j :=
    (hc e).apart (rd f) (by rw [hx,dy]; exact edge) ((hy e).trans (dy f).symm)
      ((dx f).trans (hx e).symm) (by omega) (by omega) (by omega)
  have oddL (e : E) : G.Adj (c e (n-1)) (c e n) := by
    simpa [show n-1+1=n by omega] using (hc e).step (n-1) (by omega)
  have oddR (o : G.girth=2*n+1) (e : E) : G.Adj (c e n) (d e (n-1)) := by
    simpa [d,show m-(n-1)=n+1 by omega] using (hc e).step n (by omega)
  refine ⟨⟨fun e => bits b m (c e), fun e => bits b m (d e), c,d,fun e => c e n,
    fun e i hi => (hc e).step i (by omega),fun e i hi => (rd e).step i (by omega),
    lin,rin,apart,?_,fun _ => oddL,oddR,?_,?_,?_,?_⟩⟩
  · intro even e
    simpa [d,show m-(n-1)=n by omega] using oddL e
  · intro o e f i hi eq
    have len := (((hc e).take (show n ≤ m by omega)).agree
      ((hc f).take (show i ≤ m by omega)) ((hx e).trans (hx f).symm) eq (by omega)).1
    omega
  · intro o e f i hi eq
    have eq' : d e n = d f i := by simpa [d,show m-n=n by omega] using eq
    have len := (((rd e).take (show n ≤ m by omega)).agree
      ((rd f).take (show i ≤ m by omega)) ((dy e).trans (dy f).symm) eq' (by omega)).1
    omega
  · intro o e f eq
    have sep (u v : E) := apart u v (n-1) (n-1) (by omega) (by omega)
    exact shared hd (oddL e).symm (oddR o e)
      (show G.Adj (c e n) (c f (n-1)) by rw [eq]; exact (oddL f).symm)
      (show G.Adj (c e n) (d f (n-1)) by rw [eq]; exact oddR o f)
      (sep e e) (sep e f) (sep f e) (sep f f)
  · intro e f i j hi hj tot le re
    exact distinct e f ((hc e).same (hc f) hm (tot.trans hn)
      ((lin e f i i hi hi).mpr ⟨rfl,le⟩) ((rin e f j j hj hj).mpr ⟨rfl,re⟩)
      ((hx e).trans (hx f).symm) ((hy e).trans (hy f).symm) hg (by omega) (by omega))

end DensePairs.Encoding

namespace DensePairs
open SimpleGraph Encoding

/-- Encode a family of distinct girth-cycle supports containing the same
edge into binary prefixes with the box separation and connector data. -/
theorem encode {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hd : ∀ x, G.degree x=3) (hg : 6 ≤ G.girth) {b : ℕ} (h : DyadicCover.Many G 0 b) :
    ∃ (E : Type) (I : Fintype E), b < @Fintype.card E I ∧
      Nonempty (Forest G (G.girth/2) G.girth E) := by
  obtain ⟨x,y,p,S,_,len,mass,hit⟩ := h
  have edge := Walk.adj_of_length_eq_one len
  have orientS (e : ↥S) : ∃ c : ℕ → V, Line G (G.girth-1) c ∧ c 0=x ∧ c (G.girth-1)=y ∧
      Image (G.girth-1) c = e.val := by
    obtain ⟨⟨C,eq⟩,inside⟩ := hit e e.property
    have xc : x ∈ Set.range C := eq.symm ▸ inside x p.start_mem_support
    have yc : y ∈ Set.range C := eq.symm ▸ inside y p.end_mem_support
    obtain ⟨c,a,u,v,w⟩ := orient (by omega) edge C xc yc
    exact ⟨c,a,u,v,w.trans eq⟩
  choose c hc hx hy he using orientS
  refine ⟨↥S,inferInstance,by simpa using mass,
    make hd hg edge (G.girth-1) (G.girth/2) (by omega) rfl c hc hx hy ?_⟩
  intro e f eq
  exact Subtype.ext ((he e).symm.trans (eq.trans (he f)))

end DensePairs

end

section
/- # Paths with the last point omitted from their recorded supports

Supports of successive paths may be disjoint even when their endpoints are
identified. This convention also includes a length-zero identity path. -/

namespace DensePairs
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def Arc (G : SimpleGraph V) (S : Set V) (x y : V) (m : ℕ) :=
  ∃ f : ℕ → V, f 0=x ∧ f m=y ∧ (∀ i, i < m → f i ∈ S) ∧
    (∀ i j, i < m → j < m → f i=f j → i=j) ∧ ∀ i, i < m → G.Adj (f i) (f (i+1))

lemma Arc.join {S T : Set V} {x y z : V} {m n : ℕ}
    (a : Arc G S x y m) (b : Arc G T y z n) (h : Disjoint S T) :
    Arc G (S ∪ T) x z (m+n) := by
  obtain ⟨f,f0,fm,sf,hf,af⟩ := a
  obtain ⟨g,g0,gn,sg,hg,ag⟩ := b
  let p (i : ℕ) := if i < m then f i else g (i-m)
  have l (i : ℕ) (hi : i ≤ m) : p i=f i := by
    rcases hi.eq_or_lt with rfl|lt
    · simp [p,g0,fm]
    · simp [p,lt]
  have r (i : ℕ) (hi : m ≤ i) : p i=g (i-m) := by simp [p,not_lt.mpr hi]
  refine ⟨p,(l 0 (by omega)).trans f0,by rw [r _ (by omega),Nat.add_sub_cancel_left,gn],?_,?_,?_⟩
  · intro i hi
    by_cases lt : i < m
    · rw [l i lt.le];exact Or.inl (sf i lt)
    · rw [r i (by omega)];exact Or.inr (sg _ (by omega))
  · intro i j hi hj eq
    by_cases a : i < m <;> by_cases b : j < m
    · rw [l i a.le,l j b.le] at eq
      exact hf i j a b eq
    · rw [l i a.le,r j (by omega)] at eq
      exact (Set.disjoint_left.mp h (sf i a) (eq.symm ▸ sg (j-m) (by omega))).elim
    · rw [l j b.le,r i (by omega)] at eq
      exact (Set.disjoint_left.mp h (sf j b) (eq ▸ sg (i-m) (by omega))).elim
    · rw [r i (by omega),r j (by omega)] at eq
      have := hg _ _ (by omega) (by omega) eq
      omega
  · intro i hi
    by_cases lt : i < m
    · rw [l i lt.le,l _ lt];exact af _ lt
    · rw [r i (by omega),r _ (by omega),show i+1-m=i-m+1 by omega]
      exact ag _ (by omega)

end DensePairs

end

section
namespace DensePairs
open SimpleGraph Finset Fin.NatCast
variable {V : Type} {G : SimpleGraph V}

lemma Arc.closed {x : V} {S : Set V} {n : ℕ} (a : Arc G S x x n)
    (hn : 3 ≤ n) : cycleGraph n ⊑ G := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨f,f0,fn,_,hi,ha⟩ := a
  have step (i j : Fin n) (h : (j-i).val=1) : G.Adj (f i.val) (f j.val) := by
    have e : j=i+(⟨1,by omega⟩ : Fin n) := eq_add_of_sub_eq'
      (show j-i=(⟨1,by omega⟩ : Fin n) from Fin.ext h)
    rw [e,Fin.val_add]
    change G.Adj (f i.val) (f ((i.val+1)%n))
    by_cases lt : i.val+1 < n
    · rw [Nat.mod_eq_of_lt lt];exact ha i.val i.isLt
    have hs := ha i.val i.isLt
    rw [show i.val+1=n by omega] at hs
    rwa [show i.val+1=n by omega,Nat.mod_self,f0,← fn]
  refine ⟨⟨⟨fun i => f i.val,?_⟩,?_⟩⟩
  · intro i j e
    exact (cycleGraph_adj'.mp e).elim (fun h => (step j i h).symm) (step i j)
  · exact fun i j e => Fin.ext (hi _ _ i.isLt j.isLt e)

lemma Arc.cycle {k : ℕ} [NeZero k] {S : Fin k → Set V} {x : Fin k → V}
    {m : Fin k → ℕ} {N : ℕ}
    (a : ∀ i, Arc G (S i) (x i) (x (i+1)) (m i))
    (h : Pairwise (fun i j => Disjoint (S i) (S j))) (e : (∑ i,m i) = N)
    (hn : 3 ≤ N) : cycleGraph N ⊑ G := by
  let U (t : ℕ) := {v | ∃ j : Fin k, j.val < t ∧ v ∈ S j}
  have run (t : ℕ) (ht : t ≤ k) : Arc G (U t) (x 0) (x t)
      (∑ j ∈ range t, m (j : Fin k)) := by
    induction t with
    | zero =>
      simp only [Nat.cast_zero,range_zero,sum_empty]
      exact ⟨fun _ => x 0,rfl,rfl,by simp,by simp,by simp⟩
    | succ t ih =>
      have s : (t : Fin k).val=t := by rw [Fin.val_natCast,Nat.mod_eq_of_lt ht]
      have sep : Disjoint (U t) (S t) := by
        apply Set.disjoint_left.mpr
        rintro v ⟨j,lt,mem⟩
        exact Set.disjoint_left.mp (h (show j ≠ (t : Fin k) by omega)) mem
      have hu : U (t+1)=U t ∪ S t := by
        ext v
        constructor
        · rintro ⟨j,lt,hj⟩
          by_cases eq : j.val=t
          · have je : j = (t : Fin k) := Fin.ext (eq.trans s.symm)
            exact .inr (je ▸ hj)
          exact .inl ⟨j,by omega,hj⟩
        · rintro (⟨j,lt,hj⟩|hv)
          · exact ⟨j,by omega,hj⟩
          · exact ⟨t,by omega,hv⟩
      rw [sum_range_succ,Nat.cast_succ,hu]
      exact (ih (by omega)).join (a t) sep
  have finale := run k le_rfl
  have length : (∑ j ∈ range k, m (j : Fin k))=N := by
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => m (j : Fin k)) k]
    simpa only [Fin.cast_val_eq_self] using e
  rw [length,show (k : Fin k)=0 by simp] at finale
  exact finale.closed hn

end DensePairs

end

section
/-
# Walking between two leaves and leaving the tree

Start at a leaf, ascend to the last common prefix, descend the
other branch, and take the first edge out of the tree. The recorded
support contains both leaves and consists of vertices sharing the
prefix at depth n/32. In odd girth one more edge is needed to reach
the leaf on the opposite side.
-/
namespace DensePairs
open SimpleGraph
variable {V E : Type} {G : SimpleGraph V} {n g : ℕ}

def canopy (n : ℕ) (X : E → ℕ → V) (l : E → Word) (b : E) : Set V :=
  {v | ∃ e i, n/32 ≤ i ∧ i<n ∧ Agree (n/32) (l e) (l b) ∧ v=X e i}

def bend (n g : ℕ) (mid : E → V) (b : E) : Set V :=
  {v | g=2*n+1 ∧ v=mid b}

lemma canopy_apart (X : E → ℕ → V) (l : E → Word)
    (he : ∀ a b i j, i<n → j<n → (X a i = X b j ↔ i=j ∧ Agree i (l a) (l b)))
    {a b : E} (h : ¬ Agree (n/32) (l a) (l b)) :
    Disjoint (canopy n X l a) (canopy n X l b) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e,i,lo,hi,ea,rfl⟩ ⟨f,j,_,hj,fb,eq⟩
  exact h (ea.symm.trans ((((he _ _ _ _ hi hj).mp eq).2.mono lo).trans fb))

lemma canopy_bend (X : E → ℕ → V) (l : E → Word) (mid : E → V)
    (h : g=2*n+1 → ∀ e f i, i<n → mid e ≠ X f i) (a b : E) :
    Disjoint (canopy n X l a) (bend n g mid b) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e,i,_,hi,_,rfl⟩ ⟨hg,eq⟩
  exact h hg _ _ _ hi eq.symm

def wing (n g : ℕ) (X : E → ℕ → V) (l : E → Word) (mid : E → V) (b : E) :=
  canopy n X l b ∪ bend n g mid b

lemma fork_arc (X : E → ℕ → V) (l : E → Word)
    (step : ∀ a i, i+1<n → G.Adj (X a i) (X a (i+1)))
    (eq : ∀ a b i j, i<n → j<n → (X a i = X b j ↔ i=j ∧ Agree i (l a) (l b)))
    {a b : E} {d : ℕ} {y : V} (hd : n/32 ≤ d ∧ d+1 < n)
    (ab : Agree d (l a) (l b)) (ne : l a d ≠ l b d) (edge : G.Adj (X b (n-1)) y) :
    Arc G (canopy n X l b) (X a (n-1)) y (2*(n-1-d)+1) := by
  let t := n-1-d
  have dt : d+t=n-1 := by dsimp [t]; omega
  have ht : 0<t := by dsimp [t]; omega
  let f (i : ℕ) := if i<t then X a (n-1-i) else if i≤2*t then X b (d+(i-t)) else y
  have asc (i) (hi : i ≤ t) : f i = X a (n-1-i) := by
    rcases hi.eq_or_lt with rfl|lt
    · have e := (eq a b d d (by omega) (by omega)).mpr ⟨rfl,ab⟩
      simp [f,show t≤2*t by omega,show n-1-t=d by omega,e]
    · simp [f,lt]
  have desc (i) (hi : t ≤ i) (hj : i ≤ 2*t) : f i = X b (d+(i-t)) := by
    simp [f,not_lt.mpr hi,hj]
  have finish : f (2*t+1) = y := by simp [f,show ¬2*t+1<t by omega]
  have cross (i j) (hi : i<t) (hj : t≤j) (hj' : j≤2*t) (e : f i=f j) : False := by
    rw [asc i hi.le,desc j hj hj'] at e
    have h := (eq _ _ _ _ (by omega) (by omega)).mp e
    exact ne (h.2 d (by omega))
  refine ⟨f,by rw [asc _ (by omega),Nat.sub_zero],finish,?_,?_,?_⟩
  · intro i hi
    by_cases h : i<t
    · exact ⟨a,_,by omega,by omega,ab.mono hd.1,asc i h.le⟩
    · exact ⟨b,_,by omega,by omega,Agree.refl _ _,desc i (by omega) (by omega)⟩
  · intro i j hi hj e
    by_cases h : i<t <;> by_cases h' : j<t
    · rw [asc i h.le,asc j h'.le] at e
      have := ((eq _ _ _ _ (by omega) (by omega)).mp e).1
      omega
    · exact (cross i j h (by omega) (by omega) e).elim
    · exact (cross j i h' (by omega) (by omega) e.symm).elim
    · rw [desc i (by omega) (by omega),desc j (by omega) (by omega)] at e
      have := ((eq _ _ _ _ (by omega) (by omega)).mp e).1
      omega
  · intro i hi
    by_cases h : i<t
    · rw [asc i h.le,asc (i+1) h,show n-1-i=n-1-(i+1)+1 by omega]
      exact (step _ _ (by omega)).symm
    by_cases h' : i=2*t
    · rw [h',finish,desc _ (by omega) (by omega),show d+(2*t-t)=n-1 by omega]
      exact edge
    · rw [desc i (by omega) (by omega),desc (i+1) (by omega) (by omega),
        show d+(i+1-t)=d+(i-t)+1 by omega]
      exact step _ _ (by omega)

lemma wing_arc (X Y : E → ℕ → V) (l : E → Word) (mid : E → V)
    (step : ∀ a i, i+1<n → G.Adj (X a i) (X a (i+1)))
    (eq : ∀ a b i j, i<n → j<n → (X a i = X b j ↔ i=j ∧ Agree i (l a) (l b)))
    (ev : g=2*n → ∀ e, G.Adj (X e (n-1)) (Y e (n-1)))
    (oa : g=2*n+1 → ∀ e, G.Adj (X e (n-1)) (mid e))
    (ob : g=2*n+1 → ∀ e, G.Adj (mid e) (Y e (n-1)))
    (om : g=2*n+1 → ∀ e f i, i<n → mid e ≠ X f i)
    (hg : g=2*n ∨ g=2*n+1)
    {a b : E} {d : ℕ} (hd : n/32 ≤ d ∧ d+1 < n)
    (ab : Agree d (l a) (l b)) (ne : l a d ≠ l b d) :
    Arc G (wing n g X l mid b) (X a (n-1)) (Y b (n-1)) (g-1-2*d) := by
  have dis := canopy_bend X l mid om b b
  rcases hg with h|h
  · have first := fork_arc X l step eq hd ab ne (ev h b)
    have tail : Arc G (bend n g mid b) (Y b (n-1)) (Y b (n-1)) 0 :=
      ⟨fun _ => Y b (n-1),rfl,rfl,by simp,by simp,by simp⟩
    rw [show g-1-2*d = 2*(n-1-d)+1+0 by omega]
    exact first.join tail dis
  · have first := fork_arc X l step eq hd ab ne (oa h b)
    have tail : Arc G (bend n g mid b) (mid b) (Y b (n-1)) 1 := by
      refine ⟨fun i => if i=0 then mid b else Y b (n-1),rfl,rfl,?_,?_,?_⟩
      · intro i hi
        have : i=0 := by omega
        exact ⟨h,if_pos this⟩
      · intro i j hi hj _
        omega
      · intro i hi
        rw [show i=0 by omega]
        exact ob h b
    rw [show g-1-2*d = 2*(n-1-d)+1+1 by omega]
    exact first.join tail dis

end DensePairs

end

section
/-
# Distinct rows and columns have disjoint supports

Use the false-false witness on the diagonal, and the true-true witness
one row beyond the diagonal. A shared middle point in odd girth would
force equal leaves on at least one side. Those leaves determine the
row or column as well as its requested bit.
-/
namespace DensePairs
open SimpleGraph
variable {V E : Type} {G : SimpleGraph V} {n g k T : ℕ}

lemma unions_apart {a b c d : Set V}
    (ac : Disjoint a c) (ad : Disjoint a d)
    (bc : Disjoint b c) (bd : Disjoint b d) : Disjoint (a ∪ b) (c ∪ d) := by
  rw [Set.disjoint_left]
  rintro v (h|h) (e|e)
  · exact Set.disjoint_left.mp ac h e
  · exact Set.disjoint_left.mp ad h e
  · exact Set.disjoint_left.mp bc h e
  · exact Set.disjoint_left.mp bd h e

namespace Forest
variable (S : Forest G n g E) (P : Pattern S.l S.r n k T)

lemma left_leaf {i i' j j' : Fin k} {a b : Bool}
    (h : S.left (P.w i j a a) (n-1) = S.left (P.w i' j' b b) (n-1)) :
    i=i' ∧ a=b := by
  have hd := P.row_depth i
  have e := ((S.left_eq _ _ _ _ (by omega) (by omega)).mp h).2
  have he : i=i' := by
    by_contra hn
    exact P.row_diff _ _ _ _ _ _ _ _ hn (e.mono (by omega))
  subst i'
  have eb := e (P.rows i) (by omega)
  rw [P.row_bit,P.row_bit] at eb
  exact ⟨rfl,eb⟩

lemma right_leaf {i i' j j' : Fin k} {a b : Bool}
    (h : S.right (P.w i j a a) (n-1) = S.right (P.w i' j' b b) (n-1)) :
    j=j' ∧ a=b := by
  have hd := P.col_depth j
  have e := ((S.right_eq _ _ _ _ (by omega) (by omega)).mp h).2
  have he : j=j' := by
    by_contra hn
    exact P.col_diff _ _ _ _ _ _ _ _ hn (e.mono (by omega))
  subst j'
  have eb := e (P.cols j) (by omega)
  rw [P.col_bit,P.col_bit] at eb
  exact ⟨rfl,eb⟩

lemma mid_forces {i i' j j' : Fin k} {a b : Bool}
    (hg : g=2*n+1) (h : S.mid (P.w i j a a) = S.mid (P.w i' j' b b)) :
    (i=i' ∧ a=b) ∨ (j=j' ∧ a=b) := by
  exact (S.mid_sep hg _ _ h).imp (S.left_leaf P) (S.right_leaf P)

def west (i : Fin k) := P.w i i false false
def east [NeZero k] (i : Fin k) := P.w (i+1) i true true

def rowSupport (i : Fin k) := wing n g S.left S.l S.mid (S.west P i)
def colSupport [NeZero k] (i : Fin k) := wing n g S.right S.r S.mid (S.east P i)

lemma row_disjoint {i j : Fin k} (ne : i ≠ j) :
    Disjoint (S.rowSupport P i) (S.rowSupport P j) := by
  apply unions_apart
  · exact canopy_apart _ _ S.left_eq (P.row_diff _ _ _ _ _ _ _ _ ne)
  · exact canopy_bend _ _ _ S.mid_left _ _
  · exact (canopy_bend _ _ _ S.mid_left _ _).symm
  · rw [Set.disjoint_left]
    rintro _ ⟨hg,rfl⟩ ⟨_,e⟩
    exact ne ((S.mid_forces P hg e).elim And.left And.left)

variable [NeZero k]

lemma col_disjoint {i j : Fin k} (ne : i ≠ j) :
    Disjoint (S.colSupport P i) (S.colSupport P j) := by
  apply unions_apart
  · exact canopy_apart _ _ S.right_eq (P.col_diff _ _ _ _ _ _ _ _ ne)
  · exact canopy_bend _ _ _ S.mid_right _ _
  · exact (canopy_bend _ _ _ S.mid_right _ _).symm
  · rw [Set.disjoint_left]
    rintro _ ⟨hg,rfl⟩ ⟨_,e⟩
    rcases S.mid_forces P hg e with h|h
    · exact ne (add_right_cancel h.1)
    · exact ne h.1

lemma sides_disjoint (i j : Fin k) :
    Disjoint (S.rowSupport P i) (S.colSupport P j) := by
  apply unions_apart
  · rw [Set.disjoint_left]
    rintro _ ⟨e,u,_,hu,_,rfl⟩ ⟨f,v,_,hv,_,eq⟩
    exact S.apart e f u v hu hv eq
  · exact canopy_bend _ _ _ S.mid_left _ _
  · exact (canopy_bend _ _ _ S.mid_right _ _).symm
  · rw [Set.disjoint_left]
    rintro _ ⟨hg,rfl⟩ ⟨_,e⟩
    exact Bool.false_ne_true ((S.mid_forces P hg e).elim And.right And.right)

theorem sectors_disjoint :
    Pairwise (fun i j => Disjoint (S.rowSupport P i ∪ S.colSupport P i)
      (S.rowSupport P j ∪ S.colSupport P j)) := by
  intro i j ne
  exact unions_apart (S.row_disjoint P ne) (S.sides_disjoint P _ _)
    (S.sides_disjoint P _ _).symm (S.col_disjoint P ne)

end Forest
end DensePairs

end

section
/-
# A cycle of the prescribed power-of-two length

Row i starts at the left leaf coming from column i-1. It visits
the diagonal witness and crosses to its right leaf. Column i then
visits the next off-diagonal witness and crosses back, ending at the
start of row i+1. The two parts have respective lengths g-1 minus
twice their prescribed row or column depth.
-/
namespace DensePairs.Forest
open SimpleGraph
variable {V E : Type} {G : SimpleGraph V} {n g k T h : ℕ}
variable (S : Forest G n g E) (P : Pattern S.l S.r n k T)

section
variable [NeZero k]

def startVertex (i : Fin k) := S.left (P.w i (i-1) true true) (n-1)

lemma row_arc (hg : g=2*n ∨ g=2*n+1) (i : Fin k) :
    Arc G (S.rowSupport P i) (S.startVertex P i) (S.right (S.west P i) (n-1))
      (g-1-2*P.rows i) := by
  apply wing_arc S.left S.right S.l S.mid S.left_step S.left_eq
    S.even_join S.odd_left S.odd_right S.mid_left hg (P.row_depth i)
  · exact P.row i (i-1) i true true false false
  · unfold west
    rw [P.row_bit,P.row_bit]
    decide

lemma col_arc (hg : g=2*n ∨ g=2*n+1) (i : Fin k) :
    Arc G (S.colSupport P i) (S.right (S.west P i) (n-1)) (S.startVertex P (i+1))
      (g-1-2*P.cols i) := by
  rw [startVertex,add_sub_cancel_right]
  apply wing_arc S.right S.left S.r S.mid S.right_step S.right_eq
    (fun he e => (S.even_join he e).symm) (fun ho e => (S.odd_right ho e).symm)
    (fun ho e => (S.odd_left ho e).symm) S.mid_right hg (P.col_depth i)
  · exact P.col i i (i+1) false false true true
  · unfold west east
    rw [P.col_bit,P.col_bit]
    decide

end

def sectorLength (i : Fin k) := (g-1-2*P.rows i)+(g-1-2*P.cols i)

lemma length_sum (hg : g=2*n ∨ g=2*n+1) :
    (∑ i, S.sectorLength P i) + 2*T = 2*k*(g-1) := by
  conv_lhs => rhs; rw [← P.total]
  rw [Nat.mul_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin k, 2*(g-1) := by
      apply Finset.sum_congr rfl
      intro i _
      have r := P.row_depth i
      have c := P.col_depth i
      unfold sectorLength
      omega
    _ = _ := by simp [Nat.mul_comm,Nat.mul_left_comm]

include S P in
theorem lift (hk : 2 ≤ k) (hg : g=2*n ∨ g=2*n+1) (hh : 2 ≤ h)
    (hz : 2^h + 2*T = 2*k*(g-1)) : cycleGraph (2^h) ⊑ G := by
  let : NeZero k := ⟨by omega⟩
  have hn : 3 ≤ 2^h := le_trans (show 3 ≤ 2^2 by decide) (Nat.pow_le_pow_right (by decide) hh)
  have eq := Nat.add_right_cancel ((S.length_sum P hg).trans hz.symm)
  exact Arc.cycle (fun i => (S.row_arc P hg i).join (S.col_arc P hg i)
    (S.sides_disjoint P i i)) (S.sectors_disjoint P) eq hn

end DensePairs.Forest

end

section
open SimpleGraph

/-- Dense intersections alone suffice. The bound applies to any family of
distinct shortest-cycle supports through a common edge. -/
theorem cubic_dyadic_of_dense_edge {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3)
    {d : ℕ} (large : 200*d+600 ≤ G.girth/2)
    (many : DyadicCover.Many G 0 (2^(G.girth/2-d))) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨E,I,mass,⟨F⟩⟩ := DensePairs.encode hd (by omega) many
  obtain ⟨k,T,h,hk,_,hh,hz,⟨P⟩⟩ := DensePairs.pattern rfl large F.l F.r F.sep mass
  exact ⟨h,hh,F.lift P hk (by omega) hh hz⟩

/-- No symmetry, coloring, connectivity or load restriction. -/
theorem cubic_dyadic_of_girth_cover {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3) (large : 23600 ≤ G.girth)
    (every : ∀ x, ∃ C : (cycleGraph G.girth).Copy G, x ∈ Set.range C) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  rcases cubic_dyadic_or_dense_overlap G hd (by omega) every (t:=0)
    (h:=G.girth/2-(3*Nat.clog 2 (G.girth/2)+14))
    (by have := DensePairs.log_room (show 11800 ≤ G.girth/2 by omega); omega) with h|many
  · exact h
  · exact cubic_dyadic_of_dense_edge G hd (DensePairs.log_room (by omega)) many

/-- Even vertices far from all shortest cycles can be allowed.
The radius can grow linearly with the girth. -/
theorem cubic_dyadic_of_near_cover {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3) {r : ℕ}
    (room : 400*r+800*Nat.clog 2 (G.girth/2)+4200 ≤ G.girth/2)
    (near : ∀ x, ∃ y, G.Reachable x y ∧ G.dist x y ≤ r ∧
      ∃ C : (cycleGraph G.girth).Copy G, y ∈ Set.range C) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  let d := 2*r+4*Nat.clog 2 (G.girth/2)+18
  rcases cubic_dyadic_or_dense_near G hd (by omega) near
    (h:=G.girth/2-d) (by unfold d; omega) with h|many
  · exact h
  · exact cubic_dyadic_of_dense_edge G hd (d:=d) (by unfold d; omega) many

theorem cubic_dyadic_of_near_cover_explicit {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3) (large : 68000 ≤ G.girth)
    (near : ∀ x, ∃ y, G.Reachable x y ∧ G.dist x y ≤ G.girth/1600 ∧
      ∃ C : (cycleGraph G.girth).Copy G, y ∈ Set.range C) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  have := DensePairs.ball_room (n:=G.girth/2) (r:=G.girth/1600) (by omega) (by omega)
  exact cubic_dyadic_of_near_cover G hd (by omega) near

/-- An explicit bound on the number of shortest-cycle supports per edge. -/
theorem cubic_sparse_edge {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3) (large : 1200 ≤ G.girth)
    (no : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (x y : V) (adj : G.Adj x y) (S : Finset (Set V))
    (cycles : ∀ A ∈ S, x ∈ A ∧ y ∈ A ∧
      ∃ C : (cycleGraph G.girth).Copy G, Set.range C = A) :
    S.card ≤ 2^(G.girth/2-(G.girth/2-600)/200) := by
  by_contra! many
  apply no
  apply cubic_dyadic_of_dense_edge G hd (d:=(G.girth/2-600)/200) (by omega)
  refine ⟨x,y,adj.toWalk,S,adj.isPath_toWalk,rfl,many,?_⟩
  intro A hA
  obtain ⟨hx,hy,C⟩ := cycles A hA
  refine ⟨C,?_⟩
  simpa using And.intro hx hy

end

section
/-
# Separating a family of candidate shortest-cycle supports

By @janusnode. A finite set system cannot realize vertex loads in [1,L]
precisely when it admits a dual obstruction. The direction proved here
constructs the obstruction by separating the load cone from the box.
-/

namespace CycleDual
open scoped Classical
open Finset

variable {V I : Type} [Fintype V] [Fintype I]

/-- Add all the weights incident to each vertex. -/
noncomputable def incidence (A : I → Set V) : (I → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun w x := ∑ i with x ∈ A i, w i
  map_add' u v := by ext x; simp [sum_add_distrib]
  map_smul' r w := by ext x; simp [mul_sum]

omit [Fintype V] in
/-- A bounded load vector has a bounded preimage. We may set the weights
of empty sets to zero, while each remaining weight is bounded by a load
at any one of its vertices. -/
lemma bounded (A : I → Set V) (w : I → ℝ) (hw : 0 ≤ w)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ x, incidence A w x ≤ B) :
    incidence A w ∈ incidence A '' Set.Icc 0 (fun _ : I => B) := by
  let u (i : I) := if (A i).Nonempty then w i else 0
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · intro i
    change 0 ≤ u i
    unfold u
    split
    · exact hw i
    · exact le_rfl
  · intro i
    change u i ≤ B
    unfold u
    split
    · next h =>
        obtain ⟨x,hx⟩ := h
        exact le_trans (single_le_sum (f := w) (fun j _ => hw j)
          (mem_filter.mpr ⟨mem_univ i,hx⟩)) (bound x)
    · exact hB
  · ext x
    change (∑ i with x ∈ A i, u i) = ∑ i with x ∈ A i, w i
    refine sum_congr rfl fun i hi => ?_
    exact if_pos ⟨x,(mem_filter.mp hi).2⟩

/-- The image of the nonnegative orthant is closed. For every bound B it
is contained in the union of the image of the compact weight box and the
finitely many closed regions where some coordinate is at least B. -/
lemma closed (A : I → Set V) :
    IsClosed (incidence A '' Set.Ici 0) := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  obtain ⟨B,hB,hzB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, z x < B := by
    obtain ⟨b,hb⟩ := (Set.finite_range z).bddAbove
    exact ⟨max b 0 + 1,by positivity,fun x =>
      lt_of_le_of_lt ((hb (Set.mem_range_self x)).trans (le_max_left b 0)) (by linarith)⟩
  let K := incidence A '' Set.Icc 0 (fun _ : I => B)
  let H := ⋃ x : V, {y : V → ℝ | B ≤ y x}
  have hK : IsClosed K := (isCompact_Icc.image (incidence A).continuous_of_finiteDimensional).isClosed
  have hH : IsClosed H := isClosed_iUnion_of_finite fun x =>
    isClosed_le continuous_const (continuous_apply x)
  have sub : incidence A '' Set.Ici 0 ⊆ K ∪ H := by
    rintro _ ⟨w,hw,rfl⟩
    by_cases e : ∃ x, B ≤ incidence A w x
    · obtain ⟨x,hx⟩ := e
      exact Or.inr (Set.mem_iUnion.mpr ⟨x,hx⟩)
    · exact Or.inl (bounded A w hw B hB fun x => le_of_not_ge fun h => e ⟨x,h⟩)
  rcases closure_minimal sub (hK.union hH) hz with hk|hh
  · obtain ⟨w,hw,rfl⟩ := hk
    exact ⟨w,hw.1,rfl⟩
  · obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hh
    exact (not_le.mpr (hzB x) hx).elim

/-- Write a linear separator in vertex coordinates. -/
lemma coeff (f : StrongDual ℝ (V → ℝ)) (u : V → ℝ) :
    f u = ∑ x, u x * f (Pi.single x 1) := by
  have rep : u = ∑ x, u x • (Pi.single x 1 : V → ℝ) := by
    ext y
    rw [Finset.sum_apply, sum_eq_single y]
    · simp
    · intro x _ ne
      simp [ne.symm]
    · simp
  calc
    f u = f (∑ x, u x • (Pi.single x 1 : V → ℝ)) := congrArg f rep
    _ = _ := by simp [map_sum]

omit [Fintype V] in
lemma column (A : I → Set V) (i : I) (x : V) :
    incidence A (Pi.single i 1) x = if x ∈ A i then 1 else 0 := by
  change (∑ j with x ∈ A j, (Pi.single i 1 : I → ℝ) j) = _
  simp [Pi.single_apply]

/-- A functional bounded above on the load cone is nonpositive on every
incidence column, because that column can be scaled by any positive real. -/
lemma nonpos (A : I → Set V) (f : StrongDual ℝ (V → ℝ)) (u : ℝ) (hu : 0 < u)
    (hf : ∀ a ∈ incidence A '' Set.Ici 0, f a < u) (i : I) :
    (∑ x ∈ (A i).toFinset, f (Pi.single x 1)) ≤ 0 := by
  let w : I → ℝ := Pi.single i 1
  have eval : f (incidence A w) = ∑ x ∈ (A i).toFinset, f (Pi.single x 1) := by
    have ident : (A i).toFinset = univ.filter (fun x => x ∈ A i) := by ext; simp
    rw [coeff,ident,sum_filter]
    simp [w,column,ite_mul]
  rw [← eval]
  by_contra! pos
  let t := u / f (incidence A w)
  have ht : 0 ≤ t := (div_pos hu pos).le
  have hw : 0 ≤ w := by
    intro j
    change 0 ≤ w j
    simp [w,Pi.single_apply]
    split <;> norm_num
  have e := hf _ ⟨t • w,smul_nonneg ht hw,rfl⟩
  rw [map_smul,map_smul,smul_eq_mul,div_mul_cancel₀ u pos.ne'] at e
  exact lt_irrefl _ e

/-- The absence of a bounded cover has a nonnegative dual certificate.
Every set collects at least as much q as p, although the total p exceeds
L times the total q. -/
theorem separate (A : I → Set V) (L : ℝ) (hL : 1 ≤ L)
    (bad : ¬ ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ x : V,
      1 ≤ (∑ i with x ∈ A i, w i) ∧ (∑ i with x ∈ A i, w i) ≤ L) :
    ∃ p q : V → ℝ, (∀ x, 0 ≤ p x) ∧ (∀ x, 0 ≤ q x) ∧
      L * (∑ x, q x) < (∑ x, p x) ∧
      ∀ i, (∑ x ∈ (A i).toFinset, p x) ≤ ∑ x ∈ (A i).toFinset, q x := by
  let B := Set.Icc (fun _ : V => (1 : ℝ)) (fun _ => L)
  have disj : Disjoint (incidence A '' Set.Ici 0) B := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,hw,rfl⟩ h
    exact bad ⟨w,hw,fun x => ⟨h.1 x,h.2 x⟩⟩
  obtain ⟨f,u,v,hf,hu,hv⟩ := geometric_hahn_banach_closed_compact
    ((convex_Ici _).linear_image _) (closed A) (convex_Icc _ _) isCompact_Icc disj
  have up : 0 < u := by simpa using hf _ ⟨0,Set.self_mem_Ici,rfl⟩
  let d := fun x => f (Pi.single x 1)
  let p := fun x => max (d x) 0
  let q := fun x => max (-d x) 0
  let z := fun x => if 0 ≤ d x then (1 : ℝ) else L
  have hz : z ∈ B := by
    constructor <;> intro x
    · change 1 ≤ z x
      unfold z
      split <;> simp [hL]
    · change z x ≤ L
      unfold z
      split <;> simp [hL]
  refine ⟨p,q,fun _ => le_max_right _ _,fun _ => le_max_right _ _,?_,?_⟩
  · have pos := (up.trans hu).trans (hv z hz)
    have value (x) : z x * d x = p x - L * q x := by
      by_cases h : 0 ≤ d x
      · simp [z,p,q,h]
      · have hn := le_of_not_ge h
        simp [z,p,q,h,max_eq_right hn,max_eq_left (neg_nonneg.mpr hn)]
    rw [coeff] at pos
    change 0 < ∑ x, z x * d x at pos
    simp_rw [value] at pos
    rwa [sum_sub_distrib,← mul_sum,sub_pos] at pos
  · intro i
    have value (x) : d x = p x - q x := by
      rcases le_total 0 (d x) with h|h
      · simp [p,q,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
      · simp [p,q,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    have le := nonpos A f u up hf i
    change (∑ x ∈ (A i).toFinset, d x) ≤ 0 at le
    simp_rw [value] at le
    rwa [sum_sub_distrib,sub_nonpos] at le

end CycleDual

end

section
namespace CycleDual
open Finset MeasureTheory
open scoped Classical

variable {V I : Type} [Fintype V]

noncomputable def layer (p : V → ℝ) (t : ℝ) : Finset V :=
  univ.filter fun x => t ∈ Set.Ioc 0 (p x)

lemma layer_integral (p : V → ℝ) (hp : ∀ x, 0 ≤ p x) :
    Integrable (fun t => ((layer p t).card : ℝ)) ∧
    (∫ t, ((layer p t).card : ℝ)) = ∑ x, p x := by
  let f (i : V) := (Set.Ioc 0 (p i)).indicator (fun _ => (1 : ℝ))
  have int (x : V) (_ : x ∈ univ) : Integrable (f x) := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have eq : (fun t => ((layer p t).card : ℝ)) = fun t => ∑ x, f x t := by
    funext t
    simp [f,Set.indicator,layer]
  rw [eq,integral_finsetSum univ int]
  refine ⟨integrable_finsetSum univ int, sum_congr rfl ?_⟩
  intro x _
  simp [f,integral_indicator measurableSet_Ioc,Real.volume_real_Ioc,hp x]

/-- If the prices separate, a single level gives an unweighted obstruction.
Every member meeting A meets B, but B is too small in proportion to A. -/
theorem extract (S : I → Set V) {g : ℕ} (hg : 0 < g)
    (size : ∀ i, (S i).toFinset.card = g)
    {L : ℝ} (p q : V → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (gap : L * (∑ x, q x) < (∑ x, p x))
    (cap : ∀ i, (∑ x ∈ (S i).toFinset, p x) ≤ ∑ x ∈ (S i).toFinset, q x) :
    ∃ A B : Finset V, L * B.card < (g:ℝ) * A.card ∧
      ∀ i, (∃ x ∈ A, x ∈ S i) → ∃ y ∈ B, y ∈ S i := by
  have pos : (0:ℝ) < g := by exact_mod_cast hg
  let cost (x : V) := (g:ℝ) * q x
  have ex : ∃ t : ℝ, L * (layer cost t).card < (g:ℝ) * (layer p t).card := by
    by_contra! h
    obtain ⟨ia,ea⟩ := layer_integral p hp
    obtain ⟨ib,eb⟩ := layer_integral cost (fun x => mul_nonneg pos.le (hq x))
    have ineq := integral_mono (ia.const_mul (g:ℝ)) (ib.const_mul L) h
    rw [integral_const_mul,integral_const_mul,ea,eb] at ineq
    unfold cost at ineq
    rw [← mul_sum,mul_left_comm L] at ineq
    exact (not_lt_of_ge ineq) (mul_lt_mul_of_pos_left gap pos)
  obtain ⟨t,ht⟩ := ex
  refine ⟨layer p t,layer cost t,ht,?_⟩
  rintro i ⟨x,hx,mem⟩
  obtain ⟨low,high⟩ := (mem_filter.mp hx).2
  by_contra! no
  have bnd : (∑ y ∈ (S i).toFinset, cost y) < ∑ _y ∈ (S i).toFinset, t := by
    apply sum_lt_sum_of_nonempty (card_pos.mp (by rw [size]; exact hg))
    intro y hy
    exact lt_of_not_ge fun h => no y (mem_filter.mpr ⟨mem_univ _,low,h⟩) (Set.mem_toFinset.mp hy)
  unfold cost at bnd
  rw [← mul_sum,sum_const,size,nsmul_eq_mul] at bnd
  have upper := lt_of_mul_lt_mul_left bnd pos.le
  have lower := single_le_sum (f:=p) (fun z _ => hp z) ((Set.mem_toFinset).mpr mem)
  exact (not_lt_of_ge (high.trans (lower.trans (cap i)))) upper

end CycleDual

end

section
namespace CycleDual
open Finset
open scoped Classical

/-- A disjoint pair of sets with a large cardinality ratio. -/
lemma imbalance {V I : Type} [Fintype V] (S : I → Set V) {g k : ℕ}
    (hg : 0 < g) (size : ∀ i, (S i).toFinset.card = g)
    (p q : V → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (gap : ((g:ℝ)*(k+1)) * (∑ x, q x) < (∑ x, p x))
    (cap : ∀ i, (∑ x ∈ (S i).toFinset, p x) ≤ ∑ x ∈ (S i).toFinset, q x) :
    ∃ A B : Finset V, Disjoint A B ∧ k * B.card < A.card ∧
      ∀ i, (∃ x ∈ A, x ∈ S i) → ∃ y ∈ B, y ∈ S i := by
  obtain ⟨A,B,lt,hit⟩ := extract S hg size p q hp hq gap cap
  rw [mul_assoc] at lt
  have h : (k+1) * B.card < A.card := by
    exact_mod_cast (lt_of_mul_lt_mul_left lt (Nat.cast_nonneg g))
  refine ⟨A \ B,B,sdiff_disjoint,?_,?_⟩
  · have := le_card_sdiff B A
    rw [add_mul,one_mul] at h
    omega
  rintro i ⟨x,hx,h⟩
  exact hit i ⟨x,(mem_sdiff.mp hx).1,h⟩

private lemma polynomial {t : ℕ} (base : 40 ≤ t) :
    450*(2*t+1)^3*(4*t+3)+16*(2*t+2) < 2^(t-4) := by
  induction t, base using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [show t+1-4=t-4+1 by omega,pow_succ]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ht
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2))
    ring_nf
    omega

/-- Numerical margin for a factor of two raised to a quarter of the girth. -/
lemma margin {g n : ℕ} (half : n=g/2) (large : 160 ≤ g) :
    450*n*n*n*(g*(2^(g/4)+1)) + 16*(n+1) < 2^(n-3) := by
  let t := g/4
  have ht : 40 ≤ t := by unfold t; omega
  have le : n ≤ 2*t+1 := by unfold t; omega
  have gl : g ≤ 4*t+3 := by unfold t; omega
  have pos : 0 < 2^t := by positivity
  have room := polynomial ht
  calc
    _ ≤ 450*(2*t+1)^3*(4*t+3)*2^(t+1) + 16*(2*t+2)*2^(t+1) := by
      apply Nat.add_le_add
      · rw [← mul_assoc,show 450*n*n*n=450*n^3 by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left le 3)) gl) (by rw [pow_succ]; change 2^t+1 ≤ _; omega)
      · exact (Nat.mul_le_mul_left _ (show n+1 ≤ 2*t+2 by omega)).trans
          (Nat.le_mul_of_pos_right _ (by positivity))
    _ < 2^(t-4)*2^(t+1) := by
      rw [← add_mul]
      exact Nat.mul_lt_mul_of_pos_right room (by positivity)
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold t; omega)

end CycleDual

end

section
open SimpleGraph Finset
open scoped Classical

lemma CycleDual.assign_or_hit {V I : Type} [Fintype V] [Fintype I] (S : I → Set V)
    {g k : ℕ} (hg : 0 < g) (size : ∀ i, (S i).ncard = g) :
    (∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ x : V,
      1 ≤ (∑ i with x ∈ S i, w i) ∧ (∑ i with x ∈ S i, w i) ≤ (g:ℝ)*(k+1)) ∨
    ∃ A B : Finset V, Disjoint A B ∧ k * B.card < A.card ∧
      ∀ i, (∃ x ∈ A, x ∈ S i) → ∃ y ∈ B, y ∈ S i := by
  apply or_iff_not_imp_left.mpr
  intro weights
  have big : 1 ≤ (g:ℝ)*(k+1) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg) (by simp)
  obtain ⟨p,q,hp,hq,gap,cap⟩ := CycleDual.separate S _ big weights
  exact CycleDual.imbalance S hg (fun i => (Set.ncard_eq_toFinset_card' _).symm.trans (size i))
    p q hp hq gap cap

/-- A quantitative alternative for an arbitrary load ratio. -/
theorem cubic_dyadic_or_blocker_general {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3) (large : 48 ≤ G.girth)
    (m : ℕ) (room : 450*(G.girth/2)^3 * (G.girth*(m+1)) +
        16*(G.girth/2+1) < 2^(G.girth/2-3)) :
    (∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) ∨
    ∃ A B : Finset V, Disjoint A B ∧ m * B.card < A.card ∧
      ∀ C : (cycleGraph G.girth).Copy G, (∃ x ∈ A, x ∈ Set.range C) →
        ∃ y ∈ B, y ∈ Set.range C := by
  let I := {A : Set V // ∃ C : (cycleGraph G.girth).Copy G, Set.range C = A}
  let : Fintype I := Fintype.ofFinite I
  choose f hf using fun i : I => i.property
  let S : I → Set V := fun i => Set.range (f i)
  let L : ℝ := G.girth*((m:ℝ)+1)
  have pos : (1:ℝ) ≤ G.girth := by exact_mod_cast (show 1 ≤ G.girth by omega)
  have big : 1 ≤ L := one_le_mul_of_one_le_of_one_le pos (by linarith [show (0:ℝ) ≤ m by positivity])
  have size (i : I) : (S i).ncard = G.girth := by
    have inj : Function.Injective (fun j => f i j) := (f i).injective
    simpa only [Nat.card_fin] using Set.ncard_range_of_injective inj
  rcases CycleDual.assign_or_hit S (k:=m)
    (by omega : 0 < G.girth) size with ⟨w,hw,mass⟩|⟨A,B,dis,lt,hit⟩
  · left
    apply cubic_large_girth_of_weighted_cover G hd (by omega) f w hw zero_lt_one big
    · unfold DyadicCover.RoomR L
      rw [mul_one,mul_one]
      rw [show 450*(G.girth/2)^3 = 450*(G.girth/2)*(G.girth/2)*(G.girth/2) by ring] at room
      exact_mod_cast room
    · intro x
      simpa only [S,Set.mem_Icc,sum_filter,L] using mass x
  right
  refine ⟨A,B,dis,lt,?_⟩
  intro C
  let i : I := ⟨Set.range C,C,rfl⟩
  have eq : S i = Set.range C := hf i
  rw [← eq]
  exact hit i

/-- A purely combinatorial obstruction. A cubic counterexample of girth at least
160 has disjoint sets A, B with over 2^(girth/4) times as many vertices in A.
Every shortest cycle through any vertex of A must pass through B. -/
theorem cubic_dyadic_or_blocker {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3) (large : 160 ≤ G.girth) :
    (∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) ∨
    ∃ A B : Finset V, Disjoint A B ∧ 2^(G.girth/4) * B.card < A.card ∧
      ∀ C : (cycleGraph G.girth).Copy G, (∃ x ∈ A, x ∈ Set.range C) →
        ∃ y ∈ B, y ∈ Set.range C := by
  apply cubic_dyadic_or_blocker_general G hd (by omega)
  rw [show 450*(G.girth/2)^3 = 450*(G.girth/2)*(G.girth/2)*(G.girth/2) by ring]
  exact CycleDual.margin rfl large

end
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R5_H1_R1.H2 := by
  intro V G _ _ hd no
  refine ⟨?_,
    fun large => cubic_sparse_edge G hd large no,?_,?_⟩
  · rintro m (⟨large,rfl⟩|⟨large,room⟩)
    · exact (cubic_dyadic_or_blocker G hd large).resolve_left no
    · exact (cubic_dyadic_or_blocker_general G hd large m room).resolve_left no
  · intro large
    by_contra! h
    exact no (cubic_dyadic_of_girth_cover G hd large h)
  · intro r room
    by_contra! h
    exact no (cubic_dyadic_of_near_cover G hd room h)
