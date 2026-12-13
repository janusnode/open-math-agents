import Mathlib

/- Shortest-cycle partitions and transitive cubic graphs. By @janusnode.
The polygon proof generalizes the mixed-turn method of Jonas Jakob Gebendorfer
and uses the segment calculus and long-chain ideas of @qtyan0721 in
lefttosolve2/open-math-agents #260883 (Apache 2.0). -/

section
section
/- # Dyadic cycles in cubic graphs of girth at least 39 with a fractional cover

A rational linear map on the span of a finite family of weights preserves
the vertex equations and remains positive at each positive weight.
Clearing denominators gives a regular multiset of shortest cycles.

Two disjoint levels of stars provide entrances into fresh cycles. Charge
walks that reach old sectors at their first contact, where usually only one
incoming direction is possible. Each block admits three independent
choices of angle. The attainable lengths include a sufficiently wide
central interval. In even girth, two remote contacts and a path switch
resolve parity without any assumption of bipartiteness.
-/

section

namespace DyadicCover
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {m r : ℕ}

/-- A finite indexed family of cycles of length m covers each vertex
the same positive number of times. An index may repeat a cycle. -/
def Regular (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (r K : ℕ) (f : Fin r → (cycleGraph m).Copy G), 0 < K ∧
    ∀ x, (univ.filter fun i => x ∈ Set.range (f i)).card = K

/-- Keep an index on each copy so repeated cycles retain their multiplicity. -/
structure Mark (f : Fin r → (cycleGraph m).Copy G) where
  index : Fin r

namespace Mark
variable {f : Fin r → (cycleGraph m).Copy G}

def cycle (D : Mark f) := f D.index

instance : CoeFun (Mark f) (fun _ => Fin m → V) := ⟨fun D => D.cycle⟩

theorem injective (D : Mark f) : Function.Injective D := D.cycle.injective

end Mark

theorem uniform (h : Regular G m) :
    ∃ (r : ℕ) (f : Fin r → (cycleGraph m).Copy G) (A : V → Finset (Mark f)) (K : ℕ),
      0 < K ∧ (∀ x, (A x).card = K) ∧ ∀ x D, D ∈ A x ↔ x ∈ Set.range D := by
  obtain ⟨r,K,f,pos,count⟩ := h
  let root (i : Fin r) : Mark f := ⟨i⟩
  have inj : Function.Injective root := fun _ _ h => congrArg Mark.index h
  let A := fun x : V => (univ.filter fun i => x ∈ Set.range (f i)).image root
  refine ⟨r,f,A,K,pos,?_,?_⟩
  · intro x
    unfold A
    rw [card_image_of_injective _ inj,count]
  · rintro x ⟨j⟩
    constructor
    · intro hD
      obtain ⟨i,hi,he⟩ := mem_image.mp hD
      obtain rfl : i=j := congrArg Mark.index he
      exact (mem_filter.mp hi).2
    · intro hD
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hD⟩,rfl⟩

/-- Any finite index type can be used instead of an initial segment. -/
theorem of_indexed {I : Type} [Fintype I] (f : I → (cycleGraph m).Copy G) {K : ℕ}
    (pos : 0 < K) (count : ∀ x, ∑ i, (if x ∈ Set.range (f i) then 1 else 0 : ℕ) = K) :
    Regular G m := by
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,K,fun i => f (e i),pos,?_⟩
  intro x
  have he : (∑ i, (if x ∈ Set.range (f (e i)) then 1 else 0 : ℕ)) = K :=
    (Equiv.sum_comp e (fun i => if x ∈ Set.range (f i) then 1 else 0)).trans (count x)
  simpa only [sum_boole,Nat.cast_id] using he

/-- A nonnegative integer weight is a number of distinct indices. -/
theorem of_integral {I : Type} [Fintype I] (f : I → (cycleGraph m).Copy G)
    (w : I → ℕ) {K : ℕ} (pos : 0 < K)
    (count : ∀ x, ∑ i, (if x ∈ Set.range (f i) then w i else 0) = K) :
    Regular G m := by
  apply of_indexed (fun i : Σ j, Fin (w j) => f i.1) pos
  intro x
  rw [Fintype.sum_sigma]
  apply Eq.trans _ (count x)
  apply sum_congr rfl
  intro i _
  by_cases h : x ∈ Set.range (f i) <;> simp [h]

end DyadicCover
end

section

namespace DyadicCover
open SimpleGraph Finset
open scoped Classical
variable {V I : Type} [Fintype I] {G : SimpleGraph V} {m : ℕ}

/-- Clear denominators to turn a fractional cover into a regular multiset. -/
theorem of_rational (f : I → (cycleGraph m).Copy G) (w : I → ℚ≥0)
    (count : ∀ x, ∑ i, (if x ∈ Set.range (f i) then w i else 0) = 1) :
    Regular G m := by
  let K := ∏ i, (w i).den
  have pos : 0 < K := prod_pos fun i _ => (w i).den_pos
  have ex (i : I) : ∃ k : ℕ, (k : ℚ≥0) = (K : ℚ≥0) * w i := by
    have hdiv : (w i).den ∣ K := dvd_prod_of_mem _ (mem_univ i)
    obtain ⟨b,h⟩ := hdiv
    refine ⟨b * (w i).num,?_⟩
    rw [h, Nat.cast_mul, Nat.cast_mul, mul_comm _ (b : ℚ≥0), mul_assoc, NNRat.den_mul_eq_num]
  choose W hw using ex
  apply of_integral f W pos
  intro x
  apply Nat.cast_injective (R := ℚ≥0)
  rw [Nat.cast_sum]
  calc
    _ = ∑ i, ((K : ℚ≥0) * (if x ∈ Set.range (f i) then w i else 0)) := by
      apply sum_congr rfl
      intro i _
      by_cases h : x ∈ Set.range (f i) <;> simp [h,hw]
    _ = _ := by rw [← mul_sum,count,mul_one]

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

variable {V I : Type} [Fintype I] {G : SimpleGraph V} {m : ℕ}

/-- Fractional shortest-cycle covers need no rationality assumption. -/
theorem of_real (f : I → (cycleGraph m).Copy G) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {M : ℝ} (pos : 0 < M)
    (count : ∀ x, ∑ i, (if x ∈ Set.range (f i) then w i else 0) = M) :
    Regular G m := by
  let S := (insert M (univ.image w)).filter fun z => 0 < z
  obtain ⟨L,hL⟩ := rational_projection S fun _ hz => (mem_filter.mp hz).2
  have hM : 0 < L M := hL _ (mem_filter.mpr ⟨mem_insert_self ..,pos⟩)
  have hn (i : I) : 0 ≤ L (w i) := by
    rcases (hw i).eq_or_lt with h|h
    · rw [← h,map_zero]
    · exact (hL _ (mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem w (mem_univ i)),h⟩)).le
  let q (i : I) : ℚ≥0 := ⟨L (w i) / L M,div_nonneg (hn i) hM.le⟩
  apply of_rational f q
  intro x
  rw [← NNRat.coe_inj, NNRat.cast_sum, NNRat.coe_one]
  calc
    _ = ∑ i, L (if x ∈ Set.range (f i) then w i else 0) / L M := by
      apply sum_congr rfl
      intro i _
      by_cases h : x ∈ Set.range (f i) <;> simp [h,q]
    _ = _ := by rw [← sum_div, ← map_sum, count, div_self hM.ne']

end DyadicCover
end

section

namespace DyadicCover
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} {F T : Finset V} {q k : ℕ} {v : V}

/-- Two different neighbours already in the forbidden set. -/
def Inside (G : SimpleGraph V) (F : Finset V) (v : V) : Prop :=
  ∃ x y, G.Adj v x ∧ G.Adj v y ∧ x ≠ y ∧ x ∈ F ∧ y ∈ F

/-- At most q vertices of F lack two neighbours in F. -/
def Thick (G : SimpleGraph V) (F : Finset V) (q : ℕ) : Prop :=
  ∃ B : Finset V, B.card ≤ q ∧ ∀ v ∈ F, v ∉ B → Inside G F v

theorem Inside.mono (h : Inside G F v) (sub : F ⊆ T) : Inside G T v := by
  obtain ⟨x,y,a,b,n,p,r⟩ := h
  exact ⟨x,y,a,b,n,sub p,sub r⟩

theorem Thick.weaken (h : Thick G F q) (le : q ≤ k) : Thick G F k := by
  obtain ⟨B,c,t⟩ := h
  exact ⟨B,c.trans le,t⟩

theorem Thick.empty (G : SimpleGraph V) (k : ℕ) : Thick G ∅ k :=
  ⟨∅,by simp,by simp⟩

theorem Thick.union [DecidableEq V] (h : Thick G F q) (p : Thick G T k) :
    Thick G (F ∪ T) (q+k) := by
  obtain ⟨B,c,t⟩ := h
  obtain ⟨C,d,u⟩ := p
  refine ⟨B ∪ C,(card_union_le _ _).trans (Nat.add_le_add c d),?_⟩
  intro v hv bad
  rcases mem_union.mp hv with hv|hv
  · exact (t v hv (fun b => bad (mem_union_left _ b))).mono subset_union_left
  · exact (u v hv (fun b => bad (mem_union_right _ b))).mono subset_union_right

theorem Thick.add [DecidableEq V] (h : Thick G F q) (w : V) :
    Thick G (insert w F) (q+1) := by
  obtain ⟨B,c,t⟩ := h
  refine ⟨insert w B,(card_insert_le _ _).trans (Nat.add_le_add_right c 1),?_⟩
  intro v hv bad
  simp only [mem_insert,not_or] at hv bad
  exact (t v (hv.resolve_left bad.1) bad.2).mono (subset_insert _ _)

theorem inside_walk {x y : V} {p : G.Walk x y} (hp : p.IsPath)
    (sub : ∀ z ∈ p.support, z ∈ F) (hv : v ∈ p.support) (a : v ≠ x) (b : v ≠ y) :
    Inside G F v := by
  obtain ⟨l,r,_,_,rfl⟩ := hp.mem_support_iff_exists_append.mp hv
  have hl := (l.adj_penultimate (Walk.not_nil_of_ne a.symm)).symm
  have hr := r.adj_snd (Walk.not_nil_of_ne b)
  have left : l.penultimate ∈ l.support := l.getVert_mem_support _
  have right : r.snd ∈ r.support := r.getVert_mem_support _
  refine ⟨_,_,hl,hr,hp.ne_of_mem_support_of_append hr.ne' left right,sub _ ?_,sub _ ?_⟩
  · exact (Walk.mem_support_append_iff _ _).mpr (Or.inl left)
  · exact (Walk.mem_support_append_iff _ _).mpr (Or.inr right)

theorem first_hit {x z : V} (p : G.Walk x z) (start : x ∉ F)
    (hits : ∃ v ∈ p.support, v ∈ F) :
    ∃ v ∈ F, ∃ (a : G.Walk x v) (b : G.Walk v z),
      p = a.append b ∧ a.penultimate ∉ F ∧ 1 ≤ a.length := by
  induction p with
  | nil => simp [start] at hits
  | @cons x y z h p ih =>
    by_cases hF : y ∈ F
    · exact ⟨y,hF,h.toWalk,p,rfl,start,le_rfl⟩
    obtain ⟨v,hv,b⟩ := hits
    have s : v ∈ p.support := (List.mem_cons.mp hv).resolve_left (fun e => start (e ▸ b))
    obtain ⟨w,hw,l,r,rfl,incoming,len⟩ := ih hF ⟨v,s,b⟩
    refine ⟨w,hw,Walk.cons h l,r,rfl,?_,by rw [Walk.length_cons]; omega⟩
    rw [Walk.penultimate_cons_of_not_nil h l (Walk.not_nil_iff_lt_length.mpr len)]
    exact incoming

variable [Fintype V] [DecidableRel G.Adj]

theorem ball (hd : ∀ x, G.degree x = 3) (x : V) (k : ℕ) :
    ∃ S : Finset V, 2*S.card+1 ≤ 3^(k+1) ∧
      ∀ z (p : G.Walk x z), p.length ≤ k → z ∈ S := by
  classical
  induction k generalizing x with
  | zero =>
    refine ⟨{x},by simp,?_⟩
    intro z p l
    cases p with
    | nil => simp
    | cons => simp at l
  | succ k ih =>
    choose f size mem using ih
    let S := G.neighborFinset x
    have c : S.card = 3 := (card_neighborFinset_eq_degree _ _).trans (hd x)
    have h : (S.biUnion f).card ≤ S.card*((3^(k+1)-1)/2) :=
      card_biUnion_le.trans ((sum_le_sum (fun i (_ : i ∈ S) =>
        show (f i).card ≤ (3^(k+1)-1)/2 by have := size i; omega)).trans (by simp))
    refine ⟨insert x (S.biUnion f),?_,?_⟩
    · have := card_insert_le x (S.biUnion f)
      rw [c] at h
      have hp : 0 < 3^(k+1) := by positivity
      rw [pow_succ (n := k+1)]
      omega
    intro z p l
    cases p with
    | nil => simp
    | @cons _ y _ e p =>
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨y,(G.mem_neighborFinset _ _).mpr e,
        mem y z p (by rw [Walk.length_cons] at l; omega)⟩)

theorem outside_singleton [DecidableEq V] (hd : ∀ x, G.degree x = 3) (h : Inside G F v) :
    ((G.neighborFinset v).filter fun y => y ∉ F).card ≤ 1 := by
  classical
  obtain ⟨x,y,a,b,n,hx,hy⟩ := h
  have hxy : ({x,y} : Finset V) ⊆ (G.neighborFinset v).filter fun z => z ∈ F := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [*]
  have c := card_le_card hxy
  rw [card_pair n] at c
  have s := card_filter_add_card_filter_not (s := G.neighborFinset v) (fun z => z ∈ F)
  rw [card_neighborFinset_eq_degree,hd] at s
  omega

end DyadicCover
end

section

namespace DyadicCover
variable {a b c t r x y z u : ℕ}

/-- Complete central interval with independent caps on all three coefficients. -/
def Three (a b c t r : ℕ) : Prop :=
  ∀ z : ℕ, t ≤ z → z+t ≤ (a+b+c)*r →
    ∃ i ≤ r, ∃ j ≤ r, ∃ k ≤ r, z = a*i+b*j+c*k

/-- Translate the two-denomination interval up to r times to add the third. -/
theorem translate (pos : 0 < c) (wide : 2*t+c ≤ (a+b)*r)
    (two : ∀ w : ℕ, t ≤ w → w+t ≤ (a+b)*r → ∃ i ≤ r, ∃ j ≤ r, w = a*i+b*j) :
    Three a b c t r := by
  intro z hz hu
  rw [add_mul] at hu
  let k := min r ((z-t)/c)
  have small : k ≤ r := min_le_left _ _
  have ck : c*k ≤ z-t := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le pos).mp (min_le_right _ _)
  have hi : z-c*k+t ≤ (a+b)*r := by
    by_cases h : r ≤ (z-t)/c
    · rw [show k=r from min_eq_left h]
      omega
    · have lt := Nat.mod_lt (z-t) pos
      have div := Nat.mod_add_div (z-t) c
      rw [show k=(z-t)/c from min_eq_right (by omega)]
      omega
  obtain ⟨i,h,j,l,e⟩ := two (z-c*k) (by omega) hi
  exact ⟨i,h,j,l,k,small,by omega⟩

def Entry (a b c m z : ℕ) (p : ℕ × ℕ × ℕ) : Prop :=
  p.1 ≤ m ∧ p.2.1 ≤ m ∧ p.2.2 ≤ m ∧ z = a*p.1+b*p.2.1+c*p.2.2

instance (a b c m z : ℕ) (p : ℕ × ℕ × ℕ) : Decidable (Entry a b c m z p) := by
  unfold Entry
  infer_instance

/-- Check just one period. Adding (1,1,1) and reflecting fills the rest. -/
theorem period {m : ℕ} (pos : 0 < a+b+c) (cap : 2*m ≤ r)
    (arr : Array (ℕ × ℕ × ℕ))
    (proof : ∀ i : Fin (a+b+c), Entry a b c m (t+i.val) (arr[i.val]!)) : Three a b c t r := by
  let D := a+b+c
  have lower (s : ℕ) (l : t ≤ s) (h : 2*s ≤ D*r) :
      ∃ i ≤ r, ∃ j ≤ r, ∃ k ≤ r, s = a*i+b*j+c*k := by
    let e := (s-t)%D
    let w := (s-t)/D
    have de : e+D*w=s-t := Nat.mod_add_div (s-t) D
    have ww : 2*w ≤ r := Nat.le_of_mul_le_mul_left
      (by rw [mul_left_comm D]; omega : D*(2*w) ≤ D*r) pos
    obtain ⟨i,j,k,eq⟩ := proof ⟨e,Nat.mod_lt (s-t) pos⟩
    change (arr[e]!).1 ≤ m at i
    change (arr[e]!).2.1 ≤ m at j
    change (arr[e]!).2.2 ≤ m at k
    change t+e = a*(arr[e]!).1+b*(arr[e]!).2.1+c*(arr[e]!).2.2 at eq
    refine ⟨(arr[e]!).1+w,by omega,(arr[e]!).2.1+w,by omega,(arr[e]!).2.2+w,by omega,?_⟩
    rw [show s=t+e+D*w by omega,eq]
    unfold D
    ring
  intro z l h
  by_cases hi : 2*z ≤ D*r
  · exact lower z l hi
  change z+t ≤ D*r at h
  obtain ⟨i,h1,j,h2,k,h3,eq⟩ := lower (D*r-z) (by omega) (by omega)
  have c1 := Nat.mul_le_mul_left a h1
  have c2 := Nat.mul_le_mul_left b h2
  have c3 := Nat.mul_le_mul_left c h3
  refine ⟨r-i,by omega,r-j,by omega,r-k,by omega,?_⟩
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
  unfold D at eq h
  rw [add_mul,add_mul] at eq h
  omega

theorem dyadic (u t : ℕ) (ht : 4 ≤ t) {D : ℕ} (lim : u+3*t ≤ D) :
    ∃ k : ℕ, 2 ≤ k ∧ u+t ≤ 2^k ∧ 2^k+t ≤ u+D := by
  let k := Nat.clog 2 (u+t)
  have lo : u+t ≤ 2^k := Nat.le_pow_clog (by decide) _
  have high : 2^(k-1) < u+t := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at lo <;> omega
  exact ⟨k,hk,lo,by rw [show 2^k=2^(k-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]; omega⟩

theorem Three.power (p : Three a b c t r)
    (s : ∃ k : ℕ, 2 ≤ k ∧ u+t ≤ 2^k ∧ 2^k+t ≤ u+(a+b+c)*r) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ i ≤ r, ∃ j ≤ r, ∃ l ≤ r, 2^k = u+(a*i+b*j+c*l) := by
  obtain ⟨k,hk,lo,hi⟩ := s
  obtain ⟨i,h,j,e,l,g,en⟩ := p (2^k-u) (by omega) (by omega)
  exact ⟨k,hk,i,h,j,e,l,g,by omega⟩

end DyadicCover
end

section

namespace DyadicCover

theorem even18 {r u : ℕ} (hr : 14 ≤ r) (hu : 2*u ≤ 64*r+181) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ i ≤ r, ∃ j ≤ r, ∃ l ≤ r,
      2^k = u+(17*i+16*j+14*l) := by
  have p : Three 17 16 14 72 r := by
    apply period (m:=7) (by decide) (by omega) #[
      (0,1,4),(1,0,4),(0,2,3),(1,1,3),(0,3,2),(1,2,2),(0,4,1),(1,3,1),(0,5,0),(1,4,0),
      (2,3,0),(3,2,0),(0,0,6),(5,0,0),(0,1,5),(1,0,5),(0,2,4),(1,1,4),(0,3,3),(1,2,3),
      (0,4,2),(1,3,2),(0,5,1),(1,4,1),(0,6,0),(1,5,0),(0,0,7),(3,3,0),(0,1,6),(1,0,6),
      (0,2,5),(1,1,5),(0,3,4),(1,2,4),(0,4,3),(1,3,3),(0,5,2),(1,4,2),(0,6,1),(1,5,1),
      (0,7,0),(1,6,0),(0,1,7),(1,0,7),(0,2,6),(1,1,6),(0,3,5)]
    decide +kernel
  apply p.power
  by_cases h : u+3*72 ≤ 47*r
  · exact dyadic u 72 (by decide) h
  by_cases split : u+72 ≤ 512
  · exact ⟨9,by decide,by norm_num; omega,by norm_num; omega⟩
  · exact ⟨10,by decide,by norm_num; omega,by norm_num; omega⟩

theorem even19 {r u : ℕ} (hr : 14 ≤ r) (hu : 2*u ≤ 67*r+191) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ i ≤ r, ∃ j ≤ r, ∃ l ≤ r,
      2^k = u+(18*i+17*j+15*l) := by
  have p : Three 18 17 15 92 r := by
    apply period (m:=7) (by decide) (by omega) #[
      (0,1,5),(1,0,5),(0,2,4),(1,1,4),(0,3,3),(1,2,3),(0,4,2),(1,3,2),(0,5,1),(1,4,1),
      (0,6,0),(1,5,0),(2,4,0),(0,0,7),(4,2,0),(0,1,6),(1,0,6),(0,2,5),(1,1,5),(0,3,4),
      (1,2,4),(0,4,3),(1,3,3),(0,5,2),(1,4,2),(0,6,1),(1,5,1),(0,7,0),(1,6,0),(2,5,0),
      (0,1,7),(1,0,7),(0,2,6),(1,1,6),(0,3,5),(1,2,5),(0,4,4),(1,3,4),(0,5,3),(1,4,3),
      (0,6,2),(1,5,2),(0,7,1),(1,6,1),(2,5,1),(1,7,0),(2,6,0),(0,2,7),(1,1,7),(0,3,6)]
    decide +kernel
  apply p.power
  by_cases h : u+3*92 ≤ 50*r
  · exact dyadic u 92 (by decide) h
  by_cases split : u+92 ≤ 512
  · exact ⟨9,by decide,by norm_num; omega,by norm_num; omega⟩
  · exact ⟨10,by decide,by norm_num; omega,by norm_num; omega⟩

theorem even20 {r u : ℕ} (hr : 23 ≤ r) (hu : 2*u ≤ 70*r+640) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ i ≤ r, ∃ j ≤ r, ∃ l ≤ r,
      2^k = u+(19*i+18*j+16*l) := by
  have p : Three 19 18 16 98 r := by
    apply period (m:=7) (by decide) (by omega) #[
      (0,1,5),(1,0,5),(0,2,4),(1,1,4),(0,3,3),(1,2,3),(0,4,2),(1,3,2),(0,5,1),(1,4,1),
      (0,6,0),(1,5,0),(2,4,0),(3,3,0),(0,0,7),(5,1,0),(0,1,6),(1,0,6),(0,2,5),(1,1,5),
      (0,3,4),(1,2,4),(0,4,3),(1,3,3),(0,5,2),(1,4,2),(0,6,1),(1,5,1),(0,7,0),(1,6,0),
      (2,5,0),(3,4,0),(0,1,7),(1,0,7),(0,2,6),(1,1,6),(0,3,5),(1,2,5),(0,4,4),(1,3,4),
      (0,5,3),(1,4,3),(0,6,2),(1,5,2),(0,7,1),(1,6,1),(2,5,1),(1,7,0),(2,6,0),(3,5,0),
      (0,2,7),(1,1,7),(0,3,6)]
    decide +kernel
  apply p.power
  by_cases h : u+3*98 ≤ 53*r
  · exact dyadic u 98 (by decide) h
  by_cases split : u+98 ≤ 1024
  · exact ⟨10,by decide,by norm_num; omega,by norm_num; omega⟩
  · exact ⟨11,by decide,by norm_num; omega,by norm_num; omega⟩

theorem even21 {r u : ℕ} (hr : 23 ≤ r) (hu : 2*u ≤ 73*r+672) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ i ≤ r, ∃ j ≤ r, ∃ l ≤ r,
      2^k = u+(20*i+19*j+17*l) := by
  have p : Three 20 19 17 104 r := by
    apply period (m:=7) (by decide) (by omega) #[
      (0,1,5),(1,0,5),(0,2,4),(1,1,4),(0,3,3),(1,2,3),(0,4,2),(1,3,2),(0,5,1),(1,4,1),
      (0,6,0),(1,5,0),(2,4,0),(3,3,0),(4,2,0),(0,0,7),(6,0,0),(0,1,6),(1,0,6),(0,2,5),
      (1,1,5),(0,3,4),(1,2,4),(0,4,3),(1,3,3),(0,5,2),(1,4,2),(0,6,1),(1,5,1),(0,7,0),
      (1,6,0),(2,5,0),(3,4,0),(4,3,0),(0,1,7),(1,0,7),(0,2,6),(1,1,6),(0,3,5),(1,2,5),
      (0,4,4),(1,3,4),(0,5,3),(1,4,3),(0,6,2),(1,5,2),(0,7,1),(1,6,1),(2,5,1),(1,7,0),
      (2,6,0),(3,5,0),(4,4,0),(0,2,7),(1,1,7),(0,3,6)]
    decide +kernel
  apply p.power
  by_cases h : u+3*104 ≤ 56*r
  · exact dyadic u 104 (by decide) h
  by_cases split : u+104 ≤ 1024
  · exact ⟨10,by decide,by norm_num; omega,by norm_num; omega⟩
  · exact ⟨11,by decide,by norm_num; omega,by norm_num; omega⟩

theorem even22 {r u : ℕ} (hr : 23 ≤ r) (hu : 2*u ≤ 76*r+704) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ i ≤ r, ∃ j ≤ r, ∃ l ≤ r,
      2^k = u+(21*i+20*j+18*l) := by
  have p : Three 21 20 18 128 r := by
    apply period (m:=7) (by decide) (by omega) #[
      (0,1,6),(1,0,6),(0,2,5),(1,1,5),(0,3,4),(1,2,4),(0,4,3),(1,3,3),(0,5,2),(1,4,2),
      (0,6,1),(1,5,1),(0,7,0),(1,6,0),(2,5,0),(3,4,0),(4,3,0),(5,2,0),(0,1,7),(1,0,7),
      (0,2,6),(1,1,6),(0,3,5),(1,2,5),(0,4,4),(1,3,4),(0,5,3),(1,4,3),(0,6,2),(1,5,2),
      (0,7,1),(1,6,1),(2,5,1),(1,7,0),(2,6,0),(3,5,0),(4,4,0),(5,3,0),(0,2,7),(1,1,7),
      (0,3,6),(1,2,6),(0,4,5),(1,3,5),(0,5,4),(1,4,4),(0,6,3),(1,5,3),(0,7,2),(1,6,2),
      (2,5,2),(1,7,1),(2,6,1),(3,5,1),(2,7,0),(3,6,0),(4,5,0),(5,4,0),(0,3,7)]
    decide +kernel
  apply p.power
  by_cases h : u+3*128 ≤ 59*r
  · exact dyadic u 128 (by decide) h
  by_cases split : u+128 ≤ 1024
  · exact ⟨10,by decide,by norm_num; omega,by norm_num; omega⟩
  · exact ⟨11,by decide,by norm_num; omega,by norm_num; omega⟩

theorem odd19 {r u : ℕ} (hr : 28 ≤ r) (hu : u ≤ 70*r+191) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ i ≤ r, ∃ j ≤ r, ∃ l ≤ r,
      2^k = u+(37*i+35*j+31*l) := by
  have p : Three 37 35 31 375 r := by
    apply period (m:=12) (by decide) (by omega) #[
      (1,7,3),(0,1,11),(0,9,2),(1,0,11),(1,8,2),(0,2,10),(0,10,1),(1,1,10),(1,9,1),(0,3,9),
      (0,11,0),(1,2,9),(1,10,0),(0,4,8),(2,9,0),(1,3,8),(3,8,0),(0,5,7),(4,7,0),(1,4,7),
      (5,6,0),(0,6,6),(6,5,0),(1,5,6),(7,4,0),(0,7,5),(8,3,0),(1,6,5),(9,2,0),(0,8,4),
      (10,1,0),(1,7,4),(0,1,12),(0,9,3),(1,0,12),(1,8,3),(0,2,11),(0,10,2),(1,1,11),(1,9,2),
      (0,3,10),(0,11,1),(1,2,10),(1,10,1),(0,4,9),(0,12,0),(1,3,9),(1,11,0),(0,5,8),(2,10,0),
      (1,4,8),(3,9,0),(0,6,7),(4,8,0),(1,5,7),(5,7,0),(0,7,6),(6,6,0),(1,6,6),(7,5,0),
      (0,8,5),(8,4,0),(1,7,5),(9,3,0),(0,9,4),(10,2,0),(1,8,4),(0,2,12),(0,10,3),(1,1,12),
      (1,9,3),(0,3,11),(0,11,2),(1,2,11),(1,10,2),(0,4,10),(0,12,1),(1,3,10),(1,11,1),(0,5,9),
      (2,10,1),(1,4,9),(1,12,0),(0,6,8),(2,11,0),(1,5,8),(3,10,0),(0,7,7),(4,9,0),(1,6,7),
      (5,8,0),(0,8,6),(6,7,0),(1,7,6),(7,6,0),(0,9,5),(8,5,0),(1,8,5),(9,4,0),(0,10,4),
      (10,3,0),(1,9,4),(0,3,12)]
    decide +kernel
  apply p.power
  by_cases h : u+3*375 ≤ 103*r
  · exact dyadic u 375 (by decide) h
  by_cases split : u+375 ≤ 2048
  · exact ⟨11,by decide,by norm_num; omega,by norm_num; omega⟩
  · exact ⟨12,by decide,by norm_num; omega,by norm_num; omega⟩

theorem odd20 {r u : ℕ} (hr : 28 ≤ r) (hu : u ≤ 73*r+201) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ i ≤ r, ∃ j ≤ r, ∃ l ≤ r,
      2^k = u+(39*i+37*j+33*l) := by
  have p : Three 39 37 33 432 r := by
    apply period (m:=12) (by decide) (by omega) #[
      (0,9,3),(0,1,12),(1,8,3),(1,0,12),(0,10,2),(0,2,11),(1,9,2),(1,1,11),(0,11,1),(0,3,10),
      (1,10,1),(1,2,10),(0,12,0),(0,4,9),(1,11,0),(1,3,9),(2,10,0),(0,5,8),(3,9,0),(1,4,8),
      (4,8,0),(0,6,7),(5,7,0),(1,5,7),(6,6,0),(0,7,6),(7,5,0),(1,6,6),(8,4,0),(0,8,5),
      (9,3,0),(1,7,5),(10,2,0),(0,9,4),(11,1,0),(1,8,4),(12,0,0),(0,10,3),(0,2,12),(1,9,3),
      (1,1,12),(0,11,2),(0,3,11),(1,10,2),(1,2,11),(0,12,1),(0,4,10),(1,11,1),(1,3,10),(2,10,1),
      (0,5,9),(1,12,0),(1,4,9),(2,11,0),(0,6,8),(3,10,0),(1,5,8),(4,9,0),(0,7,7),(5,8,0),
      (1,6,7),(6,7,0),(0,8,6),(7,6,0),(1,7,6),(8,5,0),(0,9,5),(9,4,0),(1,8,5),(10,3,0),
      (0,10,4),(11,2,0),(1,9,4),(12,1,0),(0,11,3),(0,3,12),(1,10,3),(1,2,12),(0,12,2),(0,4,11),
      (1,11,2),(1,3,11),(2,10,2),(0,5,10),(1,12,1),(1,4,10),(2,11,1),(0,6,9),(3,10,1),(1,5,9),
      (2,12,0),(0,7,8),(3,11,0),(1,6,8),(4,10,0),(0,8,7),(5,9,0),(1,7,7),(6,8,0),(0,9,6),
      (7,7,0),(1,8,6),(8,6,0),(0,10,5),(9,5,0),(1,9,5),(10,4,0),(0,11,4),(11,3,0)]
    decide +kernel
  apply p.power
  by_cases h : u+3*432 ≤ 109*r
  · exact dyadic u 432 (by decide) h
  by_cases split : u+432 ≤ 2048
  · exact ⟨11,by decide,by norm_num; omega,by norm_num; omega⟩
  · exact ⟨12,by decide,by norm_num; omega,by norm_num; omega⟩

end DyadicCover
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

/- A block has room for three independently flippable arcs. Path lengths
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
  size : area.card ≤ 3*(3*n+1)
  thick : DyadicCover.Thick G area 3
  enters : start ∈ area
  leaves : stop ∈ area
  fromStart : ∀ v ∈ area, Near G area start v (5*n)
  toStop : ∀ v ∈ area, Near G area v stop (5*n)
  base : ℕ
  pos : 1 ≤ base
  short : base ≤ 3*n+10
  routes : ∀ x y z : ℕ, x ≤ 1 → y ≤ 1 → z ≤ 1 →
    Route G area start stop (base + 2*((n-1)*x + (n-2)*y + (n-4)*z))

def Fresh (G : SimpleGraph V) (d : ℕ) (u w : V) (F : Finset V) : Prop :=
  ∃ B : Finset V, B.card ≤ 3*2^(d-3) ∧ ∀ z (p : G.Walk w z) (h : G.Adj u w),
    (Walk.cons h p).IsPath → p.length = d → (∃ x ∈ p.support, x ∈ F) → z ∈ B

def Clear (G : SimpleGraph V) (d : ℕ) (u w : V) (F : Finset V) : Prop :=
  ∃ B : Finset V, B.card ≤ 3*2^(d-3)+121*(3*d+4) ∧ ∀ z (p : G.Walk w z) (h : G.Adj u w),
    (Walk.cons h p).IsPath → p.length = d → (∃ x ∈ p.support, x ∈ F) → z ∈ B

end FarCycles

namespace FarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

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

end FarCycles.Hit
end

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

/-- Seldom-entered forbidden sets retain many binary prefixes even two levels earlier. -/
theorem shorten (g : LongGirth G n) (hd : ∀ x, G.degree x = 3) {u w : V} (e : G.Adj u w)
    {k : ℕ} (hk : k+1 < n) (F B : Finset V)
    (bad : ∀ z (p : G.Walk w z) (h : G.Adj u w), (Walk.cons h p).IsPath →
      p.length = k+1 → (∃ x ∈ p.support, x ∈ F) → z ∈ B) :
    ∃ E : Finset V, 2*E.card ≤ B.card ∧
      ∀ z (p : G.Walk w z) (h : G.Adj u w), (Walk.cons h p).IsPath →
        p.length = k → (∃ x ∈ p.support, x ∈ F) → z ∈ E := by
  classical
  let E := Finset.univ.filter (fun z => ∃ p : G.Walk w z, (Walk.cons e p).IsPath ∧
       p.length = k ∧ ∃ x ∈ p.support, x ∈ F)
  refine ⟨E,?_,fun _ p _ hp lp hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp,lp,hv⟩⟩
  have ex (x : E) := (Finset.mem_filter.mp x.property).2
  choose p hp len touch using ex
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
  have sub : Finset.univ.image a ⊆ B := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    apply bad _ _ e (valid i) (qlen i)
    obtain ⟨v,hv,hF⟩ := touch i.1
    refine ⟨v,?_,hF⟩
    unfold q
    rw [Walk.support_concat]
    exact List.mem_append_left _ hv
  have lim := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inject,Finset.card_univ,Fintype.card_prod,
    Fintype.card_coe,Fintype.card_bool] at lim
  rwa [mul_comm]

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



/-
Count pairs of a vertex and a shortest cycle through it. Marking an
entrance fixes a unique exit at prescribed offset, so rejecting a cycle
because of the exit costs one mark per bad vertex of the cycle.
-/
namespace FarCycles.Star
open Finset
theorem reverse_count {α : Type} [DecidableEq α] (X Y : Finset α) (h : X.card=Y.card) :
    (X \ Y).card = (Y \ X).card := by
  have e := card_sdiff_add_card X Y
  rw [union_comm] at e
  have e' := card_sdiff_add_card Y X
  omega

end FarCycles.Star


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
  center : Function.Injective (fun i => point i none)
  inject : ∀ i j k l, point i j = point k l →
    (walk i j).penultimate = (walk k l).penultimate → (i,j)=(k,l)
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
  refine ⟨E,card,⟨a,q,valid,lq,prev,?_,fun _ _ h => Subtype.ext h,?_,?_⟩⟩
  · intro i
    exact cover hd (Walk.adj_penultimate (live i)).symm (adj i true) (adj i false)
      (back i true) (back i false) (ne i).symm
  · intro i b j c h hp'
    have bound (x : E) (y : Option Bool) : 1 ≤ (q x y).length ∧ (q x y).length ≤ d := by
      rw [lq]
      cases y <;> simp <;> omega
    have l : (q i b).length = (q j c).length := by
      obtain ⟨h1,h2⟩ := bound i b
      obtain ⟨h3,h4⟩ := bound j c
      have hh := (same g (valid i b).of_cons.dropLast (valid j c).of_cons.dropLast
        (by rw [Walk.length_dropLast,Walk.length_dropLast]; omega) hp').1
      rw [Walk.length_dropLast,Walk.length_dropLast] at hh
      omega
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

/- Each shortest cycle at a vertex chooses exactly one exterior edge.
In a regular cycle cover the corresponding edge weights are symmetric.
The nonbacktracking extension of such weights doubles every row sum. -/
namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {n K : ℕ}
variable [Fintype V] [DecidableRel G.Adj]

theorem exterior_unique {r : ℕ} {family : Fin r → (cycleGraph (2*n)).Copy G} [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (D : DyadicCover.Mark family) {v : V} (hv : v ∈ Set.range D) :
    ∃ y ∈ G.neighborFinset v, y ∉ Set.range D ∧
      ∀ z ∈ G.neighborFinset v, z ≠ y → z ∈ Set.range D := by
  obtain ⟨i,rfl⟩ := hv
  obtain ⟨y,hy,miss⟩ := exterior g hn hd D.cycle i
  have ne : i-1 ≠ i+1 := by
    simp only [ne_eq,sub_eq_iff_eq_add,add_assoc i,left_eq_add]
    intro h
    have he := congrArg Fin.val h
    rw [Fin.val_zero,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2*n),
      Nat.mod_eq_of_lt (by omega : 1+1 < 2*n)] at he
    omega
  have left := D.cycle.toHom.map_rel ((port_adj_iff i (i-1)).mpr (Or.inr rfl))
  have right := D.cycle.toHom.map_rel (next_port i)
  have all := cover hd hy left right (fun h => miss ⟨_,h⟩) (fun h => miss ⟨_,h⟩)
    (D.injective.ne ne)
  refine ⟨y,(G.mem_neighborFinset _ _).mpr hy,miss,?_⟩
  intro z hz h
  rcases all z ((G.mem_neighborFinset _ _).mp hz) with eq|rfl|rfl
  · contradiction
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

def Balanced (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (w : V → V → ℕ) : Prop :=
  (∀ x y, G.Adj x y → w x y = w y x) ∧
  ∀ v, ∑ y ∈ G.neighborFinset v, w y v = K

theorem initial {r : ℕ} {family : Fin r → (cycleGraph (2*n)).Copy G} [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (DyadicCover.Mark family))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D) :
    Balanced G K (fun y v => (A y \ A v).card) := by
  have sym (x y : V) : (A x \ A y).card = (A y \ A x).card :=
    reverse_count _ _ ((size _).trans (size _).symm)
  refine ⟨fun x y _ => sym x y,?_⟩
  intro v
  have row (D : DyadicCover.Mark family) (hD : D ∈ A v) :
      ∑ y ∈ G.neighborFinset v, (if D ∉ A y then 1 else 0 : ℕ) = 1 := by
    obtain ⟨y,hy,miss,rest⟩ := exterior_unique g hn hd D ((mem _ _).mp hD)
    rw [sum_eq_single_of_mem y hy]
    · exact if_pos (fun h => miss ((mem _ _).mp h))
    · exact fun z hz h => if_neg (not_not.mpr ((mem _ _).mpr (rest z hz h)))
  calc
    _ = ∑ y ∈ G.neighborFinset v, ∑ D ∈ A v, (if D ∉ A y then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro y _
      change (A y \ A v).card = _
      rw [sym, sum_boole]
      congr 1
      ext D
      simp
    _ = ∑ D ∈ A v, 1 := by
      rw [sum_comm]
      exact sum_congr rfl row
    _ = K := by simp [size]

theorem double (hd : ∀ x, G.degree x=3) {w : V → V → ℕ} (h : Balanced G K w) :
    Balanced G (K*2) (fun v b => ∑ y ∈ (G.neighborFinset v).erase b, w y v) := by
  let u := fun v b => ∑ y ∈ (G.neighborFinset v).erase b, w y v
  have eq (v b : V) (e : G.Adj v b) : u v b + w b v = K :=
    (sum_erase_add _ (fun y => w y v) ((G.mem_neighborFinset v b).mpr e)).trans (h.2 v)
  have sym (v b : V) (e : G.Adj v b) : u v b = u b v := by
    have h1 := eq v b e
    have h2 := eq b v e.symm
    rw [h.1 _ _ e] at h2
    omega
  refine ⟨sym,?_⟩
  intro v
  have sum : (∑ y ∈ G.neighborFinset v, u y v) + (∑ y ∈ G.neighborFinset v, w y v) =
      ∑ _ ∈ G.neighborFinset v, K := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    have e := (G.mem_neighborFinset _ _).mp hb
    rw [sym _ _ e.symm,eq _ _ e]
  rw [h.2,sum_const,card_neighborFinset_eq_degree,hd,smul_eq_mul] at sum
  change ∑ y ∈ G.neighborFinset v, u y v = K*2
  omega

end FarCycles.Star

end

section

namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {n K : ℕ}
variable [Fintype V] [DecidableRel G.Adj]

/-- Count possible starting marks, looking back across a specified
incoming edge at the end of the path. -/
theorem rear {r : ℕ} {family : Fin r → (cycleGraph (2*n)).Copy G} [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (DyadicCover.Mark family))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (k : ℕ) :
    ∃ w : V → V → ℕ, Balanced G (K*2^k) w ∧
      (∀ y v, G.Adj y v → 3*w y v ≤ K*2^k+2*K ∧ K*2^k ≤ 3*w y v+2*K) ∧
      ∀ y v (e : G.Adj y v), ∃ S : Finset (V × DyadicCover.Mark family), S.card ≤ w y v ∧
        ∀ x (D : DyadicCover.Mark family) (q : G.Walk x y), (q.concat e).IsPath → q.length = k →
          x ∈ Set.range D → (q.concat e).snd ∉ Set.range D → (x,D) ∈ S := by
  induction k with
  | zero =>
    rw [pow_zero,mul_one]
    refine ⟨_,initial g hn hd A size mem,?_,?_⟩
    · intro y v _
      have le : (A y \ A v).card ≤ K := (card_le_card sdiff_subset).trans_eq (size _)
      change 3*(A y \ A v).card ≤ K+2*K ∧ K ≤ 3*(A y \ A v).card+2*K
      omega
    intro y v e
    refine ⟨(A y \ A v).image (Prod.mk y),card_image_le,?_⟩
    intro x D q _ l here out
    cases q with
    | nil =>
      have miss : v ∉ Set.range D := out
      exact mem_image.mpr ⟨D,mem_sdiff.mpr ⟨(mem _ _).mpr here,fun h => miss ((mem _ _).mp h)⟩,rfl⟩
    | cons => simp at l
  | succ k ih =>
    obtain ⟨w,hw,balance,reach⟩ := ih
    rw [pow_succ,← mul_assoc]
    refine ⟨_,double hd hw,?_,?_⟩
    · intro y v e
      have eq : ∑ a ∈ (G.neighborFinset y).erase v, w a y = K*2^k - w v y :=
        Nat.eq_sub_of_add_eq ((sum_erase_add _ (fun a => w a y)
          ((G.mem_neighborFinset _ _).mpr e)).trans (hw.2 y))
      have := balance _ _ e.symm
      simp only [eq]
      have less := single_le_sum (f := fun a => w a y) (fun _ _ => Nat.zero_le _)
        ((G.mem_neighborFinset _ _).mpr e)
      rw [hw.2] at less
      omega
    intro y v e
    let U := (G.neighborFinset y).erase v
    have ex (a : V) (ha : a ∈ U) := reach a y
      ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase ha)).symm
    choose! f bound use using ex
    refine ⟨U.biUnion f,card_biUnion_le.trans (sum_le_sum bound),?_⟩
    intro x D q hp len here out
    have live : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    obtain ⟨hq,notin⟩ := (Walk.concat_isPath_iff e).mp hp
    have adj := q.adj_penultimate live
    have hm : q.penultimate ∈ U := mem_erase.mpr
      ⟨fun h => notin (h ▸ (show q.penultimate ∈ q.support from q.getVert_mem_support _)),
        (G.mem_neighborFinset _ _).mpr adj.symm⟩
    rw [Walk.concat_eq_append,snd_first _ _ (fun h => live (hq.nil_iff_eq.mpr h))] at out
    refine mem_biUnion.mpr ⟨q.penultimate,hm,use _ hm x D q.dropLast ?_ ?_ here ?_⟩
    · rwa [Walk.concat_dropLast]
    · rw [Walk.length_dropLast,len,Nat.add_sub_cancel]
    · rwa [Walk.concat_dropLast]

/-- Charge a fixed marked vertex v at a positive position i+1 of the
path. The initial edge must be exterior to the given cycle D. -/
theorem marked {r : ℕ} {family : Fin r → (cycleGraph (2*n)).Copy G} [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (DyadicCover.Mark family))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (L i : ℕ) (hi : i ≤ L) (v : V) (F B : Finset V)
    (good : v ∉ B → DyadicCover.Inside G F v) :
    ∃ S : Finset ((V × DyadicCover.Mark family) × V), 3*S.card ≤
      (1 + 3*(if v ∈ B then 1 else 0))*K*2^L + 2*K*2^(L-i) ∧
      ∀ x z (D : DyadicCover.Mark family) (p : G.Walk x v) (r : G.Walk v z), (p.append r).IsPath →
      p.length = i+1 → r.length = L-i → p.penultimate ∉ F → x ∈ Set.range D → p.snd ∉ Set.range D →
        ((x,D),z) ∈ S := by
  obtain ⟨w,hw,balance,back⟩ := rear g hn hd A size mem i
  let U := (G.neighborFinset v).filter fun a => a ∉ F
  have left (a : V) (ha : a ∈ U) := back a v ((G.mem_neighborFinset _ _).mp (mem_filter.mp ha).1).symm
  have right (a : V) (ha : a ∈ U) := Hit.arm hd (L-i) v a ((G.mem_neighborFinset _ _).mp (mem_filter.mp ha).1)
  choose! X smallX reachX using left
  choose! Z smallZ reachZ using right
  let f := fun a => X a ×ˢ Z a
  refine ⟨U.biUnion f,?_,?_⟩
  · have bnd (a : V) (ha : a ∈ U) : (f a).card ≤ w a v * 2^(L-i) := by
      unfold f
      rw [card_product]
      exact Nat.mul_le_mul (smallX _ ha) (smallZ _ ha)
    have lim := (card_biUnion_le (s:=U) (t:=f)).trans (sum_le_sum bnd)
    rw [← sum_mul] at lim
    have rb : 3*(∑ a ∈ U, w a v) ≤
        (1 + 3*(if v ∈ B then 1 else 0))*K*2^i + 2*K := by
      by_cases eb : v ∈ B
      · rw [if_pos eb]
        have le : ∑ a ∈ U, w a v ≤ K*2^i :=
          (sum_le_sum_of_subset (filter_subset _ _)).trans_eq (hw.2 v)
        rw [mul_assoc]
        omega
      · rw [if_neg eb]
        have single := DyadicCover.outside_singleton hd (good eb)
        have total : ∑ a ∈ U, 3*w a v ≤ ∑ _ ∈ U, (K*2^i+2*K) :=
          sum_le_sum (fun a ha => (balance _ _ ((G.mem_neighborFinset _ _).mp
            (mem_filter.mp ha).1).symm).1)
        rw [← mul_sum,sum_const,smul_eq_mul] at total
        simpa only [mul_zero,add_zero,one_mul] using
          total.trans (Nat.mul_le_mul_right (K*2^i+2*K) single)
    calc
      _ ≤ 3*((∑ a ∈ U, w a v)*2^(L-i)) := Nat.mul_le_mul_left 3 lim
      _ ≤ ((1+3*(if v ∈ B then 1 else 0))*K*2^i + 2*K)*2^(L-i) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ rb
      _ = _ := by rw [add_mul,mul_assoc _ (2^i),← pow_add,Nat.add_sub_of_le hi]
  intro x z D p r hp lp lr prev here out
  have live : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have adj := p.adj_penultimate live
  have h : p.penultimate ∈ U := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,prev⟩
  have ne : r.snd ≠ p.penultimate := by
    intro eq
    have hm : p.penultimate ∈ r.support := eq ▸ r.getVert_mem_support 1
    exact hp.ne_of_mem_support_of_append adj.ne (p.getVert_mem_support _) hm rfl
  refine mem_biUnion.mpr ⟨_,h,mem_product.mpr ⟨reachX _ h x D p.dropLast ?_ ?_ here ?_,
    reachZ _ h z r hp.of_append_right ne lr⟩⟩
  · rw [Walk.concat_dropLast]; exact hp.of_append_left
  · rw [Walk.length_dropLast,lp,Nat.add_sub_cancel]
  · rwa [Walk.concat_dropLast]

end FarCycles.Star

namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {n K : ℕ}
variable [Fintype V] [DecidableRel G.Adj]

theorem blocked {r : ℕ} {family : Fin r → (cycleGraph (2*n)).Copy G} [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (DyadicCover.Mark family))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (L : ℕ) (F : Finset V) {q : ℕ} (thick : DyadicCover.Thick G F q) :
    ∃ R : Finset ((V × DyadicCover.Mark family) × V), 3*R.card ≤
      (F.card*(L+5)+3*q*(L+1))*K*2^L ∧
      ∀ x y z (D : DyadicCover.Mark family) (e : G.Adj x y) (p : G.Walk y z),
        (Walk.cons e p).IsPath → p.length=L → x ∉ F → x ∈ Set.range D → y ∉ Set.range D →
        (∃ v ∈ p.support, v∈F) → ((x,D),z)∈R := by
  obtain ⟨B,cB,t⟩ := thick
  have ex (v : V) (hv : v ∈ F) (i : ℕ) (hi : i ∈ range (L+1)) :=
    marked g hn hd A size mem L i (Nat.le_of_lt_succ (mem_range.mp hi)) v F B (t v hv)
  choose! f small reach using ex
  let all := fun v => (range (L+1)).biUnion (f v)
  have num (v : V) (hv : v ∈ F) : 3*(all v).card ≤
      (L+5)*K*2^L + (if v ∈ B then 1 else 0)*(3*(L+1)*K*2^L) := by
    have sum := sum_le_sum (small v hv)
    rw [← mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum] at sum
    have geom : ∑ i ∈ range (L+1), 2^(L-i) ≤ 2^L*2 := by
      rw [← pow_succ,show (∑ i ∈ range (L+1), 2^(L-i)) = ∑ i ∈ range (L+1), 2^i by
        exact sum_range_reflect (fun i => 2^i) (L+1)]
      exact (Nat.geomSum_lt le_rfl (fun _ hi => mem_range.mp hi)).le
    unfold all
    exact (Nat.mul_le_mul_left _ card_biUnion_le).trans (sum.trans
      ((Nat.add_le_add_left (Nat.mul_le_mul_left (2*K) geom) _).trans_eq (by ring)))
  refine ⟨F.biUnion all,?_,?_⟩
  · have sum := sum_le_sum num
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← sum_mul,sum_boole,Nat.cast_id] at sum
    have le := (card_le_card (show F.filter (fun v => v ∈ B) ⊆ B from
      fun _ hv => (mem_filter.mp hv).2)).trans cB
    exact (Nat.mul_le_mul_left _ card_biUnion_le).trans (sum.trans
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _).trans_eq (by ring)))
  intro x y z D e p hp len start here out hit
  have meets : ∃ v ∈ (Walk.cons e p).support, v ∈ F := by
    obtain ⟨v,hv,hF⟩ := hit
    exact ⟨v,List.mem_cons_of_mem _ hv,hF⟩
  obtain ⟨v,hF,a,b,eq,prev,lenA⟩ := DyadicCover.first_hit _ start meets
  have length : a.length+b.length = L+1 := by
    rw [← Walk.length_append,← eq,Walk.length_cons,len]
  have hi : a.length-1 ∈ range (L+1) := mem_range.mpr (by omega)
  refine mem_biUnion.mpr ⟨v,hF,mem_biUnion.mpr ⟨a.length-1,hi,
    reach v hF _ hi x z D a b (eq ▸ hp) (by omega) (by omega) prev here ?_⟩⟩
  rw [← snd_first a b (fun h => start (h.symm ▸ hF)),← eq,Walk.snd_cons]
  exact out

/-- A counting form of Markov's inequality for finite relations. -/
theorem rows {X : Type} (r : Finset (X × V)) (k : ℕ) :
    ∃ U : Finset X, U.card*k ≤ r.card ∧ ∀ x ∉ U,
      ∃ Z : Finset V, Z.card ≤ k ∧ ∀ z, (x,z) ∈ r → z ∈ Z := by
  let row := fun (x : X) => univ.filter fun z => (x,z) ∈ r
  have mem (x : X) (z : V) : z ∈ row x ↔ (x,z) ∈ r := by simp [row]
  let U := (r.image Prod.fst).filter fun x => k < (row x).card
  let P := U.sigma row
  have sub (p : P) : (p.val.1,p.val.2) ∈ r :=
    (mem _ _).mp (mem_sigma.mp p.property).2
  let f : P → r := fun p => ⟨_,sub p⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ e
    have eq : (x,y) = (x',y') := congrArg Subtype.val e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at le
  have low : U.card*k ≤ P.card := by
    unfold P
    rw [card_sigma]
    simpa using (sum_le_sum (s := U) (f := fun _ => k) (g := fun x => (row x).card)
      fun _ hx => (mem_filter.mp hx).2.le)
  refine ⟨U,low.trans le,?_⟩
  intro x hx
  refine ⟨row x,le_of_not_gt ?_,fun z => (mem x z).mpr⟩
  intro h
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_le k |>.trans_lt h)
  exact hx (mem_filter.mpr ⟨mem_image.mpr ⟨(x,z),(mem _ _).mp hz,rfl⟩,h⟩)

theorem sparse {r : ℕ} {family : Fin r → (cycleGraph (2*n)).Copy G} [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (DyadicCover.Mark family))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (d : ℕ) (big : 3 ≤ d) (F : Finset V) {q : ℕ} (thick : DyadicCover.Thick G F q) :
    ∃ U : Finset (V × DyadicCover.Mark family), 9*U.card ≤ 8*(F.card*(d+5)+3*q*(d+1))*K ∧
      ∀ (D : DyadicCover.Mark family) i, D i ∉ F → (D i,D) ∉ U → ∀ a ∉ Set.range D, Fresh G d (D i) a F := by
  obtain ⟨R,lim,hits⟩ := blocked g hn hd A size mem d F thick
  obtain ⟨U,cu,ready⟩ := rows R (3*2^(d-3))
  refine ⟨U,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(d-3) by positivity)
    have l := (Nat.mul_le_mul_left 3 cu).trans lim
    rw [show 2^d=2^(d-3)*8 by rw [show 8=2^3 by decide,← pow_add, Nat.sub_add_cancel big]] at l
    ring_nf at l ⊢
    exact l
  intro D i start live a ha
  obtain ⟨Z,sz,reach⟩ := ready _ live
  exact ⟨Z,sz,fun z p e hp len h => reach z (hits _ _ _ D e p hp len start ⟨i,rfl⟩ ha h)⟩

end FarCycles.Star

end

section

namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

variable [Fintype V] [DecidableRel G.Adj]

/-- In a cubic graph, a cycle meeting an ordinary forbidden vertex
contains another forbidden vertex. Count those cycles at half cost. -/
theorem cycles {r : ℕ} {family : Fin r → (cycleGraph (2*n)).Copy G}
    (g : LongGirth G n) (hn : 2 ≤ n) (hd : ∀ x, G.degree x=3)
    (A : V → Finset (DyadicCover.Mark family)) {K : ℕ} (size : ∀ x, (A x).card = K)
    (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (F : Finset V) {q : ℕ} (thick : DyadicCover.Thick G F q) :
    2*(F.biUnion A).card ≤ (F.card+q)*K := by
  classical
  obtain ⟨B,cB,t⟩ := thick
  let S := F.biUnion A
  let T := B.biUnion A
  have each (D : DyadicCover.Mark family) (h : D ∈ S) :
      2 ≤ (∑ v ∈ F, if D ∈ A v then 1 else 0 : ℕ) + (if D ∈ T then 1 else 0) := by
    obtain ⟨v,hv,l⟩ := mem_biUnion.mp h
    rw [sum_boole,Nat.cast_id]
    have here : v ∈ F.filter (fun x => D ∈ A x) := mem_filter.mpr ⟨hv,l⟩
    by_cases bad : D ∈ T
    · rw [if_pos bad]
      have := card_pos.mpr ⟨v,here⟩
      omega
    rw [if_neg bad,add_zero]
    obtain ⟨x,y,a,b,nxy,hx,hy⟩ := t v hv (fun h => bad (mem_biUnion.mpr ⟨_,h,l⟩))
    obtain ⟨w,_,_,other⟩ := exterior_unique g hn hd D ((mem _ _).mp l)
    obtain ⟨z,hz,ez,miss⟩ : ∃ z ∈ F, G.Adj v z ∧ z ≠ w := by
      by_cases h : x=w
      · exact ⟨y,hy,b,h ▸ nxy.symm⟩
      · exact ⟨x,hx,a,h⟩
    have there : z ∈ F.filter (fun x => D ∈ A x) :=
      mem_filter.mpr ⟨hz,(mem _ _).mpr (other z ((G.mem_neighborFinset _ _).mpr ez) miss)⟩
    exact one_lt_card.mpr ⟨v,here,z,there,ez.ne⟩
  have total (v : V) (hv : v ∈ F) : (∑ D ∈ S, if D ∈ A v then 1 else 0 : ℕ) = K := by
    rw [sum_boole,Nat.cast_id,← size v]
    congr 1
    exact filter_mem_eq_inter.trans (inter_eq_right.mpr
      (fun D hD => mem_biUnion.mpr ⟨v,hv,hD⟩))
  have exc : (S.filter fun x => x ∈ T).card ≤ q*K :=
    (card_le_card (show _ ⊆ T from fun _ h => (mem_filter.mp h).2)).trans
      ((Hit.union_bound B A K (fun v _ => (size v).le)).trans (Nat.mul_le_mul_right _ cB))
  have sum := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_comm,sum_congr rfl total,
    sum_const,smul_eq_mul,sum_boole,Nat.cast_id] at sum
  unfold S at *
  rw [mul_comm 2,add_mul]
  exact sum.trans (Nat.add_le_add_left exc _)

theorem obstruction (g : LongGirth G n) (hn : 2 ≤ n) (hd : ∀ x, G.degree x=3) {r : ℕ} {family : Fin r → (cycleGraph (2*n)).Copy G} (A : V → Finset (DyadicCover.Mark family)) {K : ℕ} (size : ∀ x, (A x).card = K)
    (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D) (F : Finset V) {q : ℕ} (thick : DyadicCover.Thick G F q) (U : Finset (V × DyadicCover.Mark family)) (t : Port n) :
    ∃ B : Finset (V × DyadicCover.Mark family), 2*B.card ≤ 2*U.card+(F.card+q)*(2*n)*K ∧
      ∀ (D : DyadicCover.Mark family) (i : Port n), ((D (i+t),D) ∈ U ∨ ∃ j, D j ∈ F) → (D i,D) ∈ B := by
  classical
  let endMark := fun x (D : DyadicCover.Mark family) => (D (Function.invFun D x - t),D)
  let marks := U.image (Function.uncurry endMark)
  let allMarks := fun D : DyadicCover.Mark family => univ.image fun i => (D i,D)
  let whole := (F.biUnion A).biUnion allMarks

  have a (D : DyadicCover.Mark family) : (allMarks D).card ≤ 2*n := by
    apply card_image_le.trans
    rw [card_univ,Fintype.card_fin]
  refine ⟨marks ∪ whole,?_,?_⟩
  · have cU : marks.card ≤ U.card := card_image_le
    have cF := Hit.union_bound (F.biUnion A) allMarks _ (fun D _ => a D)
    have nC := cycles g hn hd A size mem F thick
    have al := (card_union_le _ _).trans (Nat.add_le_add cU cF)
    apply (Nat.mul_le_mul_left 2 al).trans
    rw [mul_add,← mul_assoc]
    exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ nC).trans_eq (by ring)) _
  intro D i bad
  have live (j : Port n) : D ∈ A (D j) := (mem _ _).mpr ⟨j,rfl⟩
  rcases bad with exitBad | ⟨j,hj⟩
  · refine mem_union_left _ (mem_image.mpr ⟨_,exitBad,?_⟩)
    have eq : Function.invFun D (D (i+t)) = i+t := Function.leftInverse_invFun D.injective _
    simp only [Function.uncurry,endMark,eq,add_sub_cancel_right]
  · exact mem_union_right _ (mem_biUnion.mpr ⟨D,mem_biUnion.mpr
      ⟨_,hj,live _⟩,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)

end FarCycles.Star
namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
variable {V I : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

/-- Each star has three possible entrances, its center and its two
children. The entrance must have its incoming neighbor outside the cycle.
At least one unit of mass is available per star, in units of the number
of labelled cycles containing any one vertex. -/
theorem select {r : ℕ} {family : Fin r → (cycleGraph (2*n)).Copy G} [Fintype V] [Fintype I] [DecidableRel G.Adj]
    (g : LongGirth G n) (hn : 2 ≤ n) (hd : ∀ x, G.degree x = 3)
    (A : V → Finset (DyadicCover.Mark family)) {K : ℕ} (size : ∀ v, (A v).card = K)
    (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (a b : I → Option Bool → V) (edge : ∀ i j, G.Adj (a i j) (b i j))
    (inj : ∀ i j k l, a i j = a k l → b i j = b k l → (i,j)=(k,l))
    (parent : ∀ i j, b i (some j) = a i none)
    (all : ∀ i v, G.Adj (a i none) v →
      v=b i none ∨ v=a i (some true) ∨ v=a i (some false))
    (B : Finset (V × DyadicCover.Mark family)) (budget : B.card < Fintype.card I*K) :
    ∃ (i : I) (j : Option Bool) (D : DyadicCover.Mark family) (k : Port n),
      a i j = D k ∧ b i j ∉ Set.range D ∧ (D k,D) ∉ B := by
  classical
  let use := fun z : I × Option Bool => A (a z.1 z.2) \ A (b z.1 z.2)
  have lower (i : I) : K ≤ ∑ j : Option Bool, (use (i,j)).card := by
    let X := A (a i none)
    have sub : X ⊆ use (i,none) ∪
        ((X \ A (a i (some true))) ∪ (X \ A (a i (some false)))) := by
      intro D hD
      obtain ⟨k,hk⟩ := (mem _ _).mp hD
      obtain ⟨v,hv,miss⟩ := exterior g hn hd D.cycle k
      have no : D ∉ A v := fun h => miss ((mem _ _).mp h)
      rw [hk] at hv
      rcases all i v hv with rfl|rfl|rfl
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hD,no⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hD,no⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hD,no⟩))
    have sym (j : Bool) : (X \ A (a i (some j))).card = (use (i,some j)).card := by
      simp only [use,parent]
      exact reverse_count _ _ ((size _).trans (size _).symm)
    rw [Fintype.sum_option,Fintype.sum_bool]
    have lim := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    rw [sym true,sym false,show X.card=K from size _] at lim
    exact lim
  by_contra noneGood
  have inside (z : I × Option Bool) (D : DyadicCover.Mark family) (h : D ∈ use z) :
      (a z.1 z.2,D) ∈ B := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    obtain ⟨k,hk⟩ := (mem _ _).mp h1
    rw [← hk]
    exact Classical.byContradiction fun bad => noneGood
      ⟨z.1,z.2,D,k,hk.symm,fun hit => h2 ((mem _ _).mpr hit),bad⟩
  let f : (Σ z, ↥(use z)) → ↥B := fun p =>
    ⟨_,inside p.1 p.2.val p.2.property⟩
  have one : Function.Injective f := by
    rintro ⟨z,⟨D,h⟩⟩ ⟨w,⟨E,k⟩⟩ eq
    have he : (a z.1 z.2,D) = (a w.1 w.2,E) := congrArg Subtype.val eq
    obtain ⟨eq',rfl⟩ := Prod.mk.inj he
    obtain ⟨v,_,_,other⟩ := exterior_unique g hn hd D ((mem _ _).mp (mem_sdiff.mp k).1)
    have hw : z=w := by
      apply inj _ _ _ _ eq'
      have ez := edge z.1 z.2
      rw [eq'] at ez
      have L : b z.1 z.2 = v := by
        by_contra ne
        exact (mem_sdiff.mp h).2 ((mem _ _).mpr (other _ ((G.mem_neighborFinset _ _).mpr ez) ne))
      have R : b w.1 w.2 = v := by
        by_contra ne
        exact (mem_sdiff.mp k).2 ((mem _ _).mpr (other _ ((G.mem_neighborFinset _ _).mpr
          (edge _ _)) ne))
      exact L.trans R.symm
    subst w
    rfl
  have lim := Fintype.card_le_of_injective f one
  rw [Fintype.card_sigma,Fintype.card_coe,Fintype.sum_prod_type] at lim
  simp only [Fintype.card_coe] at lim
  have low : Fintype.card I * K ≤ B.card := by
    apply le_trans _ lim
    simpa only [sum_const,card_univ,smul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => lower i))
  exact not_lt_of_ge low budget

end FarCycles.Star

end

section

namespace FarCycles.Star
open SimpleGraph SignedFactor Finset
open Fin.NatCast
variable {V I : Type} {G : SimpleGraph V} {n d : ℕ} {u w : V} {e : G.Adj u w}

/-- Test only paths to the centers of stars against the blocked set.
A chosen child endpoint will lie on a cycle disjoint from the old set. -/
theorem clean [Fintype I] (T : Fan e (d+1) I) {F : Finset V} (B : Finset V)
    (blocked : ∀ z (p : G.Walk w z) (h : G.Adj u w), (Walk.cons h p).IsPath →
      p.length = d → (∃ x ∈ p.support, x ∈ F) → z ∈ B) :
    ∃ X : Finset I, Fintype.card I ≤ X.card + B.card ∧
      ∀ i ∈ X, ∀ j z, z ∈ (T.walk i j).support → z ≠ T.point i j → z ∉ F := by
  classical
  let X := univ.filter fun i => T.point i none ∉ B
  let Y := univ \ X
  have bad (i : Y) : T.point i.val none ∈ B := Classical.byContradiction fun h =>
    (mem_sdiff.mp i.property).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  let code := fun i : Y => (⟨_,bad i⟩ : B)
  have inj : Function.Injective code := by
    intro i j h
    have hev : T.point i.val none = T.point j.val none := congrArg Subtype.val h
    exact Subtype.ext (T.center hev)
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

/-- An incoming edge exterior to a shortest cycle ensures first contact.
Any earlier hit gives another short path from the contact along the cycle. -/
theorem first {r : ℕ} {family : Fin r → (cycleGraph (2*n)).Copy G} (g : LongGirth G n) (D : DyadicCover.Mark family) {x : V} (hx : x ∈ Set.range D)
    (p : G.Walk w x) (hp : p.IsPath) (lp : p.length ≤ n) (start : w ∉ Set.range D)
    (out : p.penultimate ∉ Set.range D) :
    ∀ z ∈ p.support, z ∈ Set.range D → z = x := by
  classical
  obtain ⟨i,rfl⟩ := hx
  rintro _ hz ⟨j,rfl⟩
  by_contra ne
  have h : D j ∈ p.reverse.support := by simpa using hz
  obtain ⟨q,hq,lq,ins⟩ := arc_shortest D.cycle i j
  have ht := p.reverse.length_takeUntil_lt_length h (fun e => start ⟨j,e⟩)
  rw [Walk.length_reverse] at ht
  have eq := g.unique (hp.reverse.takeUntil h) hq (by have := distance_bound i j; omega)
  apply out
  rw [← Walk.snd_reverse,← Walk.snd_takeUntil ne p.reverse h,eq]
  exact ins _ (q.getVert_mem_support 1)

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

/-- Find an entrance at either of the last two disjoint star bands.
Two shortenable prefixes pay only one quarter of the obstruction cost
for the earlier band. -/
theorem pick {r : ℕ} {family : Fin r → (cycleGraph (2*n)).Copy G}
    (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    (A : V → Finset (DyadicCover.Mark family)) {K : ℕ} (sz : ∀ v, (A v).card = K)
    (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (big : 18 ≤ n) (eq : d+1=n) (edge : G.Adj u w) (F : Finset V)
    (safe : Clear G d u w F) (B : Finset (V × DyadicCover.Mark family))
    (budget : 36*B.card + 45*(121*(3*d+4))*K < 225*2^(d-3)*K) :
    ∃ (D : DyadicCover.Mark family) (i : Port n) (p : G.Walk w (D i)),
      p.IsPath ∧ p.length ≤ d+1 ∧ (∀ z ∈ p.support, z ≠ D i → z ∉ F) ∧
      p.penultimate ∉ Set.range D ∧ (D i,D) ∉ B := by
  classical
  by_contra bad
  have test (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ d) (R : Finset V)
      (blocked : ∀ z (p : G.Walk w z) (h : G.Adj u w), (Walk.cons h p).IsPath →
        p.length = k → (∃ x ∈ p.support, x ∈ F) → z ∈ R)
      (P : V × DyadicCover.Mark family → Prop) [DecidablePred P]
      (whereP : ∀ z (p : G.Walk w z), p.IsPath → k ≤ p.length → p.length ≤ k+1 →
        ∀ D, P (z,D)) :
      2^k*K ≤ (B.filter P).card + R.card*K := by
    obtain ⟨E,ce,⟨T⟩⟩ := stars g hd edge (by omega : 2 ≤ k+1) (by omega)
    obtain ⟨X,cx,free⟩ := clean T R blocked
    rw [Fintype.card_coe,ce,Nat.add_sub_cancel] at cx
    apply (Nat.mul_le_mul_right K cx).trans
    rw [add_mul]
    apply Nat.add_le_add_right
    rw [← Fintype.card_coe]
    by_contra! few
    let a := fun (i : X) j => T.point i.val j
    let b := fun (i : X) j => (T.walk i.val j).penultimate
    have length (i : X) (j : Option Bool) :
        k ≤ (T.walk i.val j).length ∧ (T.walk i.val j).length ≤ k+1 := by
      rw [T.length]
      cases j <;> simp
    have adj (i : X) (j : Option Bool) : G.Adj (a i j) (b i j) :=
      ((T.walk i.val j).adj_penultimate
        (Walk.not_nil_iff_lt_length.mpr (lo.trans (length i j).1))).symm
    have inj : ∀ i j l m, a i j = a l m → b i j = b l m → (i,j)=(l,m) := by
      intro i j l m h h'
      have he := T.inject i.val j l.val m h h'
      exact Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Prod.mk.inj he).2
    obtain ⟨i,j,D,t,he,out,good⟩ := select g (by omega) hd A sz mem a b adj inj
      (fun i => T.parent i.val) (fun i => T.all i.val) _ few
    let p := (T.walk i.val j).copy rfl he
    have hp : p.IsPath := (Walk.isPath_copy _ _ _).mpr (T.valid i.val j).of_cons
    have lp : k ≤ p.length ∧ p.length ≤ k+1 := by
      unfold p
      rw [Walk.length_copy]
      exact length i j
    apply bad
    refine ⟨D,t,p,hp,by omega,?_,?_,fun h => good (mem_filter.mpr
      ⟨h,whereP _ p hp lp.1 lp.2 D⟩)⟩
    · unfold p
      rw [Walk.support_copy]
      exact fun z hz ne => free _ i.property j z hz (fun h => ne (h.trans he))
    · have pc {v l : V} (r : G.Walk w v) (h : v=l) :
          (r.copy rfl h).penultimate = r.penultimate := by subst l; rfl
      unfold p
      rw [pc]
      exact out
  obtain ⟨R,cR,hR⟩ := safe
  let P := fun x : V × DyadicCover.Mark family => ∃ p : G.Walk w x.1, p.IsPath ∧ p.length < d
  obtain ⟨S,cS,hS⟩ := shorten g hd edge (k:=d-1) (by omega) F R (by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
    exact hR)
  obtain ⟨T,cT,hT⟩ := shorten g hd edge (k:=d-2) (by omega) F S (by
    rw [show d-2+1=d-1 by omega]
    exact hS)
  have late := test d (by omega) le_rfl R hR (fun x => ¬P x) (by
    intro z p hp l u D
    rintro ⟨q,hq,s⟩
    have e := g.unique hp hq (by omega)
    have := congrArg Walk.length e
    omega)
  have early := test (d-2) (by omega) (by omega) T hT P
    (fun _ p hp _ hi _ => ⟨p,hp,by omega⟩)
  have sum := card_filter_add_card_filter_not (s:=B) P
  have one := Nat.mul_le_mul_right K cR
  have two := Nat.mul_le_mul_right K cS
  have three := Nat.mul_le_mul_right K cT
  rw [show 2^d = 8*2^(d-3) by rw [show 8=2^3 by decide,← pow_add,Nat.add_sub_of_le (by omega)]] at late
  rw [show 2^(d-2) = 2*2^(d-3) by rw [← pow_succ',show d-3+1=d-2 by omega]] at early
  rw [add_mul, mul_assoc 3] at one
  rw [mul_assoc] at two three late early
  rw [mul_assoc 45,mul_assoc 225] at budget
  omega

def Cost (n d f q : ℕ) := 32*(f*(d+5)+3*q*(d+1))+18*(2*n)*(f+q+2)+45*(121*(3*d+4))

theorem step (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    (regular : DyadicCover.Regular G (2*n))
    (big : 18 ≤ n) (eq : d+1=n) (edge : G.Adj u w) (F : Finset V)
    {q : ℕ} (thick : DyadicCover.Thick G F q)
    (budget : Cost n d F.card q < 225*2^(d-3))
    (safe : Clear G d u w F) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 4) :
    ∃ (D : (cycleGraph (2*n)).Copy G) (i j : Port n) (q : G.Walk w (D i)),
      q.IsPath ∧ q.length ≤ d+1 ∧ (∀ z ∈ q.support, z ∉ F) ∧
      (∀ z ∈ q.support, z ∈ Set.range D → z = D i) ∧
      (∀ k, D k ∉ F) ∧ i ≠ j ∧ distance i j = t ∧ ∀ a ∉ Set.range D, Fresh G d (D j) a F := by
  classical
  obtain ⟨r,family,A,K,pos,sz,mem⟩ := DyadicCover.uniform regular
  obtain ⟨U,cu,ready⟩ := sparse g (by omega) hd A sz mem d (by omega) F thick
  obtain ⟨B,cb,charge⟩ := obstruction g (by omega) hd A sz mem (insert w F)
    (thick.add w) U (t : Port n)
  have overall : 36*B.card + 45*(121*(3*d+4))*K < 225*2^(d-3)*K := by
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right budget pos)
    have c : (insert w F).card+(q+1) ≤ F.card+q+2 := by
      have := card_insert_le w F
      omega
    have add := Nat.mul_le_mul_right K (Nat.mul_le_mul_right (2*n) c)
    unfold Cost
    ring_nf at add cu cb ⊢
    omega
  obtain ⟨D,k,p,hp,lp,free,out,live⟩ := pick g hd A sz mem big eq edge F safe B overall
  have good : (D (k+(t : Port n)),D) ∉ U := fun h => live (charge D k (Or.inl h))
  have avoid (i : Port n) : D i ∉ insert w F := fun h => live (charge D k (Or.inr ⟨i,h⟩))
  have miss (i : Port n) : D i ∉ F := fun h => avoid i (mem_insert_of_mem h)
  have start : w ∉ Set.range D := by
    rintro ⟨i,hi⟩
    exact avoid i (mem_insert.mpr (Or.inl hi))
  obtain ⟨ne,dt⟩ := shift k t lo (by omega)
  refine ⟨D.cycle,k,k+(t : Port n),p,hp,lp,?_,first g D ⟨k,rfl⟩ p hp (by omega) start out,
    miss,ne,dt,ready D _ (miss _) good⟩
  intro z hz
  by_cases h : z=D k
  · exact h.symm ▸ miss k
  exact free z hz h

end FarCycles.Star
end

section

/- The connector and its terminal cycle have short internal paths to
their vertices. A fresh exterior edge at the exit cannot re-enter this
set too soon, by uniqueness of short paths. -/
namespace FarCycles
open SimpleGraph SignedFactor
variable {V : Type} {G : SimpleGraph V} {n d : ℕ} [NeZero n]

lemma returns {w : V} (C : (cycleGraph (2*n)).Copy G) {i j : Port n} (ne : j ≠ i) (dt : distance i j ≤ 4)
    (q : G.Walk w (C i)) (hq : q.IsPath) (lq : q.length ≤ d+1)
    (touch : ∀ z ∈ q.support, z ∈ Set.range C → z = C i)
    (v : V) (hv : v ∈ Set.range C ∨ v ∈ q.support) :
    ∃ p : G.Walk (C j) v, p.IsPath ∧ p.length ≤ max n (d+5) ∧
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

/-- A return from the outgoing edge to its own sector can leave
only a short tail. Charge a ball around each possible return. -/
lemma protection [Fintype V] [DecidableRel G.Adj] (g : LongGirth G n) (hd : ∀ x, G.degree x=3) (eq : d+1=n) {w : V}
    (C : (cycleGraph (2*n)).Copy G) {i j : Port n} (ne : j ≠ i) (dt : distance i j ≤ 4)
    (q : G.Walk w (C i)) (hq : q.IsPath) (lq : q.length ≤ d+1)
    (touch : ∀ z ∈ q.support, z ∈ Set.range C → z = C i) {a : V} (outside : a ∉ Set.range C)
    {F : Finset V} (safe : Fresh G d (C j) a F)
    (A : Finset V) (sz : A.card ≤ 3*d+4)
    (cover : ∀ z, z ∈ Set.range C ∨ z ∈ q.support → z ∈ A)
    (T : Finset V) (sub : ∀ z ∈ T, (z ∈ Set.range C ∨ z ∈ q.support) ∨ z ∈ F) :
    Clear G d (C j) a T := by
  classical
  obtain ⟨B,small,miss⟩ := safe
  have ex (v : V) := DyadicCover.ball hd v 4
  choose nbr bnd one using ex
  have cap := Hit.union_bound A nbr 121 (fun x _ => by have := bnd x; norm_num at this; omega)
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
      ⟨v,cover _ inside,one v z (p.dropUntil v hv) (by omega)⟩)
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
  size : area.card ≤ 3*n+1
  thick : DyadicCover.Thick G area 1
  enters : w ∈ area
  leaves : stop ∈ area
  fromStart : ∀ v ∈ area, Near G area w v (2*n)
  toStop : ∀ v ∈ area, Near G area v stop (d+5)
  base : ℕ
  pos : 1 ≤ base
  short : base ≤ d+t+2
  vary : ∀ x : ℕ, x ≤ 1 → Route G area w stop (base + 2*((n-t)*x))

variable [Fintype V] [DecidableRel G.Adj] [NeZero n]

theorem sector (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    (regular : DyadicCover.Regular G (2*n))
    (big : 18 ≤ n) (eq : d+1=n)
    {u w : V} (e : G.Adj u w) (F : Finset V) {b : ℕ}
    (thick : DyadicCover.Thick G F b) (small : Star.Cost n d F.card b < 225*2^(d-3))
    (safe : Clear G d u w F) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 4) :
    ∃ (S : Sector G n d t w) (a : V), G.Adj S.stop a ∧ Disjoint S.area F ∧
      ∀ T : Finset V, (∀ z ∈ T, z ∈ S.area ∨ z ∈ F) → Clear G d S.stop a T := by
  classical
  obtain ⟨D,i,j,q,hq,lq,avoid,touch,free,ne,dt,far⟩ :=
    Star.step g hd regular big eq e F thick small safe t lo hi
  obtain ⟨a,ea,ha⟩ := exterior g (by omega) hd D j
  let A := Finset.univ.image D ∪ q.support.toFinset
  have mem (z : V) : z ∈ A ↔ z ∈ Set.range D ∨ z ∈ q.support := by
    simp [A,Set.mem_range]
  have size : A.card ≤ 3*n+1 := by
    have hc := Finset.card_image_le (s := (Finset.univ : Finset (Fin (2*n)))) (f := D)
    rw [Finset.card_univ,Fintype.card_fin] at hc
    have hp := List.toFinset_card_le (l := q.support)
    rw [Walk.length_support] at hp
    exact (Finset.card_union_le _ _).trans (by omega)
  have solid : DyadicCover.Thick G A 1 := by
    refine ⟨{w},by simp,?_⟩
    intro z hz hn
    by_cases h : z ∈ Set.range D
    · obtain ⟨k,rfl⟩ := h
      have ne : k-1 ≠ k+1 := by
        simp only [ne_eq,sub_eq_iff_eq_add,add_assoc k,left_eq_add]
        intro h
        have he := congrArg Fin.val h
        rw [Fin.val_zero,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2*n),
          Nat.mod_eq_of_lt (by omega : 1+1 < 2*n)] at he
        omega
      exact ⟨D (k-1),D (k+1),D.toHom.map_rel ((port_adj_iff k (k-1)).mpr (Or.inr rfl)),
        D.toHom.map_rel (next_port k),D.injective.ne ne,
        (mem _).mpr (Or.inl ⟨_,rfl⟩),(mem _).mpr (Or.inl ⟨_,rfl⟩)⟩
    exact DyadicCover.inside_walk hq (fun x hx => (mem _).mpr (Or.inr hx))
      (((mem z).mp hz).resolve_left h) (fun e => hn (Finset.mem_singleton.mpr e))
      (fun e => h ⟨i,e.symm⟩)
  have forward (z : V) (hz : z ∈ A) : Near G A w z (2*n) := by
    rcases (mem z).mp hz with ⟨k,rfl⟩|v
    · obtain ⟨p,_,lp,hp⟩ := arc_shortest D i k
      refine ⟨q.append p,by rw [Walk.length_append]; have := distance_bound i k; omega,?_⟩
      intro x hx
      exact (mem x).mpr (((Walk.mem_support_append_iff q p).mp hx).symm.imp (hp x) id)
    · exact ⟨q.takeUntil z v,(q.length_takeUntil_le_length v).trans (by omega),
        fun x hx => (mem x).mpr (Or.inr (q.support_takeUntil_subset_support v hx))⟩
  have back (z : V) (hz : z ∈ A) : Near G A z (D j) (d+5) := by
    obtain ⟨p,_,lp,_,ins⟩ := returns D ne.symm (dt.le.trans hi) q hq lq touch z ((mem z).mp hz)
    refine ⟨p.reverse,by rw [Walk.length_reverse]; omega,?_⟩
    exact fun x hx => (mem x).mpr (ins x (by simpa using hx))
  let S : Sector G n d t w :=
    ⟨A,D j,size,solid,(mem w).mpr (Or.inr q.start_mem_support),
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
  ∀ (u w : V), G.Adj u w → ∀ F : Finset V, F.card ≤ cap*(3*n+1) →
    DyadicCover.Thick G F cap → Clear G d u w F →
    ∃ (B : Block G n) (a : V), B.start = w ∧ G.Adj B.stop a ∧
      Disjoint B.area F ∧ ∀ T : Finset V, (∀ z ∈ T, z ∈ B.area ∨ z ∈ F) → Clear G d B.stop a T

theorem supply (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    (regular : DyadicCover.Regular G (2*n))
    (big : 18 ≤ n) (eq : d+1=n) (cap : ℕ)
    (room : Star.Cost n d ((cap+2)*(3*n+1)) (cap+2) < 225*2^(d-3)) : Rich G n d cap := by
  classical
  intro u w e F small solid safe
  have lim (f : ℕ) (h : f ≤ (cap+2)*(3*n+1)) : Star.Cost n d f (cap+2) < 225*2^(d-3) := by
    apply lt_of_le_of_lt _ room
    unfold Star.Cost
    gcongr
  obtain ⟨S,a,h,hs,next⟩ := sector g hd regular big eq e F
    (solid.weaken (by omega : cap ≤ cap+2)) (lim _ (by rw [add_mul]; omega)) safe 1 le_rfl (by decide)
  have sz := S.size
  have sz2 : (S.area ∪ F).card ≤ (cap+1)*(3*n+1) :=
    (Finset.card_union_le _ _).trans (by rw [add_mul]; omega)
  have solid2 := S.thick.union solid
  obtain ⟨T,b,hb,hb',next2⟩ := sector g hd regular big eq h (S.area ∪ F)
    (solid2.weaken (by omega : 1+cap ≤ cap+2)) (lim _ (by rw [add_mul] at sz2 ⊢; omega))
    (next _ (fun _ => Finset.mem_union.mp)) 2 (by decide) (by decide)
  obtain ⟨sep,tf⟩ := Finset.disjoint_union_right.mp hb'
  have szt := T.size
  have sz3 : (T.area ∪ (S.area ∪ F)).card ≤ (cap+2)*(3*n+1) :=
    (Finset.card_union_le _ _).trans (by rw [add_mul] at sz2 ⊢; omega)
  obtain ⟨U,c,hc,hc',ready⟩ := sector g hd regular big eq hb (T.area ∪ (S.area ∪ F))
    ((T.thick.union solid2).weaken (by omega : 1+(1+cap) ≤ cap+2)) (lim _ sz3)
    (next2 _ (fun _ => Finset.mem_union.mp)) 4 (by decide) le_rfl
  obtain ⟨ut,hs'⟩ := Finset.disjoint_union_right.mp hc'
  obtain ⟨us,uf⟩ := Finset.disjoint_union_right.mp hs'
  let A := (S.area ∪ T.area) ∪ U.area
  have size : A.card ≤ 3*(3*n+1) := (Finset.card_union_le _ _).trans (by
    have := U.size
    have := Finset.card_union_le S.area T.area
    omega)
  have enter : w ∈ A := Finset.mem_union_left _ (Finset.mem_union_left _ S.enters)
  have leave : U.stop ∈ A := Finset.mem_union_right _ U.leaves
  have first (v : V) (hv : v ∈ S.area ∪ T.area) :
      Near G (S.area ∪ T.area) w v (d+5+2*n+1) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (S.fromStart v s).weaken Finset.subset_union_left (by omega)
    · exact (S.toStop _ S.enters).cross (T.fromStart _ t) h (by omega)
  have second (v : V) (hv : v ∈ S.area ∪ T.area) :
      Near G (S.area ∪ T.area) v T.stop (2*(d+5)+1) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (S.toStop _ s).cross (T.toStop _ T.enters) h (by omega)
    · exact (T.toStop v t).weaken Finset.subset_union_right (by omega)
  have fromA (v : V) (hv : v ∈ A) : Near G A w v (5*n) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (first _ s).weaken Finset.subset_union_left (by omega)
    · exact (second _ (Finset.mem_union_left _ S.enters)).cross (U.fromStart _ t) hb (by omega)
  have toA (v : V) (hv : v ∈ A) : Near G A v U.stop (5*n) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (second _ s).cross (U.toStop _ U.enters) hb (by omega)
    · exact (U.toStop v t).weaken Finset.subset_union_right (by omega)
  have routes (x y z : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
      Route G A w U.stop (S.base+T.base+U.base+2*((n-1)*x+(n-2)*y+(n-4)*z)) := by
    have r := ((S.vary x hx).join (T.vary y hy) h sep.symm).join (U.vary z hz) hb
      (Finset.disjoint_union_left.mpr ⟨us.symm,ut.symm⟩)
    rw [show S.base+T.base+U.base+2*((n-1)*x+(n-2)*y+(n-4)*z) =
      S.base+2*((n-1)*x)+(T.base+2*((n-2)*y))+(U.base+2*((n-4)*z)) by ring]
    exact r
  let B : Block G n := ⟨A,w,U.stop,size,(S.thick.union T.thick).union U.thick,enter,leave,
    fromA,toA,S.base+T.base+U.base,by have := S.pos; omega,
    by have := S.short; have := T.short; have := U.short; omega,routes⟩
  refine ⟨B,c,rfl,hc,Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hs,tf⟩,uf⟩,?_⟩
  intro W sub
  apply ready
  intro z hz
  rcases sub z hz with ha|hf
  · rcases Finset.mem_union.mp ha with x|y
    · rcases Finset.mem_union.mp x with s|t
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_union_left _ s))
      · exact Or.inr (Finset.mem_union_left _ t)
    · exact Or.inl y
  · exact Or.inr (Finset.mem_union_right _ (Finset.mem_union_right _ hf))

end FarCycles
end

section

namespace FarCycles
def span (n : ℕ) := if n≤22 then 23 else 4*n
def reachCap (n : ℕ) := 3*(2*span n+1)
abbrev Plenty {V : Type} (G : SimpleGraph V) (n d : ℕ) := Rich G n d (reachCap n)

theorem plenty_room {n d : ℕ} (hn : 20 ≤ n) (eq : d+1=n) :
    Star.Cost n d ((reachCap n+2)*(3*n+1)) (reachCap n+2) < 225*2^(d-3) := by
  by_cases h : n ≤ 22
  · subst n
    have ll : 19 ≤ d := by omega
    have uu : d ≤ 21 := by omega
    interval_cases d <;> norm_num [Star.Cost,reachCap,span]
  let C (k : ℕ) := 3*(2*(4*(k+1))+1)
  let K (k : ℕ) := Star.Cost (k+1) k ((C k+2)*(3*k+4)) (C k+2)
  have grow (k : ℕ) (hk : 22 ≤ k) : K k < 225*2^(k-3) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num [K,Star.Cost,C]
    | succ k hk ih =>
      have scale : K (k+1) ≤ K k * 2 := by
        obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hk
        rw [hz]
        unfold K C Star.Cost
        ring_nf
        omega
      rw [show k+1-3=k-3+1 by omega,pow_succ,← mul_assoc]
      exact scale.trans_lt (Nat.mul_lt_mul_of_pos_right ih (by decide))
  rw [reachCap,span,if_neg h,← eq]
  rw [show 3*(d+1)+1=3*d+4 by omega]
  exact grow d (by omega)
end FarCycles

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


theorem long_gate {m : ℕ} (hn : 20 ≤ n) (hr : span n ≤ r)
    (hm : m ≤ (3*n+10)*r+32*n) (he : Even m) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ x ≤ r, ∃ y ≤ r, ∃ z ≤ r,
      2^k = m + 2*((n-1)*x+(n-2)*y+(n-4)*z) := by
  obtain ⟨v,hv⟩ := he
  have ex : ∃ k : ℕ, 2 ≤ k ∧ ∃ x ≤ r, ∃ y ≤ r, ∃ z ≤ r,
      2^k = v+((n-1)*x+(n-2)*y+(n-4)*z) := by
    by_cases small : n ≤ 22
    · rw [span,if_pos small] at hr
      interval_cases n
      · exact DyadicCover.even20 hr (by omega)
      · exact DyadicCover.even21 hr (by omega)
      · exact DyadicCover.even22 hr (by omega)
    rw [span,if_neg small] at hr
    have bound : 2*v ≤ (3*n+10)*r+32*n := by omega
    have num : 2*((n-2)*(n-3))+(n-4) ≤ ((n-1)+(n-2))*r ∧
        v+3*((n-2)*(n-3)) ≤ ((n-1)+(n-2)+(n-4))*r := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hr
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (by omega : 23 ≤ n)
      rw [hj,hi] at bound ⊢
      rw [show (23+i)-1=22+i by omega]
      rw [show (23+i)-2=21+i by omega]
      rw [show (23+i)-3=20+i by omega]
      rw [show (23+i)-4=19+i by omega]
      ring_nf at bound ⊢
      omega
    have p : DyadicCover.Three (n-1) (n-2) (n-4) ((n-2)*(n-3)) r := by
      apply DyadicCover.translate (by omega) num.1
      intro w l h
      rw [add_mul,add_comm ((n-1)*r)] at h
      obtain ⟨x,hx,y,hy,e⟩ := central (by omega : 3 ≤ n) l h
      exact ⟨y,hy,x,hx,e.trans (add_comm _ _)⟩
    exact p.power (DyadicCover.dyadic v _ (by nlinarith [show 2 ≤ n-2 by omega, show 2 ≤ n-3 by omega]) num.2)
  obtain ⟨k,hk,x,hx,y,hy,z,hz,e⟩ := ex
  refine ⟨k+1,by omega,x,hx,y,hy,z,hz,?_⟩
  rw [pow_succ,e,hv]
  ring
end FarCycles.Chain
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

theorem patch_thick (xs : List (Block G n)) :
    DyadicCover.Thick G (patch xs) (3*xs.length) := by
  induction xs with
  | nil => exact DyadicCover.Thick.empty _ _
  | cons A xs ih =>
    rw [List.length_cons,Nat.mul_succ]
    exact ih.union A.thick

theorem patch_size (xs : List (Block G n)) : (patch xs).card ≤ 3*(3*n+1)*xs.length := by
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

/- A segment has a base route and three independent counts of increments.
Each new block can contribute one increment of each kind. -/
namespace FarCycles.Chain
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n r : ℕ} {a b : V} {S : Finset V}

def Choices (G : SimpleGraph V) (n : ℕ) (S : Finset V) (a b : V) (r : ℕ) : Prop :=
  ∃ m, r ≤ m ∧ m ≤ (3*n+10)*r ∧ ∀ x y z : ℕ, x ≤ r → y ≤ r → z ≤ r →
    Part G S a b (m + 2*((n-1)*x+(n-2)*y+(n-4)*z))

theorem split_count (x : ℕ) (hx : x ≤ r+1) : ∃ i j, i ≤ r ∧ j ≤ 1 ∧ x = i+j := by
  by_cases h : x ≤ r
  · exact ⟨x,0,h,by decide,rfl⟩
  · exact ⟨r,1,le_rfl,le_rfl,by omega⟩

theorem no_choices (G : SimpleGraph V) (n : ℕ) (S : Finset V) (b : V) :
    Choices G n S b b 0 := by
  refine ⟨0,le_rfl,Nat.zero_le _,?_⟩
  intro x y z hx hy hz
  exact Or.inl ⟨rfl,by simp [Nat.eq_zero_of_le_zero hx,Nat.eq_zero_of_le_zero hy,Nat.eq_zero_of_le_zero hz]⟩

variable [DecidableEq V]

theorem Choices.extend (hc : Choices G n S a b r) (B : Block G n)
    (h : G.Adj b B.start) (hd : Disjoint S B.area) :
    Choices G n (S ∪ B.area) a B.stop (r+1) := by
  obtain ⟨m,hm,hm',routes⟩ := hc
  refine ⟨m+B.base,Nat.add_le_add hm B.pos,?_,?_⟩
  · rw [Nat.mul_succ]
    exact Nat.add_le_add hm' B.short
  intro x y z hx hy hz
  obtain ⟨i,j,hi,hj,rfl⟩ := split_count x hx
  obtain ⟨k,l,hk,hl,rfl⟩ := split_count y hy
  obtain ⟨a,b,ha,hb,rfl⟩ := split_count z hz
  have p := (routes i k a hi hk ha).extend (B.routes j l b hj hl hb) h hd
  rw [show m+B.base + 2*((n-1)*(i+j)+(n-2)*(k+l)+(n-4)*(a+b)) =
    (m + 2*((n-1)*i+(n-2)*k+(n-4)*a)) + (B.base + 2*((n-1)*j+(n-2)*l+(n-4)*b)) by ring]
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

theorem Part.join {a b c : V} {S T : Finset V} {m l : ℕ} (p : Part G S a b m)
    (q : Part G T b c l) (sep : Disjoint S T) : Part G (S ∪ T) a c (m+l) := by
  rcases q with ⟨rfl,rfl⟩|⟨v,h,q⟩
  · rw [Nat.add_zero]
    rcases p with h|⟨w,e,p,sp,lp,hp⟩
    · exact Or.inl h
    · exact Or.inr ⟨w,e,p,sp,lp,fun z hz => Finset.mem_union_left _ (hp z hz)⟩
  · exact p.extend q h sep

lemma odd_if_lost (hn : 20 ≤ n) (hr : span n ≤ r)
    (none : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    {S T : Finset V} {a b c : V} {m l : ℕ} (lower : r ≤ m)
    (upper : m+l ≤ (3*n+10)*r+32*n)
    (motion : ∀ x y z : ℕ, x ≤ r → y ≤ r → z ≤ r →
      Part G S a b (m + 2*((n-1)*x+(n-2)*y+(n-4)*z)))
    (edge : G.Adj b c) (back : Route G T c a l) (sep : Disjoint S T) :
    (m+l)%2 = 1 := by
  by_contra bad
  have he : Even (m+l) := Nat.even_iff.mpr (by omega)
  obtain ⟨k,hk,x,hx,y,hy,z,hz,eq⟩ := long_gate hn hr upper he
  have lowerSpan : 3 ≤ span n := by unfold span; split <;> omega
  have hc := ((motion x y z hx hy hz).extend back edge sep).close (by omega)
  rw [add_right_comm,← eq] at hc
  exact none ⟨k,hk,hc⟩

/-- Two remote contacts and the end of the chain determine three possible
closures. In a counterexample these would all have odd length. -/
lemma fork (hn : 20 ≤ n) {s : ℕ} (hr : span n ≤ r) (hs : span n ≤ s)
    (none : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    {S T U X : Finset V} {a b c e w t : V}
    {h k l j : ℕ} (sh : h ≤ 12*n+1) (sk : k ≤ 3*n+10)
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
  have motion (x y z : ℕ) (hx : x ≤ r+s) (hy : y ≤ r+s) (hz : z ≤ r+s) :
      Part G (S ∪ X ∪ T) a t (m+k+m'+2*((n-1)*x+(n-2)*y+(n-4)*z)) := by
    have split (v : ℕ) (hv : v ≤ r+s) : ∃ i ≤ r, ∃ j ≤ s, v=i+j :=
      ⟨min v r,min_le_right _ _,v-min v r,by omega,by omega⟩
    obtain ⟨i,hi,u,hu,rfl⟩ := split x hx
    obtain ⟨j',hj,v,hv,rfl⟩ := split y hy
    obtain ⟨l',hl,d,hd,rfl⟩ := split z hz
    have route := ((f i j' l' hi hj hl).extend p e1 ss.2).join (g u v d hu hv hd)
      (Finset.disjoint_union_left.mpr ⟨st,tt.2.symm⟩)
    rw [show m+k+m'+2*((n-1)*(i+u)+(n-2)*(j'+v)+(n-4)*(l'+d)) =
      m+2*((n-1)*i+(n-2)*j'+(n-4)*l')+k+
        (m'+2*((n-1)*u+(n-2)*v+(n-4)*d)) by ring]
    exact route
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
lemma approach (ld : d+1=n) (supply : Plenty G n d)
    {xs : List (Block G n)} {b w : V} (live : Live G n d xs b w)
    (maximality : ∀ (B : Block G n) (z : V), ¬ Live G n d (B::xs) B.stop z)
    (F : Finset V) (sub : F ⊆ patch xs) (sz : F.card ≤ reachCap n*(3*n+1))
    (thick : DyadicCover.Thick G F (reachCap n)) :
    ∃ z ∈ patch xs, ∃ p : G.Walk w z, p.length ≤ 7*n ∧ ∀ v ∈ p.support, v ∉ F := by
  obtain ⟨run,adj,clear⟩ := live
  obtain ⟨B,a,rfl,edge,fresh,next⟩ := supply b w adj F sz thick (clear.mono sub)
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

lemma force (ld : d+1=n) (supply : Plenty G n d)
    {xs : List (Block G n)} {b w : V} (live : Live G n d xs b w)
    (maximality : ∀ (B : Block G n) (z : V), ¬ Live G n d (B::xs) B.stop z)
    (F : Finset V) (sub : F ⊆ patch xs) (sz : F.card ≤ reachCap n*(3*n+1))
    (thick : DyadicCover.Thick G F (reachCap n)) :
    ∃ pre A post, xs = pre++A::post ∧ Touch G n (patch xs) w A ∧ ¬ A.area ⊆ F := by
  obtain ⟨z,hz,p,lp,free⟩ := approach ld supply live maximality F sub sz thick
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
theorem separated (hn : 20 ≤ n) (ld : d+1=n) (supply : Plenty G n d)
    {xs : List (Block G n)} {b w : V} (live : Live G n d xs b w)
    (maximality : ∀ (B : Block G n) (z : V), ¬ Live G n d (B::xs) B.stop z) :
    ∃ newer B mid A old, xs = newer++B::(mid++A::old) ∧
      span n ≤ newer.length ∧ span n ≤ mid.length ∧
      Touch G n (patch xs) w A ∧ Touch G n (patch xs) w B := by
  classical
  have cap : 3*(3*n+1)*span n + (3*(3*n+1)*span n + 3*(3*n+1)) =
      reachCap n*(3*n+1) := by unfold reachCap; ring
  let X := patch (xs.take (span n))
  have size : X.card ≤ 3*(3*n+1)*span n := by
    refine (patch_size _).trans ?_
    have h := Nat.mul_le_mul_left (3*(3*n+1)) (List.length_take_le (span n) xs)
    exact h.trans (le_of_eq (by ring))
  have solid : DyadicCover.Thick G X (3*span n) :=
    (patch_thick _).weaken (Nat.mul_le_mul_left _ (List.length_take_le _ _))
  let P (i : ℕ) := ∃ pre B post, xs = pre++B::post ∧ pre.length=i ∧
      span n ≤ i ∧ Touch G n (patch xs) w B
  have occ : ∃ i, P i := by
    obtain ⟨pre,B,post,eq,hb,hx⟩ := force ld supply live maximality X
      (subset_take xs _) (by omega) (solid.weaken (by unfold reachCap; omega))
    refine ⟨_,pre,B,post,eq,rfl,?_,hb⟩
    by_contra! h
    apply hx
    unfold X
    rw [eq]
    exact patch_prefix _ _ _ h
  obtain ⟨pre,B,post,eq,len,long,hb⟩ := Nat.find_spec occ
  let Y := patch ((B::post).take (span n+1))
  have sizeY : Y.card ≤ 3*(3*n+1)*span n+3*(3*n+1) := by
    refine (patch_size _).trans ?_
    exact (Nat.mul_le_mul_left _ (List.length_take_le _ _)).trans (le_of_eq (by ring))
  have solidY : DyadicCover.Thick G Y (3*(span n+1)) :=
    (patch_thick _).weaken (Nat.mul_le_mul_left _ (List.length_take_le _ _))
  have sub : X ∪ Y ⊆ patch xs := by
    apply Finset.union_subset (subset_take _ _)
    rw [eq,patch_cat]
    exact (subset_take _ _).trans Finset.subset_union_right
  obtain ⟨l,A,r,eq',ha,avoid⟩ := force ld supply live maximality (X ∪ Y) sub
    ((Finset.card_union_le _ _).trans (by omega))
    ((solid.union solidY).weaken (by unfold reachCap; omega))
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

theorem resolve (hn : 20 ≤ n)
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
    simpa using B.routes 0 0 0 (by decide) (by decide) (by decide)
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
theorem without_coloring (hn : 20 ≤ n) (ld : d+1=n) (supply : Plenty G n d)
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

/-- The regularly covered cubic even-girth case above the stated
girth threshold, with no assumption on overlap of shortest cycles. -/
theorem even_high {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 3) (reg : DyadicCover.Regular G G.girth)
    (large : 39 ≤ G.girth) (even : Even G.girth) :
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
  let d := n-1
  rw [hn] at reg
  have make := supply g hd reg (d := d) (by omega) (by dsimp [d]; omega)
    (reachCap n) (plenty_room (by omega) (by dsimp [d]; omega))
  exact without_coloring (by omega) (show d+1=n by dsimp [d]; omega) make (C.toHom.map_rel (SignedFactor.next_port 0))

end FarCycles


end

section

section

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

/- A block has room for three independently flippable arcs. Path lengths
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
  size : area.card ≤ 3*(3*n+3)
  thick : DyadicCover.Thick G area 3
  enters : start ∈ area
  leaves : stop ∈ area
  fromStart : ∀ v ∈ area, Near G area start v (5*n)
  toStop : ∀ v ∈ area, Near G area v stop (5*n)
  base : ℕ
  pos : 1 ≤ base
  short : base ≤ 3*n+13
  routes : ∀ x y z : ℕ, x ≤ 1 → y ≤ 1 → z ≤ 1 →
    Route G area start stop (base + ((2*n-1)*x + (2*n-3)*y + (2*n-7)*z))

def Fresh (G : SimpleGraph V) (d : ℕ) (u w : V) (F : Finset V) : Prop :=
  ∃ B : Finset V, B.card ≤ 3*2^(d-3) ∧ ∀ z (p : G.Walk w z) (h : G.Adj u w),
    (Walk.cons h p).IsPath → p.length = d → (∃ x ∈ p.support, x ∈ F) → z ∈ B

def Clear (G : SimpleGraph V) (d : ℕ) (u w : V) (F : Finset V) : Prop :=
  ∃ B : Finset V, B.card ≤ 3*2^(d-3)+364*(3*d+3) ∧ ∀ z (p : G.Walk w z) (h : G.Adj u w),
    (Walk.cons h p).IsPath → p.length = d → (∃ x ∈ p.support, x ∈ F) → z ∈ B

end OddFarCycles

namespace OddFarCycles
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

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

section

/- Count ordered endpoint pairs, reserving one position on a path
of prescribed length. The graph may have arbitrary girth. -/
namespace OddFarCycles.Hit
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

end OddFarCycles.Hit
end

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
    {u w : V} (e : G.Adj u w) (k : ℕ) (hk : k ≤ n) :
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

/-- Seldom-entered forbidden sets retain many binary prefixes even two levels earlier. -/
theorem shorten (g : LongGirth G n) (hd : ∀ x, G.degree x = 3) {u w : V} (e : G.Adj u w)
    {k : ℕ} (hk : k+1 ≤ n) (F B : Finset V)
    (bad : ∀ z (p : G.Walk w z) (h : G.Adj u w), (Walk.cons h p).IsPath →
      p.length = k+1 → (∃ x ∈ p.support, x ∈ F) → z ∈ B) :
    ∃ E : Finset V, 2*E.card ≤ B.card ∧
      ∀ z (p : G.Walk w z) (h : G.Adj u w), (Walk.cons h p).IsPath →
        p.length = k → (∃ x ∈ p.support, x ∈ F) → z ∈ E := by
  classical
  let E := Finset.univ.filter (fun z => ∃ p : G.Walk w z, (Walk.cons e p).IsPath ∧
       p.length = k ∧ ∃ x ∈ p.support, x ∈ F)
  refine ⟨E,?_,fun _ p _ hp lp hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp,lp,hv⟩⟩
  have ex (x : E) := (Finset.mem_filter.mp x.property).2
  choose p hp len touch using ex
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
  have sub : Finset.univ.image a ⊆ B := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    apply bad _ _ e (valid i) (qlen i)
    obtain ⟨v,hv,hF⟩ := touch i.1
    refine ⟨v,?_,hF⟩
    unfold q
    rw [Walk.support_concat]
    exact List.mem_append_left _ hv
  have lim := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inject,Finset.card_univ,Fintype.card_prod,
    Fintype.card_coe,Fintype.card_bool] at lim
  rwa [mul_comm]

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



/-
Count pairs of a vertex and a shortest cycle through it. Marking an
entrance fixes a unique exit at prescribed offset, so rejecting a cycle
because of the exit costs one mark per bad vertex of the cycle.
-/
namespace OddFarCycles.Star
open Finset
theorem reverse_count {α : Type} [DecidableEq α] (X Y : Finset α) (h : X.card=Y.card) :
    (X \ Y).card = (Y \ X).card := by
  have e := card_sdiff_add_card X Y
  rw [union_comm] at e
  have e' := card_sdiff_add_card Y X
  omega

end OddFarCycles.Star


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
  center : Function.Injective (fun i => point i none)
  inject : ∀ i j k l, point i j = point k l →
    (walk i j).penultimate = (walk k l).penultimate → (i,j)=(k,l)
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
    (hd : ∀ x, G.degree x = 3) (e : G.Adj u w) (lo : 2 ≤ d) (hi : d ≤ n+1) (hn : 2 ≤ n) :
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
  refine ⟨E,card,⟨a,q,valid,lq,prev,?_,fun _ _ h => Subtype.ext h,?_,?_⟩⟩
  · intro i
    exact cover hd (Walk.adj_penultimate (live i)).symm (adj i true) (adj i false)
      (back i true) (back i false) (ne i).symm
  · intro i b j c h hp'
    have bound (x : E) (y : Option Bool) : 1 ≤ (q x y).length ∧ (q x y).length ≤ d := by
      rw [lq]
      cases y <;> simp <;> omega
    have l : (q i b).length = (q j c).length := by
      obtain ⟨h1,h2⟩ := bound i b
      obtain ⟨h3,h4⟩ := bound j c
      have hh := (same g (valid i b).of_cons.dropLast (valid j c).of_cons.dropLast
        (by rw [Walk.length_dropLast,Walk.length_dropLast]; omega) hp').1
      rw [Walk.length_dropLast,Walk.length_dropLast] at hh
      omega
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

/- Each shortest cycle at a vertex chooses exactly one exterior edge.
In a regular cycle cover the corresponding edge weights are symmetric.
The nonbacktracking extension of such weights doubles every row sum. -/
namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {n K : ℕ}
variable [Fintype V] [DecidableRel G.Adj]

theorem exterior_unique {r : ℕ} {family : Fin r → (cycleGraph (2*n+1)).Copy G} [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (D : DyadicCover.Mark family) {v : V} (hv : v ∈ Set.range D) :
    ∃ y ∈ G.neighborFinset v, y ∉ Set.range D ∧
      ∀ z ∈ G.neighborFinset v, z ≠ y → z ∈ Set.range D := by
  obtain ⟨i,rfl⟩ := hv
  obtain ⟨y,hy,miss⟩ := exterior g hn hd D.cycle i
  have ne : i-1 ≠ i+1 := by
    simp only [ne_eq,sub_eq_iff_eq_add,add_assoc i,left_eq_add]
    intro h
    have he := congrArg Fin.val h
    rw [Fin.val_zero,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2*n+1),
      Nat.mod_eq_of_lt (by omega : 1+1 < 2*n+1)] at he
    omega
  have left := D.cycle.toHom.map_rel ((port_adj_iff i (i-1)).mpr (Or.inr rfl))
  have right := D.cycle.toHom.map_rel (next_port i)
  have all := cover hd hy left right (fun h => miss ⟨_,h⟩) (fun h => miss ⟨_,h⟩)
    (D.injective.ne ne)
  refine ⟨y,(G.mem_neighborFinset _ _).mpr hy,miss,?_⟩
  intro z hz h
  rcases all z ((G.mem_neighborFinset _ _).mp hz) with eq|rfl|rfl
  · contradiction
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

def Balanced (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (w : V → V → ℕ) : Prop :=
  (∀ x y, G.Adj x y → w x y = w y x) ∧
  ∀ v, ∑ y ∈ G.neighborFinset v, w y v = K

theorem initial {r : ℕ} {family : Fin r → (cycleGraph (2*n+1)).Copy G} [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (DyadicCover.Mark family))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D) :
    Balanced G K (fun y v => (A y \ A v).card) := by
  have sym (x y : V) : (A x \ A y).card = (A y \ A x).card :=
    reverse_count _ _ ((size _).trans (size _).symm)
  refine ⟨fun x y _ => sym x y,?_⟩
  intro v
  have row (D : DyadicCover.Mark family) (hD : D ∈ A v) :
      ∑ y ∈ G.neighborFinset v, (if D ∉ A y then 1 else 0 : ℕ) = 1 := by
    obtain ⟨y,hy,miss,rest⟩ := exterior_unique g hn hd D ((mem _ _).mp hD)
    rw [sum_eq_single_of_mem y hy]
    · exact if_pos (fun h => miss ((mem _ _).mp h))
    · exact fun z hz h => if_neg (not_not.mpr ((mem _ _).mpr (rest z hz h)))
  calc
    _ = ∑ y ∈ G.neighborFinset v, ∑ D ∈ A v, (if D ∉ A y then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro y _
      change (A y \ A v).card = _
      rw [sym, sum_boole]
      congr 1
      ext D
      simp
    _ = ∑ D ∈ A v, 1 := by
      rw [sum_comm]
      exact sum_congr rfl row
    _ = K := by simp [size]

theorem double (hd : ∀ x, G.degree x=3) {w : V → V → ℕ} (h : Balanced G K w) :
    Balanced G (K*2) (fun v b => ∑ y ∈ (G.neighborFinset v).erase b, w y v) := by
  let u := fun v b => ∑ y ∈ (G.neighborFinset v).erase b, w y v
  have eq (v b : V) (e : G.Adj v b) : u v b + w b v = K :=
    (sum_erase_add _ (fun y => w y v) ((G.mem_neighborFinset v b).mpr e)).trans (h.2 v)
  have sym (v b : V) (e : G.Adj v b) : u v b = u b v := by
    have h1 := eq v b e
    have h2 := eq b v e.symm
    rw [h.1 _ _ e] at h2
    omega
  refine ⟨sym,?_⟩
  intro v
  have sum : (∑ y ∈ G.neighborFinset v, u y v) + (∑ y ∈ G.neighborFinset v, w y v) =
      ∑ _ ∈ G.neighborFinset v, K := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    have e := (G.mem_neighborFinset _ _).mp hb
    rw [sym _ _ e.symm,eq _ _ e]
  rw [h.2,sum_const,card_neighborFinset_eq_degree,hd,smul_eq_mul] at sum
  change ∑ y ∈ G.neighborFinset v, u y v = K*2
  omega

end OddFarCycles.Star


end
end

section

namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {n K : ℕ}
variable [Fintype V] [DecidableRel G.Adj]

/-- Count possible starting marks, looking back across a specified
incoming edge at the end of the path. -/
theorem rear {r : ℕ} {family : Fin r → (cycleGraph (2*n+1)).Copy G} [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (DyadicCover.Mark family))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (k : ℕ) :
    ∃ w : V → V → ℕ, Balanced G (K*2^k) w ∧
      (∀ y v, G.Adj y v → 3*w y v ≤ K*2^k+2*K ∧ K*2^k ≤ 3*w y v+2*K) ∧
      ∀ y v (e : G.Adj y v), ∃ S : Finset (V × DyadicCover.Mark family), S.card ≤ w y v ∧
        ∀ x (D : DyadicCover.Mark family) (q : G.Walk x y), (q.concat e).IsPath → q.length = k →
          x ∈ Set.range D → (q.concat e).snd ∉ Set.range D → (x,D) ∈ S := by
  induction k with
  | zero =>
    rw [pow_zero,mul_one]
    refine ⟨_,initial g hn hd A size mem,?_,?_⟩
    · intro y v _
      have le : (A y \ A v).card ≤ K := (card_le_card sdiff_subset).trans_eq (size _)
      change 3*(A y \ A v).card ≤ K+2*K ∧ K ≤ 3*(A y \ A v).card+2*K
      omega
    intro y v e
    refine ⟨(A y \ A v).image (Prod.mk y),card_image_le,?_⟩
    intro x D q _ l here out
    cases q with
    | nil =>
      have miss : v ∉ Set.range D := out
      exact mem_image.mpr ⟨D,mem_sdiff.mpr ⟨(mem _ _).mpr here,fun h => miss ((mem _ _).mp h)⟩,rfl⟩
    | cons => simp at l
  | succ k ih =>
    obtain ⟨w,hw,balance,reach⟩ := ih
    rw [pow_succ,← mul_assoc]
    refine ⟨_,double hd hw,?_,?_⟩
    · intro y v e
      have eq : ∑ a ∈ (G.neighborFinset y).erase v, w a y = K*2^k - w v y :=
        Nat.eq_sub_of_add_eq ((sum_erase_add _ (fun a => w a y)
          ((G.mem_neighborFinset _ _).mpr e)).trans (hw.2 y))
      have := balance _ _ e.symm
      simp only [eq]
      have less := single_le_sum (f := fun a => w a y) (fun _ _ => Nat.zero_le _)
        ((G.mem_neighborFinset _ _).mpr e)
      rw [hw.2] at less
      omega
    intro y v e
    let U := (G.neighborFinset y).erase v
    have ex (a : V) (ha : a ∈ U) := reach a y
      ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase ha)).symm
    choose! f bound use using ex
    refine ⟨U.biUnion f,card_biUnion_le.trans (sum_le_sum bound),?_⟩
    intro x D q hp len here out
    have live : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    obtain ⟨hq,notin⟩ := (Walk.concat_isPath_iff e).mp hp
    have adj := q.adj_penultimate live
    have hm : q.penultimate ∈ U := mem_erase.mpr
      ⟨fun h => notin (h ▸ (show q.penultimate ∈ q.support from q.getVert_mem_support _)),
        (G.mem_neighborFinset _ _).mpr adj.symm⟩
    rw [Walk.concat_eq_append,snd_first _ _ (fun h => live (hq.nil_iff_eq.mpr h))] at out
    refine mem_biUnion.mpr ⟨q.penultimate,hm,use _ hm x D q.dropLast ?_ ?_ here ?_⟩
    · rwa [Walk.concat_dropLast]
    · rw [Walk.length_dropLast,len,Nat.add_sub_cancel]
    · rwa [Walk.concat_dropLast]

/-- Charge a fixed marked vertex v at a positive position i+1 of the
path. The initial edge must be exterior to the given cycle D. -/
theorem marked {r : ℕ} {family : Fin r → (cycleGraph (2*n+1)).Copy G} [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (DyadicCover.Mark family))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (L i : ℕ) (hi : i ≤ L) (v : V) (F B : Finset V)
    (good : v ∉ B → DyadicCover.Inside G F v) :
    ∃ S : Finset ((V × DyadicCover.Mark family) × V), 3*S.card ≤
      (1 + 3*(if v ∈ B then 1 else 0))*K*2^L + 2*K*2^(L-i) ∧
      ∀ x z (D : DyadicCover.Mark family) (p : G.Walk x v) (r : G.Walk v z), (p.append r).IsPath →
      p.length = i+1 → r.length = L-i → p.penultimate ∉ F → x ∈ Set.range D → p.snd ∉ Set.range D →
        ((x,D),z) ∈ S := by
  obtain ⟨w,hw,balance,back⟩ := rear g hn hd A size mem i
  let U := (G.neighborFinset v).filter fun a => a ∉ F
  have left (a : V) (ha : a ∈ U) := back a v ((G.mem_neighborFinset _ _).mp (mem_filter.mp ha).1).symm
  have right (a : V) (ha : a ∈ U) := Hit.arm hd (L-i) v a ((G.mem_neighborFinset _ _).mp (mem_filter.mp ha).1)
  choose! X smallX reachX using left
  choose! Z smallZ reachZ using right
  let f := fun a => X a ×ˢ Z a
  refine ⟨U.biUnion f,?_,?_⟩
  · have bnd (a : V) (ha : a ∈ U) : (f a).card ≤ w a v * 2^(L-i) := by
      unfold f
      rw [card_product]
      exact Nat.mul_le_mul (smallX _ ha) (smallZ _ ha)
    have lim := (card_biUnion_le (s:=U) (t:=f)).trans (sum_le_sum bnd)
    rw [← sum_mul] at lim
    have rb : 3*(∑ a ∈ U, w a v) ≤
        (1 + 3*(if v ∈ B then 1 else 0))*K*2^i + 2*K := by
      by_cases eb : v ∈ B
      · rw [if_pos eb]
        have le : ∑ a ∈ U, w a v ≤ K*2^i :=
          (sum_le_sum_of_subset (filter_subset _ _)).trans_eq (hw.2 v)
        rw [mul_assoc]
        omega
      · rw [if_neg eb]
        have single := DyadicCover.outside_singleton hd (good eb)
        have total : ∑ a ∈ U, 3*w a v ≤ ∑ _ ∈ U, (K*2^i+2*K) :=
          sum_le_sum (fun a ha => (balance _ _ ((G.mem_neighborFinset _ _).mp
            (mem_filter.mp ha).1).symm).1)
        rw [← mul_sum,sum_const,smul_eq_mul] at total
        simpa only [mul_zero,add_zero,one_mul] using
          total.trans (Nat.mul_le_mul_right (K*2^i+2*K) single)
    calc
      _ ≤ 3*((∑ a ∈ U, w a v)*2^(L-i)) := Nat.mul_le_mul_left 3 lim
      _ ≤ ((1+3*(if v ∈ B then 1 else 0))*K*2^i + 2*K)*2^(L-i) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ rb
      _ = _ := by rw [add_mul,mul_assoc _ (2^i),← pow_add,Nat.add_sub_of_le hi]
  intro x z D p r hp lp lr prev here out
  have live : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have adj := p.adj_penultimate live
  have h : p.penultimate ∈ U := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,prev⟩
  have ne : r.snd ≠ p.penultimate := by
    intro eq
    have hm : p.penultimate ∈ r.support := eq ▸ r.getVert_mem_support 1
    exact hp.ne_of_mem_support_of_append adj.ne (p.getVert_mem_support _) hm rfl
  refine mem_biUnion.mpr ⟨_,h,mem_product.mpr ⟨reachX _ h x D p.dropLast ?_ ?_ here ?_,
    reachZ _ h z r hp.of_append_right ne lr⟩⟩
  · rw [Walk.concat_dropLast]; exact hp.of_append_left
  · rw [Walk.length_dropLast,lp,Nat.add_sub_cancel]
  · rwa [Walk.concat_dropLast]

end OddFarCycles.Star

namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {n K : ℕ}
variable [Fintype V] [DecidableRel G.Adj]

theorem blocked {r : ℕ} {family : Fin r → (cycleGraph (2*n+1)).Copy G} [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (DyadicCover.Mark family))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (L : ℕ) (F : Finset V) {q : ℕ} (thick : DyadicCover.Thick G F q) :
    ∃ R : Finset ((V × DyadicCover.Mark family) × V), 3*R.card ≤
      (F.card*(L+5)+3*q*(L+1))*K*2^L ∧
      ∀ x y z (D : DyadicCover.Mark family) (e : G.Adj x y) (p : G.Walk y z),
        (Walk.cons e p).IsPath → p.length=L → x ∉ F → x ∈ Set.range D → y ∉ Set.range D →
        (∃ v ∈ p.support, v∈F) → ((x,D),z)∈R := by
  obtain ⟨B,cB,t⟩ := thick
  have ex (v : V) (hv : v ∈ F) (i : ℕ) (hi : i ∈ range (L+1)) :=
    marked g hn hd A size mem L i (Nat.le_of_lt_succ (mem_range.mp hi)) v F B (t v hv)
  choose! f small reach using ex
  let all := fun v => (range (L+1)).biUnion (f v)
  have num (v : V) (hv : v ∈ F) : 3*(all v).card ≤
      (L+5)*K*2^L + (if v ∈ B then 1 else 0)*(3*(L+1)*K*2^L) := by
    have sum := sum_le_sum (small v hv)
    rw [← mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum] at sum
    have geom : ∑ i ∈ range (L+1), 2^(L-i) ≤ 2^L*2 := by
      rw [← pow_succ,show (∑ i ∈ range (L+1), 2^(L-i)) = ∑ i ∈ range (L+1), 2^i by
        exact sum_range_reflect (fun i => 2^i) (L+1)]
      exact (Nat.geomSum_lt le_rfl (fun _ hi => mem_range.mp hi)).le
    unfold all
    exact (Nat.mul_le_mul_left _ card_biUnion_le).trans (sum.trans
      ((Nat.add_le_add_left (Nat.mul_le_mul_left (2*K) geom) _).trans_eq (by ring)))
  refine ⟨F.biUnion all,?_,?_⟩
  · have sum := sum_le_sum num
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← sum_mul,sum_boole,Nat.cast_id] at sum
    have le := (card_le_card (show F.filter (fun v => v ∈ B) ⊆ B from
      fun _ hv => (mem_filter.mp hv).2)).trans cB
    exact (Nat.mul_le_mul_left _ card_biUnion_le).trans (sum.trans
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _).trans_eq (by ring)))
  intro x y z D e p hp len start here out hit
  have meets : ∃ v ∈ (Walk.cons e p).support, v ∈ F := by
    obtain ⟨v,hv,hF⟩ := hit
    exact ⟨v,List.mem_cons_of_mem _ hv,hF⟩
  obtain ⟨v,hF,a,b,eq,prev,lenA⟩ := DyadicCover.first_hit _ start meets
  have length : a.length+b.length = L+1 := by
    rw [← Walk.length_append,← eq,Walk.length_cons,len]
  have hi : a.length-1 ∈ range (L+1) := mem_range.mpr (by omega)
  refine mem_biUnion.mpr ⟨v,hF,mem_biUnion.mpr ⟨a.length-1,hi,
    reach v hF _ hi x z D a b (eq ▸ hp) (by omega) (by omega) prev here ?_⟩⟩
  rw [← snd_first a b (fun h => start (h.symm ▸ hF)),← eq,Walk.snd_cons]
  exact out

/-- A counting form of Markov's inequality for finite relations. -/
theorem rows {X : Type} (r : Finset (X × V)) (k : ℕ) :
    ∃ U : Finset X, U.card*k ≤ r.card ∧ ∀ x ∉ U,
      ∃ Z : Finset V, Z.card ≤ k ∧ ∀ z, (x,z) ∈ r → z ∈ Z := by
  let row := fun (x : X) => univ.filter fun z => (x,z) ∈ r
  have mem (x : X) (z : V) : z ∈ row x ↔ (x,z) ∈ r := by simp [row]
  let U := (r.image Prod.fst).filter fun x => k < (row x).card
  let P := U.sigma row
  have sub (p : P) : (p.val.1,p.val.2) ∈ r :=
    (mem _ _).mp (mem_sigma.mp p.property).2
  let f : P → r := fun p => ⟨_,sub p⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ e
    have eq : (x,y) = (x',y') := congrArg Subtype.val e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at le
  have low : U.card*k ≤ P.card := by
    unfold P
    rw [card_sigma]
    simpa using (sum_le_sum (s := U) (f := fun _ => k) (g := fun x => (row x).card)
      fun _ hx => (mem_filter.mp hx).2.le)
  refine ⟨U,low.trans le,?_⟩
  intro x hx
  refine ⟨row x,le_of_not_gt ?_,fun z => (mem x z).mpr⟩
  intro h
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_le k |>.trans_lt h)
  exact hx (mem_filter.mpr ⟨mem_image.mpr ⟨(x,z),(mem _ _).mp hz,rfl⟩,h⟩)

theorem sparse {r : ℕ} {family : Fin r → (cycleGraph (2*n+1)).Copy G} [NeZero n] (g : LongGirth G n) (hn : 2 ≤ n)
    (hd : ∀ x, G.degree x=3) (A : V → Finset (DyadicCover.Mark family))
    (size : ∀ v, (A v).card = K) (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (d : ℕ) (big : 3 ≤ d) (F : Finset V) {q : ℕ} (thick : DyadicCover.Thick G F q) :
    ∃ U : Finset (V × DyadicCover.Mark family), 9*U.card ≤ 8*(F.card*(d+5)+3*q*(d+1))*K ∧
      ∀ (D : DyadicCover.Mark family) i, D i ∉ F → (D i,D) ∉ U → ∀ a ∉ Set.range D, Fresh G d (D i) a F := by
  obtain ⟨R,lim,hits⟩ := blocked g hn hd A size mem d F thick
  obtain ⟨U,cu,ready⟩ := rows R (3*2^(d-3))
  refine ⟨U,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(d-3) by positivity)
    have l := (Nat.mul_le_mul_left 3 cu).trans lim
    rw [show 2^d=2^(d-3)*8 by rw [show 8=2^3 by decide,← pow_add, Nat.sub_add_cancel big]] at l
    ring_nf at l ⊢
    exact l
  intro D i start live a ha
  obtain ⟨Z,sz,reach⟩ := ready _ live
  exact ⟨Z,sz,fun z p e hp len h => reach z (hits _ _ _ D e p hp len start ⟨i,rfl⟩ ha h)⟩

end OddFarCycles.Star

end

section

namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

variable [Fintype V] [DecidableRel G.Adj]

/-- In a cubic graph, a cycle meeting an ordinary forbidden vertex
contains another forbidden vertex. Count those cycles at half cost. -/
theorem cycles {r : ℕ} {family : Fin r → (cycleGraph (2*n+1)).Copy G}
    (g : LongGirth G n) (hn : 2 ≤ n) (hd : ∀ x, G.degree x=3)
    (A : V → Finset (DyadicCover.Mark family)) {K : ℕ} (size : ∀ x, (A x).card = K)
    (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (F : Finset V) {q : ℕ} (thick : DyadicCover.Thick G F q) :
    2*(F.biUnion A).card ≤ (F.card+q)*K := by
  classical
  obtain ⟨B,cB,t⟩ := thick
  let S := F.biUnion A
  let T := B.biUnion A
  have each (D : DyadicCover.Mark family) (h : D ∈ S) :
      2 ≤ (∑ v ∈ F, if D ∈ A v then 1 else 0 : ℕ) + (if D ∈ T then 1 else 0) := by
    obtain ⟨v,hv,l⟩ := mem_biUnion.mp h
    rw [sum_boole,Nat.cast_id]
    have here : v ∈ F.filter (fun x => D ∈ A x) := mem_filter.mpr ⟨hv,l⟩
    by_cases bad : D ∈ T
    · rw [if_pos bad]
      have := card_pos.mpr ⟨v,here⟩
      omega
    rw [if_neg bad,add_zero]
    obtain ⟨x,y,a,b,nxy,hx,hy⟩ := t v hv (fun h => bad (mem_biUnion.mpr ⟨_,h,l⟩))
    obtain ⟨w,_,_,other⟩ := exterior_unique g hn hd D ((mem _ _).mp l)
    obtain ⟨z,hz,ez,miss⟩ : ∃ z ∈ F, G.Adj v z ∧ z ≠ w := by
      by_cases h : x=w
      · exact ⟨y,hy,b,h ▸ nxy.symm⟩
      · exact ⟨x,hx,a,h⟩
    have there : z ∈ F.filter (fun x => D ∈ A x) :=
      mem_filter.mpr ⟨hz,(mem _ _).mpr (other z ((G.mem_neighborFinset _ _).mpr ez) miss)⟩
    exact one_lt_card.mpr ⟨v,here,z,there,ez.ne⟩
  have total (v : V) (hv : v ∈ F) : (∑ D ∈ S, if D ∈ A v then 1 else 0 : ℕ) = K := by
    rw [sum_boole,Nat.cast_id,← size v]
    congr 1
    exact filter_mem_eq_inter.trans (inter_eq_right.mpr
      (fun D hD => mem_biUnion.mpr ⟨v,hv,hD⟩))
  have exc : (S.filter fun x => x ∈ T).card ≤ q*K :=
    (card_le_card (show _ ⊆ T from fun _ h => (mem_filter.mp h).2)).trans
      ((Hit.union_bound B A K (fun v _ => (size v).le)).trans (Nat.mul_le_mul_right _ cB))
  have sum := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_comm,sum_congr rfl total,
    sum_const,smul_eq_mul,sum_boole,Nat.cast_id] at sum
  unfold S at *
  rw [mul_comm 2,add_mul]
  exact sum.trans (Nat.add_le_add_left exc _)

theorem obstruction (g : LongGirth G n) (hn : 2 ≤ n) (hd : ∀ x, G.degree x=3) {r : ℕ} {family : Fin r → (cycleGraph (2*n+1)).Copy G} (A : V → Finset (DyadicCover.Mark family)) {K : ℕ} (size : ∀ x, (A x).card = K)
    (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D) (F : Finset V) {q : ℕ} (thick : DyadicCover.Thick G F q) (U : Finset (V × DyadicCover.Mark family)) (t : Port n) :
    ∃ B : Finset (V × DyadicCover.Mark family), 2*B.card ≤ 2*U.card+(F.card+q)*(2*n+1)*K ∧
      ∀ (D : DyadicCover.Mark family) (i : Port n), ((D (i+t),D) ∈ U ∨ ∃ j, D j ∈ F) → (D i,D) ∈ B := by
  classical
  let endMark := fun x (D : DyadicCover.Mark family) => (D (Function.invFun D x - t),D)
  let marks := U.image (Function.uncurry endMark)
  let allMarks := fun D : DyadicCover.Mark family => univ.image fun i => (D i,D)
  let whole := (F.biUnion A).biUnion allMarks

  have a (D : DyadicCover.Mark family) : (allMarks D).card ≤ 2*n+1 := by
    apply card_image_le.trans
    rw [card_univ,Fintype.card_fin]
  refine ⟨marks ∪ whole,?_,?_⟩
  · have cU : marks.card ≤ U.card := card_image_le
    have cF := Hit.union_bound (F.biUnion A) allMarks _ (fun D _ => a D)
    have nC := cycles g hn hd A size mem F thick
    have al := (card_union_le _ _).trans (Nat.add_le_add cU cF)
    apply (Nat.mul_le_mul_left 2 al).trans
    rw [mul_add,← mul_assoc]
    exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ nC).trans_eq (by ring)) _
  intro D i bad
  have live (j : Port n) : D ∈ A (D j) := (mem _ _).mpr ⟨j,rfl⟩
  rcases bad with exitBad | ⟨j,hj⟩
  · refine mem_union_left _ (mem_image.mpr ⟨_,exitBad,?_⟩)
    have eq : Function.invFun D (D (i+t)) = i+t := Function.leftInverse_invFun D.injective _
    simp only [Function.uncurry,endMark,eq,add_sub_cancel_right]
  · exact mem_union_right _ (mem_biUnion.mpr ⟨D,mem_biUnion.mpr
      ⟨_,hj,live _⟩,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)

end OddFarCycles.Star
namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
variable {V I : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]

/-- Each star has three possible entrances, its center and its two
children. The entrance must have its incoming neighbor outside the cycle.
At least one unit of mass is available per star, in units of the number
of labelled cycles containing any one vertex. -/
theorem select {r : ℕ} {family : Fin r → (cycleGraph (2*n+1)).Copy G} [Fintype V] [Fintype I] [DecidableRel G.Adj]
    (g : LongGirth G n) (hn : 2 ≤ n) (hd : ∀ x, G.degree x = 3)
    (A : V → Finset (DyadicCover.Mark family)) {K : ℕ} (size : ∀ v, (A v).card = K)
    (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (a b : I → Option Bool → V) (edge : ∀ i j, G.Adj (a i j) (b i j))
    (inj : ∀ i j k l, a i j = a k l → b i j = b k l → (i,j)=(k,l))
    (parent : ∀ i j, b i (some j) = a i none)
    (all : ∀ i v, G.Adj (a i none) v →
      v=b i none ∨ v=a i (some true) ∨ v=a i (some false))
    (B : Finset (V × DyadicCover.Mark family)) (budget : B.card < Fintype.card I*K) :
    ∃ (i : I) (j : Option Bool) (D : DyadicCover.Mark family) (k : Port n),
      a i j = D k ∧ b i j ∉ Set.range D ∧ (D k,D) ∉ B := by
  classical
  let use := fun z : I × Option Bool => A (a z.1 z.2) \ A (b z.1 z.2)
  have lower (i : I) : K ≤ ∑ j : Option Bool, (use (i,j)).card := by
    let X := A (a i none)
    have sub : X ⊆ use (i,none) ∪
        ((X \ A (a i (some true))) ∪ (X \ A (a i (some false)))) := by
      intro D hD
      obtain ⟨k,hk⟩ := (mem _ _).mp hD
      obtain ⟨v,hv,miss⟩ := exterior g hn hd D.cycle k
      have no : D ∉ A v := fun h => miss ((mem _ _).mp h)
      rw [hk] at hv
      rcases all i v hv with rfl|rfl|rfl
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hD,no⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hD,no⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hD,no⟩))
    have sym (j : Bool) : (X \ A (a i (some j))).card = (use (i,some j)).card := by
      simp only [use,parent]
      exact reverse_count _ _ ((size _).trans (size _).symm)
    rw [Fintype.sum_option,Fintype.sum_bool]
    have lim := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    rw [sym true,sym false,show X.card=K from size _] at lim
    exact lim
  by_contra noneGood
  have inside (z : I × Option Bool) (D : DyadicCover.Mark family) (h : D ∈ use z) :
      (a z.1 z.2,D) ∈ B := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    obtain ⟨k,hk⟩ := (mem _ _).mp h1
    rw [← hk]
    exact Classical.byContradiction fun bad => noneGood
      ⟨z.1,z.2,D,k,hk.symm,fun hit => h2 ((mem _ _).mpr hit),bad⟩
  let f : (Σ z, ↥(use z)) → ↥B := fun p =>
    ⟨_,inside p.1 p.2.val p.2.property⟩
  have one : Function.Injective f := by
    rintro ⟨z,⟨D,h⟩⟩ ⟨w,⟨E,k⟩⟩ eq
    have he : (a z.1 z.2,D) = (a w.1 w.2,E) := congrArg Subtype.val eq
    obtain ⟨eq',rfl⟩ := Prod.mk.inj he
    obtain ⟨v,_,_,other⟩ := exterior_unique g hn hd D ((mem _ _).mp (mem_sdiff.mp k).1)
    have hw : z=w := by
      apply inj _ _ _ _ eq'
      have ez := edge z.1 z.2
      rw [eq'] at ez
      have L : b z.1 z.2 = v := by
        by_contra ne
        exact (mem_sdiff.mp h).2 ((mem _ _).mpr (other _ ((G.mem_neighborFinset _ _).mpr ez) ne))
      have R : b w.1 w.2 = v := by
        by_contra ne
        exact (mem_sdiff.mp k).2 ((mem _ _).mpr (other _ ((G.mem_neighborFinset _ _).mpr
          (edge _ _)) ne))
      exact L.trans R.symm
    subst w
    rfl
  have lim := Fintype.card_le_of_injective f one
  rw [Fintype.card_sigma,Fintype.card_coe,Fintype.sum_prod_type] at lim
  simp only [Fintype.card_coe] at lim
  have low : Fintype.card I * K ≤ B.card := by
    apply le_trans _ lim
    simpa only [sum_const,card_univ,smul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => lower i))
  exact not_lt_of_ge low budget

end OddFarCycles.Star

end

section

namespace OddFarCycles.Star
open SimpleGraph OddSignedFactor Finset
open Fin.NatCast
variable {V I : Type} {G : SimpleGraph V} {n d : ℕ} {u w : V} {e : G.Adj u w}

/-- Test only paths to the centers of stars against the blocked set.
A chosen child endpoint will lie on a cycle disjoint from the old set. -/
theorem clean [Fintype I] (T : Fan e (d+1) I) {F : Finset V} (B : Finset V)
    (blocked : ∀ z (p : G.Walk w z) (h : G.Adj u w), (Walk.cons h p).IsPath →
      p.length = d → (∃ x ∈ p.support, x ∈ F) → z ∈ B) :
    ∃ X : Finset I, Fintype.card I ≤ X.card + B.card ∧
      ∀ i ∈ X, ∀ j z, z ∈ (T.walk i j).support → z ≠ T.point i j → z ∉ F := by
  classical
  let X := univ.filter fun i => T.point i none ∉ B
  let Y := univ \ X
  have bad (i : Y) : T.point i.val none ∈ B := Classical.byContradiction fun h =>
    (mem_sdiff.mp i.property).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  let code := fun i : Y => (⟨_,bad i⟩ : B)
  have inj : Function.Injective code := by
    intro i j h
    have hev : T.point i.val none = T.point j.val none := congrArg Subtype.val h
    exact Subtype.ext (T.center hev)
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

/-- An incoming edge exterior to a shortest cycle ensures first contact.
Any earlier hit gives another short path from the contact along the cycle. -/
theorem first {r : ℕ} {family : Fin r → (cycleGraph (2*n+1)).Copy G} (g : LongGirth G n) (D : DyadicCover.Mark family) {x : V} (hx : x ∈ Set.range D)
    (p : G.Walk w x) (hp : p.IsPath) (lp : p.length ≤ n+1) (start : w ∉ Set.range D)
    (out : p.penultimate ∉ Set.range D) :
    ∀ z ∈ p.support, z ∈ Set.range D → z = x := by
  classical
  obtain ⟨i,rfl⟩ := hx
  rintro _ hz ⟨j,rfl⟩
  by_contra ne
  have h : D j ∈ p.reverse.support := by simpa using hz
  obtain ⟨q,hq,lq,ins⟩ := arc_shortest D.cycle i j
  have ht := p.reverse.length_takeUntil_lt_length h (fun e => start ⟨j,e⟩)
  rw [Walk.length_reverse] at ht
  have eq := g.unique (hp.reverse.takeUntil h) hq (by have := distance_bound i j; omega)
  apply out
  rw [← Walk.snd_reverse,← Walk.snd_takeUntil ne p.reverse h,eq]
  exact ins _ (q.getVert_mem_support 1)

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

/-- Find an entrance at either of the last two disjoint star bands.
Two shortenable prefixes pay only one quarter of the obstruction cost
for the earlier band. -/
theorem pick {r : ℕ} {family : Fin r → (cycleGraph (2*n+1)).Copy G}
    (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    (A : V → Finset (DyadicCover.Mark family)) {K : ℕ} (sz : ∀ v, (A v).card = K)
    (mem : ∀ x D, D ∈ A x ↔ x ∈ Set.range D)
    (big : 18 ≤ n) (eq : d=n) (edge : G.Adj u w) (F : Finset V)
    (safe : Clear G d u w F) (B : Finset (V × DyadicCover.Mark family))
    (budget : 36*B.card + 45*(364*(3*d+3))*K < 225*2^(d-3)*K) :
    ∃ (D : DyadicCover.Mark family) (i : Port n) (p : G.Walk w (D i)),
      p.IsPath ∧ p.length ≤ d+1 ∧ (∀ z ∈ p.support, z ≠ D i → z ∉ F) ∧
      p.penultimate ∉ Set.range D ∧ (D i,D) ∉ B := by
  classical
  by_contra bad
  have test (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ d) (R : Finset V)
      (blocked : ∀ z (p : G.Walk w z) (h : G.Adj u w), (Walk.cons h p).IsPath →
        p.length = k → (∃ x ∈ p.support, x ∈ F) → z ∈ R)
      (P : V × DyadicCover.Mark family → Prop) [DecidablePred P]
      (whereP : ∀ z (p : G.Walk w z), p.IsPath → k ≤ p.length → p.length ≤ k+1 →
        ∀ D, P (z,D)) :
      2^k*K ≤ (B.filter P).card + R.card*K := by
    obtain ⟨E,ce,⟨T⟩⟩ := stars g hd edge (by omega : 2 ≤ k+1) (by omega) (by omega)
    obtain ⟨X,cx,free⟩ := clean T R blocked
    rw [Fintype.card_coe,ce,Nat.add_sub_cancel] at cx
    apply (Nat.mul_le_mul_right K cx).trans
    rw [add_mul]
    apply Nat.add_le_add_right
    rw [← Fintype.card_coe]
    by_contra! few
    let a := fun (i : X) j => T.point i.val j
    let b := fun (i : X) j => (T.walk i.val j).penultimate
    have length (i : X) (j : Option Bool) :
        k ≤ (T.walk i.val j).length ∧ (T.walk i.val j).length ≤ k+1 := by
      rw [T.length]
      cases j <;> simp
    have adj (i : X) (j : Option Bool) : G.Adj (a i j) (b i j) :=
      ((T.walk i.val j).adj_penultimate
        (Walk.not_nil_iff_lt_length.mpr (lo.trans (length i j).1))).symm
    have inj : ∀ i j l m, a i j = a l m → b i j = b l m → (i,j)=(l,m) := by
      intro i j l m h h'
      have he := T.inject i.val j l.val m h h'
      exact Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Prod.mk.inj he).2
    obtain ⟨i,j,D,t,he,out,good⟩ := select g (by omega) hd A sz mem a b adj inj
      (fun i => T.parent i.val) (fun i => T.all i.val) _ few
    let p := (T.walk i.val j).copy rfl he
    have hp : p.IsPath := (Walk.isPath_copy _ _ _).mpr (T.valid i.val j).of_cons
    have lp : k ≤ p.length ∧ p.length ≤ k+1 := by
      unfold p
      rw [Walk.length_copy]
      exact length i j
    apply bad
    refine ⟨D,t,p,hp,by omega,?_,?_,fun h => good (mem_filter.mpr
      ⟨h,whereP _ p hp lp.1 lp.2 D⟩)⟩
    · unfold p
      rw [Walk.support_copy]
      exact fun z hz ne => free _ i.property j z hz (fun h => ne (h.trans he))
    · have pc {v l : V} (r : G.Walk w v) (h : v=l) :
          (r.copy rfl h).penultimate = r.penultimate := by subst l; rfl
      unfold p
      rw [pc]
      exact out
  obtain ⟨R,cR,hR⟩ := safe
  let P := fun x : V × DyadicCover.Mark family => ∃ p : G.Walk w x.1, p.IsPath ∧ p.length < d
  obtain ⟨S,cS,hS⟩ := shorten g hd edge (k:=d-1) (by omega) F R (by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
    exact hR)
  obtain ⟨T,cT,hT⟩ := shorten g hd edge (k:=d-2) (by omega) F S (by
    rw [show d-2+1=d-1 by omega]
    exact hS)
  have late := test d (by omega) le_rfl R hR (fun x => ¬P x) (by
    intro z p hp l u D
    rintro ⟨q,hq,s⟩
    have e := g.unique hp hq (by omega)
    have := congrArg Walk.length e
    omega)
  have early := test (d-2) (by omega) (by omega) T hT P
    (fun _ p hp _ hi _ => ⟨p,hp,by omega⟩)
  have sum := card_filter_add_card_filter_not (s:=B) P
  have one := Nat.mul_le_mul_right K cR
  have two := Nat.mul_le_mul_right K cS
  have three := Nat.mul_le_mul_right K cT
  rw [show 2^d = 8*2^(d-3) by rw [show 8=2^3 by decide,← pow_add,Nat.add_sub_of_le (by omega)]] at late
  rw [show 2^(d-2) = 2*2^(d-3) by rw [← pow_succ',show d-3+1=d-2 by omega]] at early
  rw [add_mul, mul_assoc 3] at one
  rw [mul_assoc] at two three late early
  rw [mul_assoc 45,mul_assoc 225] at budget
  omega

def Cost (n d f q : ℕ) := 32*(f*(d+5)+3*q*(d+1))+18*(2*n+1)*(f+q+2)+45*(364*(3*d+3))

theorem step (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    (regular : DyadicCover.Regular G (2*n+1))
    (big : 18 ≤ n) (eq : d=n) (edge : G.Adj u w) (F : Finset V)
    {q : ℕ} (thick : DyadicCover.Thick G F q)
    (budget : Cost n d F.card q < 225*2^(d-3))
    (safe : Clear G d u w F) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 4) :
    ∃ (D : (cycleGraph (2*n+1)).Copy G) (i j : Port n) (q : G.Walk w (D i)),
      q.IsPath ∧ q.length ≤ d+1 ∧ (∀ z ∈ q.support, z ∉ F) ∧
      (∀ z ∈ q.support, z ∈ Set.range D → z = D i) ∧
      (∀ k, D k ∉ F) ∧ i ≠ j ∧ distance i j = t ∧ ∀ a ∉ Set.range D, Fresh G d (D j) a F := by
  classical
  obtain ⟨r,family,A,K,pos,sz,mem⟩ := DyadicCover.uniform regular
  obtain ⟨U,cu,ready⟩ := sparse g (by omega) hd A sz mem d (by omega) F thick
  obtain ⟨B,cb,charge⟩ := obstruction g (by omega) hd A sz mem (insert w F)
    (thick.add w) U (t : Port n)
  have overall : 36*B.card + 45*(364*(3*d+3))*K < 225*2^(d-3)*K := by
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right budget pos)
    have c : (insert w F).card+(q+1) ≤ F.card+q+2 := by
      have := card_insert_le w F
      omega
    have add := Nat.mul_le_mul_right K (Nat.mul_le_mul_right (2*n+1) c)
    unfold Cost
    ring_nf at add cu cb ⊢
    omega
  obtain ⟨D,k,p,hp,lp,free,out,live⟩ := pick g hd A sz mem big eq edge F safe B overall
  have good : (D (k+(t : Port n)),D) ∉ U := fun h => live (charge D k (Or.inl h))
  have avoid (i : Port n) : D i ∉ insert w F := fun h => live (charge D k (Or.inr ⟨i,h⟩))
  have miss (i : Port n) : D i ∉ F := fun h => avoid i (mem_insert_of_mem h)
  have start : w ∉ Set.range D := by
    rintro ⟨i,hi⟩
    exact avoid i (mem_insert.mpr (Or.inl hi))
  obtain ⟨ne,dt⟩ := shift k t lo (by omega)
  refine ⟨D.cycle,k,k+(t : Port n),p,hp,lp,?_,first g D ⟨k,rfl⟩ p hp (by omega) start out,
    miss,ne,dt,ready D _ (miss _) good⟩
  intro z hz
  by_cases h : z=D k
  · exact h.symm ▸ miss k
  exact free z hz h

end OddFarCycles.Star
end

section

/- The connector and its terminal cycle have short internal paths to
their vertices. A fresh exterior edge at the exit cannot re-enter this
set too soon, by uniqueness of short paths. -/
namespace OddFarCycles
open SimpleGraph OddSignedFactor
variable {V : Type} {G : SimpleGraph V} {n d : ℕ} [NeZero n]

lemma returns {w : V} (C : (cycleGraph (2*n+1)).Copy G) {i j : Port n} (ne : j ≠ i) (dt : distance i j ≤ 4)
    (q : G.Walk w (C i)) (hq : q.IsPath) (lq : q.length ≤ d+1)
    (touch : ∀ z ∈ q.support, z ∈ Set.range C → z = C i)
    (v : V) (hv : v ∈ Set.range C ∨ v ∈ q.support) :
    ∃ p : G.Walk (C j) v, p.IsPath ∧ p.length ≤ max n (d+5) ∧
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

/-- A return from the outgoing edge to its own sector can leave
only a short tail. Charge a ball around each possible return. -/
lemma protection [Fintype V] [DecidableRel G.Adj] (g : LongGirth G n) (hd : ∀ x, G.degree x=3) (eq : d=n) {w : V}
    (C : (cycleGraph (2*n+1)).Copy G) {i j : Port n} (ne : j ≠ i) (dt : distance i j ≤ 4)
    (q : G.Walk w (C i)) (hq : q.IsPath) (lq : q.length ≤ d+1)
    (touch : ∀ z ∈ q.support, z ∈ Set.range C → z = C i) {a : V} (outside : a ∉ Set.range C)
    {F : Finset V} (safe : Fresh G d (C j) a F)
    (A : Finset V) (sz : A.card ≤ 3*d+3)
    (cover : ∀ z, z ∈ Set.range C ∨ z ∈ q.support → z ∈ A)
    (T : Finset V) (sub : ∀ z ∈ T, (z ∈ Set.range C ∨ z ∈ q.support) ∨ z ∈ F) :
    Clear G d (C j) a T := by
  classical
  obtain ⟨B,small,miss⟩ := safe
  have ex (v : V) := DyadicCover.ball hd v 5
  choose nbr bnd one using ex
  have cap := Hit.union_bound A nbr 364 (fun x _ => by have := bnd x; norm_num at this; omega)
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
      ⟨v,cover _ inside,one v z (p.dropUntil v hv) (by omega)⟩)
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
  size : area.card ≤ 3*n+3
  thick : DyadicCover.Thick G area 1
  enters : w ∈ area
  leaves : stop ∈ area
  fromStart : ∀ v ∈ area, Near G area w v (2*n+1)
  toStop : ∀ v ∈ area, Near G area v stop (d+5)
  base : ℕ
  pos : 1 ≤ base
  short : base ≤ d+t+2
  vary : ∀ x : ℕ, x ≤ 1 → Route G area w stop (base + (2*n+1-2*t)*x)

variable [Fintype V] [DecidableRel G.Adj] [NeZero n]

theorem sector (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    (regular : DyadicCover.Regular G (2*n+1))
    (big : 18 ≤ n) (eq : d=n)
    {u w : V} (e : G.Adj u w) (F : Finset V) {b : ℕ}
    (thick : DyadicCover.Thick G F b) (small : Star.Cost n d F.card b < 225*2^(d-3))
    (safe : Clear G d u w F) (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 4) :
    ∃ (S : Sector G n d t w) (a : V), G.Adj S.stop a ∧ Disjoint S.area F ∧
      ∀ T : Finset V, (∀ z ∈ T, z ∈ S.area ∨ z ∈ F) → Clear G d S.stop a T := by
  classical
  obtain ⟨D,i,j,q,hq,lq,avoid,touch,free,ne,dt,far⟩ :=
    Star.step g hd regular big eq e F thick small safe t lo hi
  obtain ⟨a,ea,ha⟩ := exterior g (by omega) hd D j
  let A := Finset.univ.image D ∪ q.support.toFinset
  have mem (z : V) : z ∈ A ↔ z ∈ Set.range D ∨ z ∈ q.support := by
    simp [A,Set.mem_range]
  have size : A.card ≤ 3*n+3 := by
    have hc := Finset.card_image_le (s := (Finset.univ : Finset (Fin (2*n+1)))) (f := D)
    rw [Finset.card_univ,Fintype.card_fin] at hc
    have hp := List.toFinset_card_le (l := q.support)
    rw [Walk.length_support] at hp
    exact (Finset.card_union_le _ _).trans (by omega)
  have solid : DyadicCover.Thick G A 1 := by
    refine ⟨{w},by simp,?_⟩
    intro z hz hn
    by_cases h : z ∈ Set.range D
    · obtain ⟨k,rfl⟩ := h
      have ne : k-1 ≠ k+1 := by
        simp only [ne_eq,sub_eq_iff_eq_add,add_assoc k,left_eq_add]
        intro h
        have he := congrArg Fin.val h
        rw [Fin.val_zero,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2*n+1),
          Nat.mod_eq_of_lt (by omega : 1+1 < 2*n+1)] at he
        omega
      exact ⟨D (k-1),D (k+1),D.toHom.map_rel ((port_adj_iff k (k-1)).mpr (Or.inr rfl)),
        D.toHom.map_rel (next_port k),D.injective.ne ne,
        (mem _).mpr (Or.inl ⟨_,rfl⟩),(mem _).mpr (Or.inl ⟨_,rfl⟩)⟩
    exact DyadicCover.inside_walk hq (fun x hx => (mem _).mpr (Or.inr hx))
      (((mem z).mp hz).resolve_left h) (fun e => hn (Finset.mem_singleton.mpr e))
      (fun e => h ⟨i,e.symm⟩)
  have forward (z : V) (hz : z ∈ A) : Near G A w z (2*n+1) := by
    rcases (mem z).mp hz with ⟨k,rfl⟩|v
    · obtain ⟨p,_,lp,hp⟩ := arc_shortest D i k
      refine ⟨q.append p,by rw [Walk.length_append]; have := distance_bound i k; omega,?_⟩
      intro x hx
      exact (mem x).mpr (((Walk.mem_support_append_iff q p).mp hx).symm.imp (hp x) id)
    · exact ⟨q.takeUntil z v,(q.length_takeUntil_le_length v).trans (by omega),
        fun x hx => (mem x).mpr (Or.inr (q.support_takeUntil_subset_support v hx))⟩
  have back (z : V) (hz : z ∈ A) : Near G A z (D j) (d+5) := by
    obtain ⟨p,_,lp,_,ins⟩ := returns D ne.symm (dt.le.trans hi) q hq lq touch z ((mem z).mp hz)
    refine ⟨p.reverse,by rw [Walk.length_reverse]; omega,?_⟩
    exact fun x hx => (mem x).mpr (ins x (by simpa using hx))
  let S : Sector G n d t w :=
    ⟨A,D j,size,solid,(mem w).mpr (Or.inr q.start_mem_support),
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
  ∀ (u w : V), G.Adj u w → ∀ F : Finset V, F.card ≤ cap*(3*n+3) →
    DyadicCover.Thick G F cap → Clear G d u w F →
    ∃ (B : Block G n) (a : V), B.start = w ∧ G.Adj B.stop a ∧
      Disjoint B.area F ∧ ∀ T : Finset V, (∀ z ∈ T, z ∈ B.area ∨ z ∈ F) → Clear G d B.stop a T

theorem supply (g : LongGirth G n) (hd : ∀ x, G.degree x = 3)
    (regular : DyadicCover.Regular G (2*n+1))
    (big : 18 ≤ n) (eq : d=n) (cap : ℕ)
    (room : Star.Cost n d ((cap+2)*(3*n+3)) (cap+2) < 225*2^(d-3)) : Rich G n d cap := by
  classical
  intro u w e F small solid safe
  have lim (f : ℕ) (h : f ≤ (cap+2)*(3*n+3)) : Star.Cost n d f (cap+2) < 225*2^(d-3) := by
    apply lt_of_le_of_lt _ room
    unfold Star.Cost
    gcongr
  obtain ⟨S,a,h,hs,next⟩ := sector g hd regular big eq e F
    (solid.weaken (by omega : cap ≤ cap+2)) (lim _ (by rw [add_mul]; omega)) safe 1 le_rfl (by decide)
  have sz := S.size
  have sz2 : (S.area ∪ F).card ≤ (cap+1)*(3*n+3) :=
    (Finset.card_union_le _ _).trans (by rw [add_mul]; omega)
  have solid2 := S.thick.union solid
  obtain ⟨T,b,hb,hb',next2⟩ := sector g hd regular big eq h (S.area ∪ F)
    (solid2.weaken (by omega : 1+cap ≤ cap+2)) (lim _ (by rw [add_mul] at sz2 ⊢; omega))
    (next _ (fun _ => Finset.mem_union.mp)) 2 (by decide) (by decide)
  obtain ⟨sep,tf⟩ := Finset.disjoint_union_right.mp hb'
  have szt := T.size
  have sz3 : (T.area ∪ (S.area ∪ F)).card ≤ (cap+2)*(3*n+3) :=
    (Finset.card_union_le _ _).trans (by rw [add_mul] at sz2 ⊢; omega)
  obtain ⟨U,c,hc,hc',ready⟩ := sector g hd regular big eq hb (T.area ∪ (S.area ∪ F))
    ((T.thick.union solid2).weaken (by omega : 1+(1+cap) ≤ cap+2)) (lim _ sz3)
    (next2 _ (fun _ => Finset.mem_union.mp)) 4 (by decide) le_rfl
  obtain ⟨ut,hs'⟩ := Finset.disjoint_union_right.mp hc'
  obtain ⟨us,uf⟩ := Finset.disjoint_union_right.mp hs'
  let A := (S.area ∪ T.area) ∪ U.area
  have size : A.card ≤ 3*(3*n+3) := (Finset.card_union_le _ _).trans (by
    have := U.size
    have := Finset.card_union_le S.area T.area
    omega)
  have enter : w ∈ A := Finset.mem_union_left _ (Finset.mem_union_left _ S.enters)
  have leave : U.stop ∈ A := Finset.mem_union_right _ U.leaves
  have first (v : V) (hv : v ∈ S.area ∪ T.area) :
      Near G (S.area ∪ T.area) w v (d+5+2*n+1+1) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (S.fromStart v s).weaken Finset.subset_union_left (by omega)
    · exact (S.toStop _ S.enters).cross (T.fromStart _ t) h (by omega)
  have second (v : V) (hv : v ∈ S.area ∪ T.area) :
      Near G (S.area ∪ T.area) v T.stop (2*(d+5)+1) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (S.toStop _ s).cross (T.toStop _ T.enters) h (by omega)
    · exact (T.toStop v t).weaken Finset.subset_union_right (by omega)
  have fromA (v : V) (hv : v ∈ A) : Near G A w v (5*n) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (first _ s).weaken Finset.subset_union_left (by omega)
    · exact (second _ (Finset.mem_union_left _ S.enters)).cross (U.fromStart _ t) hb (by omega)
  have toA (v : V) (hv : v ∈ A) : Near G A v U.stop (5*n) := by
    rcases Finset.mem_union.mp hv with s|t
    · exact (second _ s).cross (U.toStop _ U.enters) hb (by omega)
    · exact (U.toStop v t).weaken Finset.subset_union_right (by omega)
  have routes (x y z : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
      Route G A w U.stop (S.base+T.base+U.base+((2*n-1)*x+(2*n-3)*y+(2*n-7)*z)) := by
    have r := ((S.vary x hx).join (T.vary y hy) h sep.symm).join (U.vary z hz) hb
      (Finset.disjoint_union_left.mpr ⟨us.symm,ut.symm⟩)
    rw [show S.base+T.base+U.base+((2*n-1)*x+(2*n-3)*y+(2*n-7)*z) =
      S.base+(2*n-1)*x+(T.base+(2*n-3)*y)+(U.base+(2*n-7)*z) by ring]
    rw [show 2*n+1-2*1=2*n-1 by omega,show 2*n+1-2*2=2*n-3 by omega,
      show 2*n+1-2*4=2*n-7 by omega] at r
    exact r
  let B : Block G n := ⟨A,w,U.stop,size,(S.thick.union T.thick).union U.thick,enter,leave,
    fromA,toA,S.base+T.base+U.base,by have := S.pos; omega,
    by have := S.short; have := T.short; have := U.short; omega,routes⟩
  refine ⟨B,c,rfl,hc,Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hs,tf⟩,uf⟩,?_⟩
  intro W sub
  apply ready
  intro z hz
  rcases sub z hz with ha|hf
  · rcases Finset.mem_union.mp ha with x|y
    · rcases Finset.mem_union.mp x with s|t
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_union_left _ s))
      · exact Or.inr (Finset.mem_union_left _ t)
    · exact Or.inl y
  · exact Or.inr (Finset.mem_union_right _ (Finset.mem_union_right _ hf))

end OddFarCycles
end

section

namespace OddFarCycles
def span (n : ℕ) := if n≤20 then 28 else 6*n
def reachCap (n : ℕ) := 3*(span n)
abbrev Plenty {V : Type} (G : SimpleGraph V) (n d : ℕ) := Rich G n d (reachCap n)

theorem plenty_room {n d : ℕ} (hn : 19 ≤ n) (eq : d=n) :
    Star.Cost n d ((reachCap n+2)*(3*n+3)) (reachCap n+2) < 225*2^(d-3) := by
  by_cases h : n ≤ 20
  · subst n
    have ll : 19 ≤ d := by omega
    have uu : d ≤ 21 := by omega
    interval_cases d <;> norm_num [Star.Cost,reachCap,span]
  let C (k : ℕ) := 3*(6*k)
  let K (k : ℕ) := Star.Cost k k ((C k+2)*(3*k+3)) (C k+2)
  have grow (k : ℕ) (hk : 21 ≤ k) : K k < 225*2^(k-3) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num [K,Star.Cost,C]
    | succ k hk ih =>
      have scale : K (k+1) ≤ K k * 2 := by
        obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hk
        rw [hz]
        unfold K C Star.Cost
        ring_nf
        omega
      rw [show k+1-3=k-3+1 by omega,pow_succ,← mul_assoc]
      exact scale.trans_lt (Nat.mul_lt_mul_of_pos_right ih (by decide))
  rw [reachCap,span,if_neg h,← eq]
  
  exact grow d (by omega)
end OddFarCycles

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


theorem gate {m : ℕ} (hn : 19 ≤ n) (hr : span n ≤ r)
    (hm : m ≤ (3*n+13)*r+10*n+1)  :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ x ≤ r, ∃ y ≤ r, ∃ z ≤ r,
      2^k = m + ((2*n-1)*x+(2*n-3)*y+(2*n-7)*z) := by
  let v := m
  have ex : ∃ k : ℕ, 2 ≤ k ∧ ∃ x ≤ r, ∃ y ≤ r, ∃ z ≤ r,
      2^k = v+((2*n-1)*x+(2*n-3)*y+(2*n-7)*z) := by
    by_cases small : n ≤ 20
    · rw [span,if_pos small] at hr
      interval_cases n
      · exact DyadicCover.odd19 hr (by unfold v; omega)
      · exact DyadicCover.odd20 hr (by unfold v; omega)
    rw [span,if_neg small] at hr
    have bound : v ≤ (3*n+13)*r+10*n+1 := by exact hm
    have num : 2*((2*n-3)*(2*n-3))+(2*n-7) ≤ ((2*n-1)+(2*n-3))*r ∧
        v+3*((2*n-3)*(2*n-3)) ≤ ((2*n-1)+(2*n-3)+(2*n-7))*r := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hr
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (by omega : 21 ≤ n)
      rw [hj,hi] at bound ⊢
      rw [show 2*(21+i)-1=41+2*i by omega]
      rw [show 2*(21+i)-3=39+2*i by omega]
      rw [show 2*(21+i)-7=35+2*i by omega]
      ring_nf at bound ⊢
      omega
    have p : DyadicCover.Three (2*n-1) (2*n-3) (2*n-7) ((2*n-3)*(2*n-3)) r := by
      apply DyadicCover.translate (by omega) num.1
      intro w l h
      rw [add_mul,add_comm ((2*n-1)*r)] at h
      rw [show 2*n-1=2*n-3+2 by omega] at h ⊢
      obtain ⟨x,hx,y,hy,e⟩ := central (by omega : (2*n-3)%2=1) (by omega) l h
      exact ⟨y,hy,x,hx,e.trans (add_comm _ _)⟩
    exact p.power (DyadicCover.dyadic v _ (by nlinarith [show 2 ≤ 2*n-3 by omega]) num.2)
  exact ex
end OddFarCycles.Chain
end

section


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

theorem patch_thick (xs : List (Block G n)) :
    DyadicCover.Thick G (patch xs) (3*xs.length) := by
  induction xs with
  | nil => exact DyadicCover.Thick.empty _ _
  | cons A xs ih =>
    rw [List.length_cons,Nat.mul_succ]
    exact ih.union A.thick

theorem patch_size (xs : List (Block G n)) : (patch xs).card ≤ (3*(3*n+3))*xs.length := by
  induction xs with
  | nil => simp [patch]
  | cons B xs ih =>
    rw [patch,List.length_cons,Nat.mul_succ]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih B.size)

def recent (xs : List (Block G n)) := patch (xs.take (span n))

theorem recent_size (xs : List (Block G n)) :
    (recent xs).card ≤ reachCap n*(3*n+3) := by
  unfold recent reachCap
  refine (patch_size _).trans ?_
  exact (Nat.mul_le_mul_left _ (List.length_take_le _ _)).trans (le_of_eq (by ring))

theorem recent_thick (xs : List (Block G n)) :
    DyadicCover.Thick G (recent xs) (reachCap n) :=
  (patch_thick _).weaken (Nat.mul_le_mul_left _ (List.length_take_le _ _))

theorem recent_cons (B : Block G n) (xs : List (Block G n)) :
    ∀ z ∈ recent (B::xs), z ∈ B.area ∨ z ∈ recent xs := by
  unfold recent
  generalize span n=k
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

/- A segment has a base route and three independent counts of increments.
Each new block can contribute one increment of each kind. -/
namespace OddFarCycles.Chain
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n r : ℕ} {a b : V} {S : Finset V}

def Choices (G : SimpleGraph V) (n : ℕ) (S : Finset V) (a b : V) (r : ℕ) : Prop :=
  ∃ m, r ≤ m ∧ m ≤ (3*n+13)*r ∧ ∀ x y z : ℕ, x ≤ r → y ≤ r → z ≤ r →
    Part G S a b (m + ((2*n-1)*x+(2*n-3)*y+(2*n-7)*z))

theorem split_count (x : ℕ) (hx : x ≤ r+1) : ∃ i j, i ≤ r ∧ j ≤ 1 ∧ x = i+j := by
  by_cases h : x ≤ r
  · exact ⟨x,0,h,by decide,rfl⟩
  · exact ⟨r,1,le_rfl,le_rfl,by omega⟩

theorem no_choices (G : SimpleGraph V) (n : ℕ) (S : Finset V) (b : V) :
    Choices G n S b b 0 := by
  refine ⟨0,le_rfl,Nat.zero_le _,?_⟩
  intro x y z hx hy hz
  exact Or.inl ⟨rfl,by simp [Nat.eq_zero_of_le_zero hx,Nat.eq_zero_of_le_zero hy,Nat.eq_zero_of_le_zero hz]⟩

variable [DecidableEq V]

theorem Choices.extend (hc : Choices G n S a b r) (B : Block G n)
    (h : G.Adj b B.start) (hd : Disjoint S B.area) :
    Choices G n (S ∪ B.area) a B.stop (r+1) := by
  obtain ⟨m,hm,hm',routes⟩ := hc
  refine ⟨m+B.base,Nat.add_le_add hm B.pos,?_,?_⟩
  · rw [Nat.mul_succ]
    exact Nat.add_le_add hm' B.short
  intro x y z hx hy hz
  obtain ⟨i,j,hi,hj,rfl⟩ := split_count x hx
  obtain ⟨k,l,hk,hl,rfl⟩ := split_count y hy
  obtain ⟨a,b,ha,hb,rfl⟩ := split_count z hz
  have p := (routes i k a hi hk ha).extend (B.routes j l b hj hl hb) h hd
  rw [show m+B.base + ((2*n-1)*(i+j)+(2*n-3)*(k+l)+(2*n-7)*(a+b)) =
    (m + ((2*n-1)*i+(2*n-3)*k+(2*n-7)*a)) + (B.base + ((2*n-1)*j+(2*n-3)*l+(2*n-7)*b)) by ring]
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
    (hn : 19 ≤ n) (B A : Block G n)
    (h : G.Adj b B.start) (meeting : ¬ Disjoint B.area A.area)
    (hr : span n ≤ r) (choices : Choices G n S A.stop b r)
    (hd : Disjoint S (B.area ∪ A.area)) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨m,hm,hm',routes⟩ := choices
  obtain ⟨q,hq,back⟩ := contact B A meeting
  have large : 3 ≤ span n := by unfold span; split <;> omega
  have cycles (x y z : ℕ) (hx : x ≤ r) (hy : y ≤ r) (hz : z ≤ r) :
      cycleGraph (m+q+((2*n-1)*x+(2*n-3)*y+(2*n-7)*z)) ⊑ G := by
    rw [add_right_comm m q]
    exact ((routes x y z hx hy hz).extend back h hd).close (by omega)
  obtain ⟨k,hk,x,hx,y,hy,z,hz,he⟩ := gate hn hr (by omega : m+q ≤ (3*n+13)*r+10*n+1)
  exact ⟨k,hk,he.symm ▸ cycles x y z hx hy hz⟩

theorem collision {b : V} {xs : List (Block G n)}
    (hn : 19 ≤ n) (hv : Valid xs b)
    (B : Block G n) (h : G.Adj b B.start)
    (fresh : Disjoint B.area (recent xs)) (touch : ¬ Disjoint B.area (patch xs)) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨pre,A,post,rfl,hB,meeting⟩ := first_contact B xs touch
  obtain ⟨hA,choices⟩ := hv.segment pre A post rfl
  have hr : span n ≤ pre.length := le_of_not_gt fun hlt =>
    meeting (Finset.disjoint_of_subset_right (patch_prefix pre post A hlt) fresh)
  exact close_segment hn B A h meeting hr choices (Finset.disjoint_union_right.mpr ⟨hB,hA⟩)

end Chain

open Chain in
theorem dyadic [Fintype V] (hn : 19 ≤ n) (supply : Plenty G n d)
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
        supply b c adj (recent xs) (recent_size xs) (recent_thick xs) clear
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

/-- The regularly covered cubic odd-girth case above the stated
girth threshold, with no assumption on overlap of shortest cycles. -/
theorem high {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 3) (reg : DyadicCover.Regular G G.girth)
    (large : 39 ≤ G.girth) (odd : Odd G.girth) :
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
  let d := n
  rw [hn] at reg
  have make := supply g hd reg (d := d) (by omega) rfl
    (reachCap n) (plenty_room (by omega) rfl)
  exact dyadic (by omega) make (C.toHom.map_rel (OddSignedFactor.next_port 0))

end OddFarCycles

end
end

open SimpleGraph
open scoped Classical

theorem cubic_large_girth_of_regular_cover {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3)
    (reg : DyadicCover.Regular G G.girth) (large : 39 ≤ G.girth) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  rcases Nat.even_or_odd G.girth with even|odd
  · exact FarCycles.even_high G hd reg large even
  · exact OddFarCycles.high G hd reg large odd

/-- The fractional shortest-cycle cover criterion for arbitrary finite cubic graphs. -/
theorem cubic_large_girth_of_fractional_cover {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3) (large : 39 ≤ G.girth)
    {I : Type} [Fintype I] (f : I → (cycleGraph G.girth).Copy G)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {M : ℝ} (pos : 0 < M)
    (mass : ∀ x, ∑ i, (if x ∈ Set.range (f i) then w i else 0) = M) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G :=
  cubic_large_girth_of_regular_cover G hd (DyadicCover.of_real f w hw pos mass) large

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
open Finset SimpleGraph
open scoped Classical

lemma balanced_or_price {V I : Type} [Fintype V] [Fintype I] (S : I → Set V) :
    (∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ x, (∑ i with x ∈ S i, w i) = 1) ∨
      ∃ p : V → ℝ, 0 < ∑ x, p x ∧ ∀ i, ∑ x ∈ (S i).toFinset, p x ≤ 0 := by
  apply or_iff_not_imp_left.mpr
  intro bad
  obtain ⟨p,q,_,_,gap,cap⟩ := separate S 1 le_rfl (by
    rintro ⟨w,hw,mass⟩
    exact bad ⟨w,hw,fun x => (mass x).2.antisymm (mass x).1⟩)
  refine ⟨fun x => p x - q x,?_,?_⟩
  · rw [sum_sub_distrib,sub_pos]
    rwa [one_mul] at gap
  · intro i
    rw [sum_sub_distrib,sub_nonpos]
    exact cap i

lemma price_sum {V : Type} [Fintype V] {g : ℕ} (p : V → ℝ) (S : Set V)
    (f : Fin g → V) (inj : Function.Injective f) (eq : Set.range f = S) :
    ∑ i, p (f i) = ∑ x ∈ S.toFinset, p x := by
  have h : univ.image f = S.toFinset := by
    ext x
    simp [← eq]
  rw [← h,sum_image inj.injOn]

end CycleDual

open SimpleGraph
open scoped Classical

/-- Any cubic counterexample of sufficient girth admits vertex prices with
positive sum but nonpositive sum around each shortest cycle. -/
theorem cubic_girth_prices {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x=3) (large : 39 ≤ G.girth)
    (no : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) :
    ∃ p : V → ℝ, 0 < ∑ x, p x ∧
      ∀ C : (cycleGraph G.girth).Copy G, ∑ i, p (C i) ≤ 0 := by
  let I := {A : Set V // ∃ C : (cycleGraph G.girth).Copy G, Set.range C = A}
  let : Fintype I := Fintype.ofFinite I
  choose f hf using fun i : I => i.property
  let S : I → Set V := fun i => Set.range (f i)
  rcases CycleDual.balanced_or_price S with ⟨w,hw,mass⟩|⟨p,pos,cap⟩
  · apply False.elim
    apply no
    apply cubic_large_girth_of_fractional_cover G hd large f w hw zero_lt_one
    intro x
    simpa only [Finset.sum_filter,S] using mass x
  refine ⟨p,pos,?_⟩
  intro C
  let i : I := ⟨Set.range C,C,rfl⟩
  have eq : Set.range C = S i := (hf i).symm
  exact le_trans (le_of_eq (CycleDual.price_sum p (S i) (fun j => C j) C.injective eq)) (cap i)

end

end

section
/- Periodic turns in even polygons. All certificates for bounded chains
are evaluated by the kernel. The bit at j records the existence of a
route with j vertices in the polygons after the first polygon. -/
namespace Wheel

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
end Wheel

end

section
/- Vertex-counted paths on a chain of disjoint even polygons. The segment
operations build on the 14-cycle chain proof by @qtyan0721, PR 260883
at cdbb89c1fa87dd9cd1783c502385d53302fe5869 (Apache 2.0). -/
namespace Wheel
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
end Wheel

end

section
open SimpleGraph Function Fin.NatCast
namespace Wheel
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

end Wheel

end

section
open SimpleGraph Function Fin.NatCast
namespace Wheel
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
end Wheel

end

section
open SimpleGraph Function Fin.NatCast
namespace Wheel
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
end Wheel

end

section
open SimpleGraph Function Fin.NatCast
namespace Wheel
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

end Wheel

end

section
namespace Wheel

def c18 : Chart 9 :=
  ⟨3, (fun i => if i=1 then 2 else if i=2 then 4 else 1), (fun _ => 0), 9, 54, 33,
    (fun i => if i=0 then 3 else if i=1 then 3 else if i=2 then 3 else 0),
    (fun i => if i=0 then (fun j => j == 9) else if i=1 then (fun j => j == 9) else if i=2 then (fun j => j == 9) else (fun _ => false))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked18 : c18.Valid := by
  constructor <;> decide +kernel

def c20 : Chart 10 :=
  ⟨3, (fun i => if i=1 then 4 else if i=2 then 5 else 1), (fun _ => 0), 12, 80, 46,
    (fun i => if i=0 then 4 else if i=2 then 4 else 0),
    (fun i => if i=0 then (fun j => j == 10) else if i=2 then (fun j => j == 10) else (fun _ => false))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked20 : c20.Valid := by
  constructor <;> decide +kernel

def c22 : Chart 11 :=
  ⟨4, (fun i => if i=2 then 2 else if i=3 then 3 else 1), (fun _ => 0), 16, 108, 61,
    (fun i => if i=0 then 7 else if i=1 then 7 else if i=2 then 7 else if i=3 then 7 else 0),
    (fun i => if i=0 then (fun j => j == 1) else if i=1 then (fun j => j == 2) else if i=2 then (fun j => j == 3) else if i=3 then (fun j => j == 1) else (fun _ => false))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked22 : c22.Valid := by
  constructor <;> decide +kernel

def c24 : Chart 12 :=
  ⟨3, (fun i => if i=1 then 3 else if i=2 then 4 else 1), (fun _ => 0), 12, 92, 53,
    (fun _ => 0),
    (fun _ _ => false)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked24 : c24.Valid := by
  constructor <;> decide +kernel

end Wheel

end

section
namespace Wheel

def c26 : Chart 13 :=
  ⟨4, (fun i => if i=1 then 2 else if i=3 then 6 else 1), (fun _ => 0), 16, 112, 64,
    (fun i => if i=0 then 5 else if i=2 then 5 else 0),
    (fun i => if i=0 then (fun j => j == 13) else if i=2 then (fun j => j == 13) else (fun _ => false))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked26 : c26.Valid := by
  constructor <;> decide +kernel

def c28 : Chart 14 :=
  ⟨4, (fun i => if i=1 then 5 else if i=2 then 2 else if i=3 then 6 else 1), (fun _ => 0), 12, 102, 59,
    (fun i => if i=3 then 3 else 0),
    (fun i => if i=3 then (fun j => j == 11) else (fun _ => false))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked28 : c28.Valid := by
  constructor <;> decide +kernel

def c30 : Chart 15 :=
  ⟨4, (fun i => if i=1 then 2 else if i=2 then 4 else if i=3 then 4 else 1), (fun _ => 0), 16, 152, 85,
    (fun i => if i=1 then 5 else if i=3 then 7 else 0),
    (fun i => if i=1 then (fun j => j == 15) else if i=3 then (fun j => j == 15) else (fun _ => false))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked30 : c30.Valid := by
  constructor <;> decide +kernel

def c34 : Chart 17 :=
  ⟨3, (fun i => if i=1 then 2 else if i=2 then 4 else 1), (fun _ => 0), 18, 194, 107,
    (fun _ => 0),
    (fun _ _ => false)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked34 : c34.Valid := by
  constructor <;> decide +kernel

end Wheel

end

section
namespace Wheel

def c36 : Chart 18 :=
  ⟨4, (fun i => if i=1 then 2 else if i=2 then 4 else if i=3 then 7 else 1), (fun _ => 0), 12, 136, 78,
    (fun _ => 0),
    (fun _ _ => false)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked36 : c36.Valid := by
  constructor <;> decide +kernel

def c38 : Chart 19 :=
  ⟨4, (fun i => if i=1 then 2 else if i=2 then 9 else if i=3 then 3 else 1), (fun _ => 0), 16, 160, 91,
    (fun i => if i=1 then 7 else if i=2 then 5 else if i=3 then 7 else 0),
    (fun i => if i=1 then (fun j => j == 17 || j == 19) else if i=2 then (fun j => j == 18) else if i=3 then (fun j => j == 9) else (fun _ => false))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked38 : c38.Valid := by
  constructor <;> decide +kernel

def c40 : Chart 20 :=
  ⟨5, (fun i => if i=1 then 13 else if i=2 then 2 else if i=3 then 5 else if i=4 then 3 else 1), (fun _ => 0), 10, 116, 69,
    (fun i => if i=1 then 4 else if i=3 then 3 else if i=4 then 4 else 0),
    (fun i => if i=1 then (fun j => j == 13) else if i=3 then (fun j => j == 18 || j == 20) else if i=4 then (fun j => j == 12 || j == 14) else (fun _ => false))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked40 : c40.Valid := by
  constructor <;> decide +kernel

def c42 : Chart 21 :=
  ⟨4, (fun i => if i=1 then 6 else if i=2 then 3 else if i=3 then 2 else 1), (fun _ => 0), 16, 190, 107,
    (fun i => if i=0 then 6 else if i=1 then 5 else if i=2 then 5 else if i=3 then 6 else 0),
    (fun i => if i=0 then (fun j => j == 20) else if i=1 then (fun j => j == 18 || j == 20) else if i=2 then (fun j => j == 21) else if i=3 then (fun j => j == 18 || j == 20) else (fun _ => false))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked42 : c42.Valid := by
  constructor <;> decide +kernel

def c44 : Chart 22 :=
  ⟨3, (fun i => if i=1 then 2 else if i=2 then 3 else 1), (fun _ => 0), 30, 432, 228,
    (fun _ => 0),
    (fun _ _ => false)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked44 : c44.Valid := by
  constructor <;> decide +kernel

end Wheel

end

section
namespace Wheel

def c10 : Chart 5 :=
  ⟨3, (fun i => if i=1 then 2 else if i=2 then 3 else 1), (fun _ => 0), 9, 31, 19,
    (fun i => if i=0 then 2 else if i=2 then 1 else 0),
    (fun i => if i=0 then (fun j => j == 3) else if i=2 then (fun j => j == 5) else (fun _ => false))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked10 : c10.Valid := by
  constructor <;> decide +kernel

def c12 : Chart 6 :=
  ⟨3, (fun i => if i=1 then 2 else if i=2 then 4 else 1), (fun i => if i = 2 then 0 else 1), 9, 38, 23,
    (fun i => if i=0 then 2 else if i=1 then 2 else 0),
    (fun i => if i=0 then (fun j => j == 6) else if i=1 then (fun j => j == 6) else (fun _ => false))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked12 : c12.Valid := by
  constructor <;> decide +kernel

def c14 : Chart 7 :=
  ⟨5, (fun i => if i=2 then 2 else if i=4 then 4 else 1), (fun _ => 0), 10, 44, 27,
    (fun i => if i=4 then 3 else 0),
    (fun i => if i=4 then (fun j => j == 7) else (fun _ => false))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
theorem checked14 : c14.Valid := by
  constructor <;> decide +kernel

end Wheel

end

section
open SimpleGraph
open scoped Classical

namespace Wheel
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {I : Type}

lemma bounded (h : ℕ) [NeZero (2*h)] (x : V) (low : 5 ≤ h) (high : h ≤ 22)
    (deg : ∀ x, 3 ≤ G.degree x)
    (f : I → (cycleGraph (2*h)).Copy G) (part : ∀ x, ∃! i, x ∈ Set.range (f i))
    (g : ∀ t, 3 ≤ t → t < 2*h → ¬ cycleGraph t ⊑ G)
    (odd : ∀ j, 1 ≤ j → ¬ cycleGraph (2*j+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  let rot (i : I) (a : Fin (2*h)) : (cycleGraph (2*h)).Copy G :=
    ⟨⟨fun j => f i (j+a), by
      intro j k e
      apply (f i).toHom.map_rel
      rw [adj (by omega)] at e ⊢
      simpa only [add_sub_add_right_eq_sub] using e⟩,
      fun _ _ eq => add_right_cancel ((f i).injective eq)⟩
  have rr (i : I) (a : Fin (2*h)) : Set.range (rot i a) = Set.range (f i) := by
    ext y
    exact ⟨fun ⟨j,e⟩ => ⟨j+a,e⟩, fun ⟨j,e⟩ => ⟨j-a,by change f i (j-a+a) = y; simpa using e⟩⟩
  have cover : ∃ F : Set ((cycleGraph (2*h)).Copy G), (∀ y, ∃ D ∈ F, D 0 = y) ∧
      ∀ A ∈ F, ∀ B ∈ F, ∀ y, y ∈ Set.range A → y ∈ Set.range B →
        Set.range A = Set.range B := by
    refine ⟨{A | ∃ i a, rot i a = A},?_,?_⟩
    · intro y
      obtain ⟨i,⟨a,rfl⟩,_⟩ := part y
      exact ⟨rot i a,⟨i,a,rfl⟩,by change f i (0+a) = _; simp⟩
    · rintro _ ⟨i,a,rfl⟩ _ ⟨j,b,rfl⟩ y hi hj
      rw [rr] at hi hj
      rw [rr,rr,(part y).unique hi hj]
  interval_cases h
  · exact tiled checked10 x deg cover g odd
  · exact tiled checked12 x deg cover g odd
  · exact tiled checked14 x deg cover g odd
  · exact ⟨4,by decide,⟨(cover.choose_spec.1 x).choose⟩⟩
  · exact tiled checked18 x deg cover g odd
  · exact tiled checked20 x deg cover g odd
  · exact tiled checked22 x deg cover g odd
  · exact tiled checked24 x deg cover g odd
  · exact tiled checked26 x deg cover g odd
  · exact tiled checked28 x deg cover g odd
  · exact tiled checked30 x deg cover g odd
  · exact ⟨5,by decide,⟨(cover.choose_spec.1 x).choose⟩⟩
  · exact tiled checked34 x deg cover g odd
  · exact tiled checked36 x deg cover g odd
  · exact tiled checked38 x deg cover g odd
  · exact tiled checked40 x deg cover g odd
  · exact tiled checked42 x deg cover g odd
  · exact tiled checked44 x deg cover g odd

end Wheel

/-- A spanning partition into shortest cycles suffices in any finite cubic
bipartite graph of girth at least ten. -/
theorem cubic_bipartite_partition {V I : Type} [Fintype V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hd : ∀ x, G.degree x = 3)
    (bp : G.IsBipartite) (low : 10 ≤ G.girth)
    (f : I → (cycleGraph G.girth).Copy G)
    (part : ∀ x, ∃! i, x ∈ Set.range (f i)) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases large : 39 ≤ G.girth
  · apply cubic_large_girth_of_fractional_cover G hd large f (fun _ => 1) (fun _ => zero_le_one) zero_lt_one
    intro x
    obtain ⟨i,hi,un⟩ := part x
    rw [Finset.sum_eq_single i]
    · exact if_pos hi
    · intro j _ ne
      exact if_neg (fun h => ne (un j h))
    · simp
  have cyclic : ¬ G.IsAcyclic := by
    intro h
    rw [girth_eq_zero.mpr h] at low
    omega
  obtain ⟨v,p,hp,he⟩ := exists_girth_eq_length.mpr cyclic
  let c : G.Coloring Bool := recolorOfEquiv G finTwoEquiv bp.some
  have even : Even G.girth := he.symm ▸ (c.even_length_iff_congr p).mpr Iff.rfl
  obtain ⟨h,eq⟩ := even_iff_two_dvd.mp even
  revert f
  rw [eq]
  intro f part
  let : NeZero (2*h) := ⟨by omega⟩
  refine Wheel.bounded h v (by omega) (by omega) (fun y => (hd y).ge) f part ?_ ?_
  · intro t ht hlt copy
    obtain ⟨_,_,hc,e⟩ := (cycleGraph_isContained_iff ht).mp copy
    have := girth_le_length hc
    omega
  · intro j hj copy
    obtain ⟨_,q,_,e⟩ := (cycleGraph_isContained_iff (by omega)).mp copy
    obtain ⟨r,hr⟩ := (c.even_length_iff_congr q).mpr Iff.rfl
    omega

end

section
section
/- A propagated unused edge forces disjoint supports in any fixed length. -/
namespace FactorSplit
open SimpleGraph
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {m : ℕ} [NeZero m]

private theorem along (hm : 3 ≤ m) (i : Fin m) : (cycleGraph m).Adj i (i+1) := by
  apply cycleGraph_adj'.mpr
  right
  rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]

variable [Fintype V] [DecidableRel G.Adj]
private theorem cubic_neighbors (degree : ∀ v, G.degree v = 3) {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ w, G.Adj v w → w = a ∨ w = b ∨ w = c := by
  classical
  have subset : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro w member
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using member :
      w = a ∨ w = b ∨ w = c) with rfl | rfl | rfl
    all_goals exact (G.mem_neighborFinset _ _).mpr (by assumption)
  have card : ({a, b, c} : Finset V).card = 3 := by simp [hab, hac, hbc]
  have same : ({a, b, c} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le subset (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, degree, card])
  intro w edge
  have member : w ∈ ({a, b, c} : Finset V) := by rw [same]; exact (G.mem_neighborFinset _ _).mpr edge
  simpa only [Finset.mem_insert, Finset.mem_singleton] using member


theorem partition (hm : 3 ≤ m) (hd : ∀ v, G.degree v = 3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (existsCycle : cycleGraph m ⊑ G)
    (unused : ¬ ∀ x y, G.Adj x y → ∃ C : (cycleGraph m).Copy G,
      ∃ i j, (cycleGraph m).Adj i j ∧ C i = x ∧ C j = y) :
    ∃ (H : Type) (_ : Fintype H) (e : H × Fin m ≃ V),
      ∀ s i j, (cycleGraph m).Adj i j → G.Adj (e (s,i)) (e (s,j)) := by
  classical
  let used (x y : V) := ∃ C : (cycleGraph m).Copy G,
    ∃ i j, (cycleGraph m).Adj i j ∧ C i = x ∧ C j = y
  obtain ⟨x,hx⟩ := not_forall.mp unused
  obtain ⟨y,hy⟩ := not_forall.mp hx
  obtain ⟨he,hno⟩ := Classical.not_imp.mp hy
  have miss (z : V) : ∃ w, G.Adj z w ∧ ¬ used z w := by
    obtain ⟨g,rfl⟩ := ht x z
    refine ⟨g y,g.map_rel_iff.mpr he,?_⟩
    rintro ⟨C,i,j,hij,hi,hj⟩
    apply hno
    refine ⟨g.symm.toCopy.comp C,i,j,hij,?_,?_⟩
    · change g.symm (C i) = x
      simp [hi]
    · change g.symm (C j) = y
      simp [hj]
  have stay (C : (cycleGraph m).Copy G) {v z : V} (hv : v ∈ Set.range C)
      (hz : G.Adj v z) (hu : used v z) : z ∈ Set.range C := by
    obtain ⟨i,rfl⟩ := hv
    obtain ⟨w,hw,hnw⟩ := miss (C i)
    have ep := along hm i
    have em := (along hm (i-1)).symm
    rw [show i - 1 + 1 = i by abel] at em
    have ne : C (i+1) ≠ C (i-1) := by
      intro h
      have htwo : (2 : Fin m) = 0 := by
        calc
          (2 : Fin m) = (i+1)-(i-1) := by rw [← one_add_one_eq_two]; abel
          _ = 0 := sub_eq_zero.mpr (C.injective h)
      have hv := congrArg Fin.val htwo
      have hc : (2 : Fin m).val = 2 := Fin.val_cast_of_lt (show 2 < m by omega)
      rw [hc,Fin.val_zero] at hv
      omega
    have np : C (i+1) ≠ w := fun h => hnw ⟨C,_,_,ep,rfl,h⟩
    have nm : C (i-1) ≠ w := fun h => hnw ⟨C,_,_,em,rfl,h⟩
    rcases cubic_neighbors hd (C.toHom.map_rel ep) (C.toHom.map_rel em) hw ne np nm z hz with h|h|h
    · exact ⟨_,h.symm⟩
    · exact ⟨_,h.symm⟩
    · exact (hnw (h ▸ hu)).elim
  have propagate (C D : (cycleGraph m).Copy G) (v : V)
      (hv : v ∈ Set.range C) (hw : v ∈ Set.range D) : Set.range C ⊆ Set.range D := by
    obtain ⟨i,rfl⟩ := hv
    have travel (n : ℕ) : C (i + (n : Fin m)) ∈ Set.range D := by
      induction n with
      | zero => simpa using hw
      | succ n ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact stay D ih (C.toHom.map_rel (along hm _)) ⟨C,_,_,along hm _,rfl,rfl⟩
    rintro _ ⟨j,rfl⟩
    simpa using travel (j-i).val
  let H := {s : Set V // ∃ C : (cycleGraph m).Copy G, Set.range C = s}
  let F := fun s : H => s.property.choose
  have rangeF (s : H) : Set.range (F s) = s.val := s.property.choose_spec
  let f : H × Fin m → V := fun z => F z.1 z.2
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨s,i⟩ ⟨t,j⟩ (eq : F s i = F t j)
      have hs : F s i ∈ Set.range (F s) := ⟨_,rfl⟩
      have ht' : F s i ∈ Set.range (F t) := ⟨_,eq.symm⟩
      have heq : s = t := by
        apply Subtype.ext
        rw [← rangeF s,← rangeF t]
        exact Set.Subset.antisymm (propagate _ _ _ hs ht') (propagate _ _ _ ht' hs)
      subst t
      exact Prod.ext rfl ((F s).injective eq)
    · intro v
      obtain ⟨C⟩ := existsCycle
      obtain ⟨g,hg⟩ := ht (C 0) v
      let D := g.toCopy.comp C
      let s : H := ⟨Set.range D,D,rfl⟩
      have hv : v ∈ Set.range (F s) := by rw [rangeF]; exact ⟨0,hg⟩
      obtain ⟨i,hi⟩ := hv
      exact ⟨(s,i),hi⟩
  exact ⟨H,Fintype.ofFinite H,Equiv.ofBijective f bij,fun s _ _ h => (F s).toHom.map_rel h⟩

end FactorSplit

end

open SimpleGraph Finset
open scoped Classical

lemma DyadicCover.transitive {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    [NeZero m] (ht : ∀ x y, ∃ g : G ≃g G, g x = y) (C : (cycleGraph m).Copy G) :
    DyadicCover.Regular G m := by
  let ev : ((cycleGraph m).Copy G) → Fin m → V := fun D => D
  let : Finite (((cycleGraph m).Copy G)) := Finite.of_injective ev (fun _ _ h => Copy.ext (congrFun h))
  let : Fintype (((cycleGraph m).Copy G)) := Fintype.ofFinite _
  let A := fun x : V => univ.filter fun D : ((cycleGraph m).Copy G) => x ∈ Set.range D
  have mem (x : V) (D : ((cycleGraph m).Copy G)) : D ∈ A x ↔ x ∈ Set.range D := by simp [A]
  have le (x y : V) : (A x).card ≤ (A y).card := by
    obtain ⟨g,hg⟩ := ht x y
    let f := fun D : ((cycleGraph m).Copy G) => g.toCopy.comp D
    have inj : Function.Injective f := by
      intro D E h
      exact Copy.ext (fun i => g.injective (congrArg (fun P : ((cycleGraph m).Copy G) => P i) h))
    have sub : (A x).image f ⊆ A y := by
      intro D h
      obtain ⟨E,hE,rfl⟩ := mem_image.mp h
      obtain ⟨i,hi⟩ := (mem _ _).mp hE
      exact (mem _ _).mpr ⟨i,(congrArg g hi).trans hg⟩
    simpa only [card_image_of_injective _ inj] using card_le_card sub
  apply DyadicCover.of_indexed (fun D : (cycleGraph m).Copy G => D)
    (card_pos.mpr ⟨C,(mem (C 0) C).mpr ⟨0,rfl⟩⟩)
  intro x
  simpa only [sum_boole,Nat.cast_id,A] using le_antisymm (le x (C 0)) (le (C 0) x)

/-- The fractional-cover theorem applied to the family of all shortest cycles. -/
theorem cubic_transitive_39 {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x = 3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x = y) (large : 39 ≤ G.girth) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  have cyclic : ¬ G.IsAcyclic := by
    intro h
    rw [girth_eq_zero.mpr h] at large
    omega
  obtain ⟨v,p,hp,he⟩ := exists_girth_eq_length.mpr cyclic
  let : NeZero G.girth := ⟨by omega⟩
  obtain ⟨C⟩ : cycleGraph G.girth ⊑ G :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨v,p,hp,he.symm⟩
  exact cubic_large_girth_of_regular_cover G hd (DyadicCover.transitive ht C) large

/-- A missed edge forces the partition without any hypothesis on other overlaps. -/
theorem cubic_transitive_missed {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ x, G.degree x = 3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (bp : G.IsBipartite) (low : 10 ≤ G.girth)
    (miss : ¬ ∀ x y, G.Adj x y → ∃ C : (cycleGraph G.girth).Copy G,
      ∃ i j, (cycleGraph G.girth).Adj i j ∧ C i = x ∧ C j = y) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  have cyclic : ¬ G.IsAcyclic := by
    intro h
    rw [girth_eq_zero.mpr h] at low
    omega
  obtain ⟨v,p,hp,he⟩ := exists_girth_eq_length.mpr cyclic
  let : NeZero G.girth := ⟨by omega⟩
  have copy : cycleGraph G.girth ⊑ G :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨v,p,hp,he.symm⟩
  obtain ⟨H,ft,e,j⟩ := FactorSplit.partition (by omega) hd ht copy miss
  let f (i : H) : (cycleGraph G.girth).Copy G :=
    ⟨⟨fun a => e (i,a),j i _ _⟩,fun _ _ heq => congrArg Prod.snd (e.injective heq)⟩
  apply cubic_bipartite_partition G hd bp low f
  intro x
  obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective x
  exact ⟨i,⟨a,rfl⟩,fun _ ⟨_,eq⟩ => congrArg Prod.fst (e.injective eq)⟩

end
#print axioms cubic_bipartite_partition
#print axioms cubic_transitive_missed
#print axioms cubic_transitive_39
