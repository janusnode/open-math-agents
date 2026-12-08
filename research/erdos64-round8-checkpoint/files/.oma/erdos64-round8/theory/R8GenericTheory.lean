import Mathlib
namespace FullTurnCertificate
open SimpleGraph Function
def ExactContacts {U V : Type*} (f : U → V) (E : Fin 12 → V)
    (contact : Fin 12 → Option U) : Prop :=
  ∀ i u, contact i = some u ↔ E i = f u
theorem exists_exactContacts {U V : Type*} {f : U → V}
    (hf : Injective f) (E : Fin 12 → V) :
    ∃ contact : Fin 12 → Option U, ExactContacts f E contact := by
  classical
  let contact : Fin 12 → Option U := fun i =>
    if h : E i ∈ Set.range f then some (Classical.choose h) else none
  refine ⟨contact, ?_⟩
  intro i u
  by_cases h : E i ∈ Set.range f
  · simp only [contact, dif_pos h, Option.some.injEq]
    constructor
    · rintro rfl
      exact (Classical.choose_spec h).symm
    · intro he
      exact hf ((Classical.choose_spec h).trans he)
  · constructor
    · intro he
      simp only [contact, dif_neg h] at he
      cases he
    · intro he
      exact False.elim (h ⟨u, he.symm⟩)
abbrev ExtensionVertex {U : Type*} (contact : Fin 12 → Option U) :=
  U ⊕ {i : Fin 12 // contact i = none}
def encode {U : Type*} (contact : Fin 12 → Option U) (i : Fin 12) :
    ExtensionVertex contact :=
  match h : contact i with
  | none => .inr ⟨i, h⟩
  | some u => .inl u
def realize {U V : Type*} {contact : Fin 12 → Option U}
    (f : U → V) (E : Fin 12 → V) : ExtensionVertex contact → V
  | .inl u => f u
  | .inr i => E i.val
theorem realize_encode {U V : Type*} {f : U → V} {E : Fin 12 → V}
    {contact : Fin 12 → Option U} (hc : ExactContacts f E contact) (i : Fin 12) :
    realize f E (encode contact i) = E i := by
  unfold encode
  split
  · rfl
  · rename_i u h
    exact ((hc i u).mp h).symm
theorem realize_injective {U V : Type*} {f : U → V} {E : Fin 12 → V}
    {contact : Fin 12 → Option U} (hf : Injective f) (hE : Injective E)
    (hc : ExactContacts f E contact) : Injective (@realize U V contact f E) := by
  intro a b hab
  cases a with
  | inl u =>
    cases b with
    | inl v => exact congrArg Sum.inl (hf hab)
    | inr i =>
      have hs := (hc i.val u).mpr hab.symm
      rw [i.property] at hs
      cases hs
  | inr i =>
    cases b with
    | inl u =>
      have hs := (hc i.val u).mpr hab
      rw [i.property] at hs
      cases hs
    | inr j =>
      exact congrArg Sum.inr (Subtype.ext (hE hab))
theorem encode_injective {U V : Type*} {f : U → V} {E : Fin 12 → V}
    {contact : Fin 12 → Option U} (hE : Injective E)
    (hc : ExactContacts f E contact) : Injective (encode contact) := by
  intro i j hij
  apply hE
  rw [← realize_encode hc i, ← realize_encode hc j, hij]
def extensionGraph {U : Type*} (H : SimpleGraph U) (contact : Fin 12 → Option U) :
    SimpleGraph (ExtensionVertex contact) where
  Adj a b := a ≠ b ∧
    ((∃ u v, a = .inl u ∧ b = .inl v ∧ H.Adj u v) ∨
      ∃ i j, a = encode contact i ∧ b = encode contact j ∧ (cycleGraph 12).Adj i j)
  symm := ⟨by
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨u,v,rfl,rfl,huv⟩ | ⟨i,j,rfl,rfl,hij⟩
    · exact Or.inl ⟨v,u,rfl,rfl,huv.symm⟩
    · exact Or.inr ⟨j,i,rfl,rfl,hij.symm⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩
instance {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (contact : Fin 12 → Option U) :
    DecidableRel (extensionGraph H contact).Adj := by
  unfold extensionGraph
  infer_instance
def realizationCopy {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) : (extensionGraph H contact).Copy G where
  toHom := {
    toFun := realize f E
    map_rel' := by
      intro a b h
      rcases h.2 with ⟨u,v,rfl,rfl,huv⟩ | ⟨i,j,rfl,rfl,hij⟩
      · exact f.toHom.map_rel' huv
      · rw [realize_encode hc, realize_encode hc]
        exact E.toHom.map_rel' hij
  }
  injective' := realize_injective f.injective E.injective hc
theorem extend_copy {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) :
    ∃ contact : Fin 12 → Option U, ExactContacts f E contact ∧
      ∃ F : (extensionGraph H contact).Copy G,
        (∀ u, F (.inl u) = f u) ∧ (∀ i, F (encode contact i) = E i) := by
  obtain ⟨contact,hc⟩ := exists_exactContacts f.injective E
  refine ⟨contact,hc,realizationCopy f E hc,?_,?_⟩
  · intro u; rfl
  · intro i; exact realize_encode hc i
theorem mem_old_cycle_iff {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (A : (cycleGraph 12).Copy H) (i : Fin 12) :
    E i ∈ Set.range (f.comp A) ↔ ∃ j, contact i = some (A j) := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,(hc i (A j)).mpr hj.symm⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,((hc i (A j)).mp hj).symm⟩
end FullTurnCertificate
namespace CubicDodecagonIntersection
open SimpleGraph
open Fin.NatCast
theorem paths_eq_of_add_lt_girth {V : Type*} {G : SimpleGraph V} {g : ℕ}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → g ≤ r.length)
    {x y : V} {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath)
    (hsmall : p.length + q.length < g) : p = q := by
  by_contra hne
  obtain ⟨v, _, _, r, hr, hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have := hmin v r hr
  omega
private lemma step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide
private lemma prev_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 11) := by decide
private lemma next_prev_ne : ∀ i : Fin 12, i + 1 ≠ i + 11 := by decide
private def forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12))
  | 0 => Walk.nil.copy rfl (by simp)
  | d + 1 =>
    (forward s d).concat (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using step_adj (s + (d : Fin 12)))
@[simp] private lemma forward_length (s : Fin 12) (d : ℕ) : (forward s d).length = d := by
  induction d with
  | zero => simp [forward]
  | succ d ih => simp [forward, ih]
private lemma arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
private lemma short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide
private theorem exists_short_base_walk (i j : Fin 12) :
    ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
  rcases short_direction i j with hf | hr
  · exact ⟨(forward i (j - i).val).copy rfl (arc_ends i j), by simpa using hf⟩
  · exact ⟨((forward j (i - j).val).copy rfl (arc_ends j i)).reverse, by simpa using hr⟩
private theorem exists_short_walk {V : Type*} {G : SimpleGraph V}
    (C : (cycleGraph 12).Copy G) {x y : V} (hx : x ∈ Set.range C) (hy : y ∈ Set.range C) :
    ∃ p : G.Walk x y, p.length ≤ 6 ∧ ∀ v ∈ p.support, v ∈ Set.range C := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨p, hp⟩ := exists_short_base_walk i j
  refine ⟨p.map C.toHom, by simpa using hp, ?_⟩
  intro v hv
  simp only [Walk.support_map, List.mem_map] at hv
  obtain ⟨k, _, rfl⟩ := hv
  exact ⟨k, rfl⟩
theorem common_vertex_has_common_neighbor {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3) (C D : (cycleGraph 12).Copy G)
    (i : Fin 12) (hi : C i ∈ Set.range D) :
    C (i+1) ∈ Set.range D ∨ C (i+11) ∈ Set.range D := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨j, hj⟩ := hi
  have hc : C (i+1) ≠ C (i+11) := fun h => next_prev_ne i (C.injective h)
  have hd : D (j+1) ≠ D (j+11) := fun h => next_prev_ne j (D.injective h)
  have hcn : ∀ k, C (i+1) ≠ D k := by intro k h; exact hn.1 ⟨k, h.symm⟩
  have hcp : ∀ k, C (i+11) ≠ D k := by intro k h; exact hn.2 ⟨k, h.symm⟩
  let N : Finset V := {C (i+1), C (i+11), D (j+1), D (j+11)}
  have hN : N.card = 4 := by simp [N, hc, hd, hcn, hcp]
  have hsub : N ⊆ G.neighborFinset (C i) := by
    intro x hx
    simp only [N, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr (C.toHom.map_rel' (step_adj i))
    · exact (G.mem_neighborFinset _ _).mpr (C.toHom.map_rel' (prev_adj i))
    · rw [← hj]
      exact (G.mem_neighborFinset _ _).mpr (D.toHom.map_rel' (step_adj j))
    · rw [← hj]
      exact (G.mem_neighborFinset _ _).mpr (D.toHom.map_rel' (prev_adj j))
  have hc := Finset.card_le_card hsub
  have hb := hdeg (C i)
  change (G.neighborFinset (C i)).card ≤ 3 at hb
  omega
def IntervalPattern (p : Fin 12 → Bool) : Prop :=
  ∃ s : Fin 12, ∃ l : Fin 7, 1 ≤ l.val ∧ ∀ i : Fin 12,
    p i = true ↔ (i-s).val ≤ l.val
instance (p : Fin 12 → Bool) : Decidable (IntervalPattern p) := by
  unfold IntervalPattern
  infer_instance
private theorem exists_boundary (p : Fin 12 → Bool)
    (hsome : ∃ i, p i = true) (hmissing : ∃ i, p i = false) :
    ∃ s, p s = true ∧ p (s+11) = false := by
  by_contra hn
  push Not at hn
  have hclosed : ∀ i, p i = true → p (i+11) = true := by
    intro i hi
    exact Bool.eq_true_of_not_eq_false (hn i hi)
  obtain ⟨i, hi⟩ := hsome
  have hstep : ∀ i j : Fin 12, (i-j)+11 = i-(j+1) := by decide
  have hiter : ∀ n : ℕ, p (i-(n : Fin 12)) = true := by
    intro n
    induction n with
    | zero => simpa using hi
    | succ n ih =>
      have h := hclosed (i-(n : Fin 12)) ih
      rw [hstep] at h
      simpa only [Nat.cast_add, Nat.cast_one] using h
  have hend : ∀ i j : Fin 12, i-(((i-j).val : Fin 12)) = j := by decide
  obtain ⟨j, hj⟩ := hmissing
  have h := hiter (i-j).val
  rw [hend] at h
  simp_all
private theorem normalized_interval (p : Fin 12 → Bool)
    (h0 : p 0 = true) (h11 : p 11 = false)
    (hlocal : ∀ i, p i = true → p (i+1) = true ∨ p (i+11) = true)
    (hgap : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
      p i = true → p (i+1) = false → p (i+(k.val : Fin 12)) = true → False) :
    ∃ l : Fin 7, 1 ≤ l.val ∧ ∀ i : Fin 12, p i = true ↔ i.val ≤ l.val := by
  have h10 : p 10 = false := by
    by_contra hn
    exact hgap 10 2 (by decide) (Bool.eq_true_of_not_eq_false hn) h11 h0
  have h9 : p 9 = false := by
    by_contra hn
    exact hgap 9 3 (by decide) (Bool.eq_true_of_not_eq_false hn) h10 h0
  have h8 : p 8 = false := by
    by_contra hn
    exact hgap 8 4 (by decide) (Bool.eq_true_of_not_eq_false hn) h9 h0
  have h7 : p 7 = false := by
    by_contra hn
    exact hgap 7 5 (by decide) (Bool.eq_true_of_not_eq_false hn) h8 h0
  have h1 : p 1 = true := by
    rcases hlocal 0 h0 with h | h
    · exact h
    · simp_all
  by_cases h2 : p 2 = true
  ·
    by_cases h3 : p 3 = true
    ·
      by_cases h4 : p 4 = true
      ·
        by_cases h5 : p 5 = true
        ·
          by_cases h6 : p 6 = true
          · refine ⟨6, by decide, ?_⟩
            intro i
            fin_cases i <;> simp_all
          · have h6f : p 6 = false := Bool.eq_false_of_not_eq_true h6
            refine ⟨5, by decide, ?_⟩
            intro i
            fin_cases i <;> simp_all
        · have h5f : p 5 = false := Bool.eq_false_of_not_eq_true h5
          have h6f : p 6 = false := by
            by_contra hn
            exact hgap 4 2 (by decide) h4 h5f (Bool.eq_true_of_not_eq_false hn)
          refine ⟨4, by decide, ?_⟩
          intro i
          fin_cases i <;> simp_all
      · have h4f : p 4 = false := Bool.eq_false_of_not_eq_true h4
        have h5f : p 5 = false := by
          by_contra hn
          exact hgap 3 2 (by decide) h3 h4f (Bool.eq_true_of_not_eq_false hn)
        have h6f : p 6 = false := by
          by_contra hn
          exact hgap 3 3 (by decide) h3 h4f (Bool.eq_true_of_not_eq_false hn)
        refine ⟨3, by decide, ?_⟩
        intro i
        fin_cases i <;> simp_all
    · have h3f : p 3 = false := Bool.eq_false_of_not_eq_true h3
      have h4f : p 4 = false := by
        by_contra hn
        exact hgap 2 2 (by decide) h2 h3f (Bool.eq_true_of_not_eq_false hn)
      have h5f : p 5 = false := by
        by_contra hn
        exact hgap 2 3 (by decide) h2 h3f (Bool.eq_true_of_not_eq_false hn)
      have h6f : p 6 = false := by
        by_contra hn
        exact hgap 2 4 (by decide) h2 h3f (Bool.eq_true_of_not_eq_false hn)
      refine ⟨2, by decide, ?_⟩
      intro i
      fin_cases i <;> simp_all
  · have h2f : p 2 = false := Bool.eq_false_of_not_eq_true h2
    have h3f : p 3 = false := by
      by_contra hn
      exact hgap 1 2 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
    have h4f : p 4 = false := by
      by_contra hn
      exact hgap 1 3 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
    have h5f : p 5 = false := by
      by_contra hn
      exact hgap 1 4 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
    have h6f : p 6 = false := by
      by_contra hn
      exact hgap 1 5 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
    refine ⟨1, by decide, ?_⟩
    intro i
    fin_cases i <;> simp_all
private theorem interval_of_no_short_gap (p : Fin 12 → Bool)
    (hlocal : ∀ i, p i = true → p (i+1) = true ∨ p (i+11) = true)
    (hsome : ∃ i, p i = true) (hmissing : ∃ i, p i = false)
    (hgap : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
      p i = true → p (i+1) = false → p (i+(k.val : Fin 12)) = true → False) :
    IntervalPattern p := by
  obtain ⟨s, hs, hprev⟩ := exists_boundary p hsome hmissing
  let q : Fin 12 → Bool := fun i => p (i+s)
  have hq0 : q 0 = true := by simpa [q] using hs
  have hq11 : q 11 = false := by simpa [q,add_comm] using hprev
  have hqlocal : ∀ i, q i = true → q (i+1) = true ∨ q (i+11) = true := by
    intro i hi
    simpa only [q,add_assoc,add_comm,add_left_comm] using hlocal (i+s) hi
  have hqgap : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
      q i = true → q (i+1) = false → q (i+(k.val : Fin 12)) = true → False := by
    intro i k hk hi hn he
    apply hgap (i+s) k hk hi
    · simpa only [q,add_assoc,add_comm,add_left_comm] using hn
    · simpa only [q,add_assoc,add_comm,add_left_comm] using he
  obtain ⟨l, hl, hpat⟩ := normalized_interval q hq0 hq11 hqlocal hqgap
  refine ⟨s,l,hl,?_⟩
  intro i
  simpa only [q,sub_add_cancel] using hpat (i-s)
private theorem forward_path : ∀ i : Fin 12, ∀ k : Fin 6,
    (forward i k.val).IsPath := by
  have h : ∀ i : Fin 12, ∀ k : Fin 6, (forward i k.val).support.Nodup := by decide
  exact fun i k => (Walk.isPath_def _).mpr (h i k)
private theorem forward_first : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
    (forward i k.val).getVert 1 = i+1 := by decide
theorem no_short_gap {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (C D : (cycleGraph 12).Copy G) (i : Fin 12) (k : Fin 6)
    (hk : 2 ≤ k.val) (hi : C i ∈ Set.range D)
    (hnext : C (i+1) ∉ Set.range D)
    (hend : C (i+(k.val : Fin 12)) ∈ Set.range D) : False := by
  classical
  let p := (forward i k.val).map C.toHom
  have hp : p.IsPath := (forward_path i k).map C.injective
  obtain ⟨q, hqLen, hqSupport⟩ := exists_short_walk D hi hend
  have hlen : p.length = k.val := by simp [p]
  have he : p = q.bypass := paths_eq_of_add_lt_girth hmin hp q.bypass_isPath (by
    have hb := q.length_bypass_le_length
    have hklt := k.isLt
    omega)
  have hv : p.getVert 1 ∈ Set.range D := by
    rw [he]
    exact hqSupport _ (q.support_bypass_subset_support (q.bypass.getVert_mem_support 1))
  have hf : p.getVert 1 = C (i+1) := by
    simp only [p, Walk.getVert_map, forward_first i k hk]
    rfl
  exact hnext (hf ▸ hv)
theorem intersection_interval {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (C D : (cycleGraph 12).Copy G) (hne : Set.range C ≠ Set.range D)
    (hmeet : ∃ i, C i ∈ Set.range D) :
    ∃ s : Fin 12, ∃ l : Fin 7, 1 ≤ l.val ∧ ∀ i : Fin 12,
      C i ∈ Set.range D ↔ (i-s).val ≤ l.val := by
  classical
  let p : Fin 12 → Bool := fun i => decide (C i ∈ Set.range D)
  have hlocal : ∀ i, p i = true → p (i+1) = true ∨ p (i+11) = true := by
    intro i hi
    simpa only [p, decide_eq_true_eq] using
      common_vertex_has_common_neighbor hdeg C D i (of_decide_eq_true hi)
  have hsome : ∃ i, p i = true := by
    obtain ⟨i, hi⟩ := hmeet
    exact ⟨i, by simpa only [p, decide_eq_true_eq] using hi⟩
  have hmissing : ∃ i, p i = false := by
    by_contra hn
    push Not at hn
    have hsub : Set.range C ⊆ Set.range D := by
      rintro _ ⟨i, rfl⟩
      have ht : p i = true := Bool.eq_true_of_not_eq_false (hn i)
      exact of_decide_eq_true ht
    apply hne
    apply Set.eq_of_subset_of_ncard_le hsub
    have hc : (Set.range C).ncard = 12 := by
      simpa using Set.ncard_range_of_injective C.injective
    have hd : (Set.range D).ncard = 12 := by
      simpa using Set.ncard_range_of_injective D.injective
    omega
  have hinterval : IntervalPattern p := interval_of_no_short_gap p hlocal hsome hmissing (by
    intro i k hk hi hn he
    exact no_short_gap hmin C D i k hk
      (of_decide_eq_true hi) (of_decide_eq_false hn) (of_decide_eq_true he))
  obtain ⟨s, l, hl, hpat⟩ := hinterval
  exact ⟨s, l, hl, fun i => by simpa only [p, decide_eq_true_eq] using hpat i⟩
end CubicDodecagonIntersection
namespace FourOverlapCycle16
open SimpleGraph Function
open Fin.NatCast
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
theorem cycle16_of_clean_four_overlap {V : Type*} {G : SimpleGraph V}
    (C D : (cycleGraph 12).Copy G)
    (heq : ∀ i : Fin 12, i.val ≤ 4 → C i = D i)
    (hcommon : ∀ i : Fin 12, C i ∈ Set.range D → i.val ≤ 4) :
    cycleGraph 16 ⊑ G := by
  have hDoutside : ∀ j : Fin 12, 4 < j.val → D j ∉ Set.range C := by
    intro j hj hmem
    obtain ⟨i, hi⟩ := hmem
    have hi4 := hcommon i ⟨j, hi.symm⟩
    have hij : i = j := D.injective ((heq i hi4).symm.trans hi)
    subst j
    omega
  let A : List (Fin 12) := [4,5,6,7,8,9,10,11,0]
  let B : List (Fin 12) := [11,10,9,8,7,6,5]
  let l : List V := A.map C ++ B.map D
  have hA : A.Nodup := by decide
  have hB : B.Nodup := by decide
  have hdis : List.Disjoint (A.map C) (B.map D) := by
    apply List.disjoint_left.mpr
    intro v hvA hvB
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hvA
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hvB
    exact hDoutside j (by
      have hb : ∀ j ∈ B, 4 < j.val := by decide
      exact hb j hj) ⟨i, he.symm⟩
  have hnodup : l.Nodup := List.nodup_append.mpr
    ⟨hA.map C.injective, hB.map D.injective, by
      intro a ha b hb he
      subst b
      exact List.disjoint_left.mp hdis ha hb⟩
  have hlen : l.length = 16 := by simp [l,A,B]
  have hpath : l.IsChain G.Adj := by
    dsimp only [l,A,B]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.isChain_cons_cons, List.IsChain.singleton, and_true]
    exact ⟨C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 4 5),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 5 6),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 6 7),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 7 8),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 8 9),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 9 10),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 10 11),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 11 0),
      by rw [heq 0 (by decide)]; exact D.toHom.map_rel' (by decide),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 11 10),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 10 9),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 9 8),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 8 7),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 7 6),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 6 5)⟩
  have hclose (h : l ≠ []) : G.Adj (l.getLast h) (l.head h) := by
    change G.Adj (D 5) (C 4)
    rw [heq 4 (by decide)]
    exact D.toHom.map_rel' (by decide)
  obtain ⟨E, _⟩ := cycle_of_circular_list G l (by omega) hnodup hpath hclose
  rw [hlen] at E
  exact ⟨E⟩
theorem not_clean_four_overlap {V : Type*} {G : SimpleGraph V}
    (h16 : ¬ cycleGraph 16 ⊑ G) (C D : (cycleGraph 12).Copy G)
    (heq : ∀ i : Fin 12, i.val ≤ 4 → C i = D i)
    (hcommon : ∀ i : Fin 12, C i ∈ Set.range D → i.val ≤ 4) : False :=
  h16 (cycle16_of_clean_four_overlap C D heq hcommon)
end FourOverlapCycle16
namespace DodecagonTheta
open SimpleGraph Function
open Fin.NatCast
lemma step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide
private def forward (s : Fin 12) : (d : Nat) → (cycleGraph 12).Walk s (s + (d : Fin 12))
  | 0 => Walk.nil.copy rfl (by simp)
  | d + 1 =>
    (forward s d).concat (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using step_adj (s + (d : Fin 12)))
@[simp] private lemma forward_length (s : Fin 12) (d : Nat) : (forward s d).length = d := by
  induction d with
  | zero => simp [forward]
  | succ d ih => simp [forward, ih]
private lemma arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
private lemma short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide
private lemma exists_short_base_walk (i j : Fin 12) :
    ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
  rcases short_direction i j with hf | hr
  · exact ⟨(forward i (j - i).val).copy rfl (arc_ends i j), by simpa using hf⟩
  · exact ⟨((forward j (i - j).val).copy rfl (arc_ends j i)).reverse, by simpa using hr⟩
private theorem exists_short_walk {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
    {x y : V} (hx : x ∈ Set.range c) (hy : y ∈ Set.range c) :
    ∃ p : G.Walk x y, p.length ≤ 6 ∧ ∀ v ∈ p.support, v ∈ Set.range c := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨p, hp⟩ := exists_short_base_walk i j
  refine ⟨p.map c.toHom, by simpa using hp, ?_⟩
  intro v hv
  simp only [Walk.support_map, List.mem_map] at hv
  obtain ⟨k, _, rfl⟩ := hv
  exact ⟨k, rfl⟩
private theorem cycle_through_edge_of_detour {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (p : G.Walk y x)
    (havoid : s(x,y) ∉ p.edges) :
    ∃ q : G.Walk x x, q.IsCycle ∧ q.length ≤ p.length + 1 ∧
      s(x,y) ∈ q.edges ∧ (∀ v ∈ q.support, v ∈ x :: p.support) := by
  classical
  let q : G.Walk x x := p.bypass.cons hxy
  have hq : q.IsCycle := (Walk.cons_isCycle_iff _ _).mpr
    ⟨p.bypass_isPath, fun he => havoid (p.edges_bypass_subset_edges he)⟩
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · change p.bypass.length + 1 ≤ p.length + 1
    exact Nat.add_le_add_right p.length_bypass_le_length 1
  · simp [q]
  · intro v hv
    simp only [q, Walk.support_cons, List.mem_cons] at hv ⊢
    rcases hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr (p.support_bypass_subset_support hv)
private theorem copy_adj_iff {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (c : (cycleGraph 12).Copy G) (i j : Fin 12) :
    G.Adj (c i) (c j) ↔ (cycleGraph 12).Adj i j := by
  constructor
  · intro hij
    by_contra hn
    obtain ⟨p, hpLen⟩ := exists_short_base_walk j i
    have havoid : s(c i,c j) ∉ (p.map c.toHom).edges := by
      intro he
      rw [Walk.edges_map] at he
      obtain ⟨e, he, hmap⟩ := List.mem_map.mp he
      have heq : e = s(i,j) := Sym2.map.injective c.injective hmap
      subst e
      exact hn (p.adj_of_mem_edges he)
    obtain ⟨q, hq, hqLen, _, _⟩ :=
      cycle_through_edge_of_detour hij (p.map c.toHom) havoid
    have hlo := hmin _ q hq
    simp only [Walk.length_map] at hqLen
    omega
  · exact c.toHom.map_rel'
def reindex (i : Fin 12) (flip : Bool) (j : Fin 12) : Fin 12 :=
  if flip then i - j else i + j
private lemma reindex_inj : ∀ i flip, Function.Injective (reindex i flip) := by decide
private lemma reindex_surj : ∀ i flip, Function.Surjective (reindex i flip) := by decide
private lemma reindex_adj : ∀ i flip j k,
    (cycleGraph 12).Adj j k → (cycleGraph 12).Adj (reindex i flip j) (reindex i flip k) := by decide
def reparam {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
    (i : Fin 12) (flip : Bool) : (cycleGraph 12).Copy G := {
  toHom := {
    toFun := fun j => c (reindex i flip j)
    map_rel' := fun {_ _} h => c.toHom.map_rel' (reindex_adj i flip _ _ h)
  }
  injective' := c.injective.comp (reindex_inj i flip)
}
lemma range_reparam {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
    (i : Fin 12) (flip : Bool) : Set.range (reparam c i flip) = Set.range c := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨reindex i flip j, rfl⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := reindex_surj i flip j
    exact ⟨k, congrArg c hk⟩
private theorem align_edge {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (D : (cycleGraph 12).Copy G) {x y : V}
    (hx : x ∈ Set.range D) (hy : y ∈ Set.range D) (hxy : G.Adj x y) :
    ∃ B : (cycleGraph 12).Copy G, B 0 = x ∧ B 1 = y ∧ Set.range B = Set.range D := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have hij : (cycleGraph 12).Adj i j := (copy_adj_iff hmin D i j).mp (by simpa [hi,hj] using hxy)
  have ha : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j = i+1 ∨ j = i+11 := by decide
  rcases ha i j hij with rfl | rfl
  · refine ⟨reparam D i false, ?_, ?_, range_reparam _ _ _⟩
    · simpa [reparam,reindex] using hi
    · simpa [reparam,reindex] using hj
  · refine ⟨reparam D i true, ?_, ?_, range_reparam _ _ _⟩
    · simpa [reparam,reindex] using hi
    · have he : ∀ i : Fin 12, i-1 = i+11 := by decide
      simpa [reparam,reindex,he] using hj
private theorem alignment_step {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (A B : (cycleGraph 12).Copy G) (i : Fin 12)
    (h0 : A i = B i) (h1 : A (i+1) = B (i+1))
    (h2 : A (i+2) ∈ Set.range B) : A (i+2) = B (i+2) := by
  obtain ⟨j, hj⟩ := h2
  have hadj : (cycleGraph 12).Adj (i+1) j := (copy_adj_iff hmin B _ _).mp (by
    rw [← h1,hj]
    exact A.toHom.map_rel' (by
      have he : ∀ i : Fin 12, (cycleGraph 12).Adj (i+1) (i+2) := by decide
      exact he i))
  have ha : ∀ i j : Fin 12, (cycleGraph 12).Adj (i+1) j → j=i ∨ j=i+2 := by decide
  rcases ha i j hadj with hji | hji
  · subst j
    have he := A.injective (h0.trans hj)
    have hn : ∀ i : Fin 12, i ≠ i+2 := by decide
    exact False.elim (hn i he)
  · simpa only [hji] using hj.symm
theorem align_interval {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (C D : (cycleGraph 12).Copy G) (s : Fin 12) (l : Fin 7) (hl : 1 ≤ l.val)
    (hpat : ∀ i : Fin 12, C i ∈ Set.range D ↔ (i-s).val ≤ l.val) :
    ∃ A B : (cycleGraph 12).Copy G,
      Set.range A = Set.range C ∧ Set.range B = Set.range D ∧
      (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l.val) ∧
      (∀ i : Fin 12, i.val ≤ l.val → A i = B i) := by
  let A := reparam C s false
  have hAR : Set.range A = Set.range C := range_reparam C s false
  have hmem : ∀ i : Fin 12, A i ∈ Set.range D ↔ i.val ≤ l.val := by
    intro i
    change C (s+i) ∈ Set.range D ↔ i.val ≤ l.val
    rw [hpat]
    have he : s+i-s = i := by abel
    rw [he]
  obtain ⟨B,hB0,hB1,hBR⟩ := align_edge hmin D ((hmem 0).mpr (by omega))
    ((hmem 1).mpr (by simpa using hl)) (A.toHom.map_rel' (by decide))
  have hm : ∀ i : Fin 12, i.val ≤ l.val → A i ∈ Set.range B := by
    intro i hi
    rw [hBR]
    exact (hmem i).mpr hi
  have h0 : A 0 = B 0 := hB0.symm
  have h1 : A 1 = B 1 := hB1.symm
  have h2 (h : 2 ≤ l.val) : A 2 = B 2 :=
    alignment_step hmin A B 0 h0 h1 (hm 2 (by simpa using h))
  have h3 (h : 3 ≤ l.val) : A 3 = B 3 :=
    alignment_step hmin A B 1 h1 (h2 (by omega)) (hm 3 (by simpa using h))
  have h4 (h : 4 ≤ l.val) : A 4 = B 4 :=
    alignment_step hmin A B 2 (h2 (by omega)) (h3 (by omega)) (hm 4 (by simpa using h))
  have h5 (h : 5 ≤ l.val) : A 5 = B 5 :=
    alignment_step hmin A B 3 (h3 (by omega)) (h4 (by omega)) (hm 5 (by simpa using h))
  have h6 (h : 6 ≤ l.val) : A 6 = B 6 :=
    alignment_step hmin A B 4 (h4 (by omega)) (h5 (by omega)) (hm 6 (by simpa using h))
  refine ⟨A,B,hAR,hBR,?_,?_⟩
  · intro i
    rw [hBR]
    exact hmem i
  · intro i hi
    fin_cases i
    · exact h0
    · exact h1
    · exact h2 hi
    · exact h3 hi
    · exact h4 hi
    · exact h5 hi
    · exact h6 hi
    · change 7 ≤ l.val at hi
      have hlt := l.isLt
      omega
    · change 8 ≤ l.val at hi
      have hlt := l.isLt
      omega
    · change 9 ≤ l.val at hi
      have hlt := l.isLt
      omega
    · change 10 ≤ l.val at hi
      have hlt := l.isLt
      omega
    · change 11 ≤ l.val at hi
      have hlt := l.isLt
      omega
def CleanTheta {V : Type*} (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∃ A B : (cycleGraph 12).Copy G,
    (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
    (∀ i : Fin 12, i.val ≤ l → A i = B i)
end DodecagonTheta
namespace ThetaSixNoFourth
open SimpleGraph Function
open Fin.NatCast
private lemma step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide
private def forward (s : Fin 12) : (d : Nat) → (cycleGraph 12).Walk s (s + (d : Fin 12))
  | 0 => Walk.nil.copy rfl (by simp)
  | d + 1 =>
    (forward s d).concat (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using step_adj (s + (d : Fin 12)))
@[simp] private lemma forward_length (s : Fin 12) (d : Nat) : (forward s d).length = d := by
  induction d with
  | zero => simp [forward]
  | succ d ih => simp [forward, ih]
private lemma arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
private lemma short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide
private lemma exists_short_base_walk (i j : Fin 12) :
    ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
  rcases short_direction i j with hf | hr
  · exact ⟨(forward i (j - i).val).copy rfl (arc_ends i j), by simpa using hf⟩
  · exact ⟨((forward j (i - j).val).copy rfl (arc_ends j i)).reverse, by simpa using hr⟩
private theorem cycle_through_edge_of_detour {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (p : G.Walk y x)
    (havoid : s(x,y) ∉ p.edges) :
    ∃ q : G.Walk x x, q.IsCycle ∧ q.length ≤ p.length + 1 ∧
      s(x,y) ∈ q.edges ∧ (∀ v ∈ q.support, v ∈ x :: p.support) := by
  classical
  let q : G.Walk x x := p.bypass.cons hxy
  have hq : q.IsCycle := (Walk.cons_isCycle_iff _ _).mpr
    ⟨p.bypass_isPath, fun he => havoid (p.edges_bypass_subset_edges he)⟩
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · change p.bypass.length + 1 ≤ p.length + 1
    exact Nat.add_le_add_right p.length_bypass_le_length 1
  · simp [q]
  · intro v hv
    simp only [q, Walk.support_cons, List.mem_cons] at hv ⊢
    rcases hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr (p.support_bypass_subset_support hv)
theorem copy_adj_iff {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (c : (cycleGraph 12).Copy G) (i j : Fin 12) :
    G.Adj (c i) (c j) ↔ (cycleGraph 12).Adj i j := by
  constructor
  · intro hij
    by_contra hn
    obtain ⟨p, hpLen⟩ := exists_short_base_walk j i
    have havoid : s(c i,c j) ∉ (p.map c.toHom).edges := by
      intro he
      rw [Walk.edges_map] at he
      obtain ⟨e, he, hmap⟩ := List.mem_map.mp he
      have heq : e = s(i,j) := Sym2.map.injective c.injective hmap
      subst e
      exact hn (p.adj_of_mem_edges he)
    obtain ⟨q, hq, hqLen, _, _⟩ :=
      cycle_through_edge_of_detour hij (p.map c.toHom) havoid
    have hlo := hmin _ q hq
    simp only [Walk.length_map] at hqLen
    omega
  · exact c.toHom.map_rel'
end ThetaSixNoFourth
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
def overlapLength (k : Fin 3) : ℕ := ![1,2,6] k
abbrev OverlapPattern := Option (Fin 12 × Fin 12 × Bool × Fin 3)
def OverlapRel (p : OverlapPattern) (i j : Fin 12) : Prop :=
  match p with
  | none => False
  | some (t,s,flip,k) =>
      (i-t).val ≤ overlapLength k ∧ j = DodecagonTheta.reindex s flip (i-t)
instance (p : OverlapPattern) (i j : Fin 12) : Decidable (OverlapRel p i j) := by
  unfold OverlapRel
  split <;> infer_instance
theorem overlapPattern_card : Fintype.card OverlapPattern = 865 := by
  simp [OverlapPattern]
private theorem alignment_step {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (A B : (cycleGraph 12).Copy G) (i : Fin 12)
    (h0 : A i = B i) (h1 : A (i+1) = B (i+1))
    (h2 : A (i+2) ∈ Set.range B) : A (i+2) = B (i+2) := by
  obtain ⟨j,hj⟩ := h2
  have hadj : (cycleGraph 12).Adj (i+1) j :=
    (ThetaSixNoFourth.copy_adj_iff hmin B _ _).mp (by
      rw [← h1,hj]
      exact A.toHom.map_rel' (by
        have he : ∀ i : Fin 12, (cycleGraph 12).Adj (i+1) (i+2) := by decide
        exact he i))
  have ha : ∀ i j : Fin 12, (cycleGraph 12).Adj (i+1) j → j=i ∨ j=i+2 := by decide
  rcases ha i j hadj with hji | hji
  · subst j
    have he := A.injective (h0.trans hj)
    have hn : ∀ i : Fin 12, i ≠ i+2 := by decide
    exact False.elim (hn i he)
  · simpa only [hji] using hj.symm
private theorem alignment_prefix {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (A B : (cycleGraph 12).Copy G) (l : Fin 7)
    (h0 : A 0=B 0) (h1 : A 1=B 1)
    (hm : ∀ i : Fin 12, i.val≤l.val → A i∈Set.range B) :
    ∀ i : Fin 12, i.val≤l.val → A i=B i := by
  have h2 (h : 2≤l.val) : A 2=B 2 :=
    alignment_step hmin A B 0 h0 h1 (hm 2 (by simpa using h))
  have h3 (h : 3≤l.val) : A 3=B 3 :=
    alignment_step hmin A B 1 h1 (h2 (by omega)) (hm 3 (by simpa using h))
  have h4 (h : 4≤l.val) : A 4=B 4 :=
    alignment_step hmin A B 2 (h2 (by omega)) (h3 (by omega)) (hm 4 (by simpa using h))
  have h5 (h : 5≤l.val) : A 5=B 5 :=
    alignment_step hmin A B 3 (h3 (by omega)) (h4 (by omega)) (hm 5 (by simpa using h))
  have h6 (h : 6≤l.val) : A 6=B 6 :=
    alignment_step hmin A B 4 (h4 (by omega)) (h5 (by omega)) (hm 6 (by simpa using h))
  intro i hi
  fin_cases i
  · exact h0
  · exact h1
  · exact h2 hi
  · exact h3 hi
  · exact h4 hi
  · exact h5 hi
  · exact h6 hi
  · change (7 : ℕ)≤l.val at hi
    have hlt := l.isLt
    omega
  · change (8 : ℕ)≤l.val at hi
    have hlt := l.isLt
    omega
  · change (9 : ℕ)≤l.val at hi
    have hlt := l.isLt
    omega
  · change (10 : ℕ)≤l.val at hi
    have hlt := l.isLt
    omega
  · change (11 : ℕ)≤l.val at hi
    have hlt := l.isLt
    omega
private theorem align_membership_interval {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (E A : (cycleGraph 12).Copy G) (t : Fin 12) (l : Fin 7) (hl : 1≤l.val)
    (hpat : ∀ i : Fin 12, E i∈Set.range A ↔ (i-t).val≤l.val) :
    ∃ s : Fin 12, ∃ flip : Bool, ∀ i : Fin 12, i.val≤l.val →
      E (t+i) = A (DodecagonTheta.reindex s flip i) := by
  have hzero : E t∈Set.range A := (hpat t).mpr (by simp)
  have hone : E (t+1)∈Set.range A := (hpat (t+1)).mpr (by simpa using hl)
  obtain ⟨s,hs⟩ := hzero
  obtain ⟨j,hj⟩ := hone
  have hadj : (cycleGraph 12).Adj s j :=
    (ThetaSixNoFourth.copy_adj_iff hmin A s j).mp (by
      rw [hs,hj]
      exact E.toHom.map_rel' (DodecagonTheta.step_adj t))
  have hchoose : ∀ s j : Fin 12, (cycleGraph 12).Adj s j → ∃ flip : Bool,
      DodecagonTheta.reindex s flip 0=s ∧ DodecagonTheta.reindex s flip 1=j := by decide
  obtain ⟨flip,hb0,hb1⟩ := hchoose s j hadj
  let F := DodecagonTheta.reparam E t false
  let B := DodecagonTheta.reparam A s flip
  have h0 : F 0=B 0 := by
    change E (t+0)=A (DodecagonTheta.reindex s flip 0)
    rw [add_zero,hb0,hs]
  have h1 : F 1=B 1 := by
    change E (t+1)=A (DodecagonTheta.reindex s flip 1)
    rw [hb1,hj]
  have hm : ∀ i : Fin 12, i.val≤l.val → F i∈Set.range B := by
    intro i hi
    rw [show Set.range B=Set.range A from DodecagonTheta.range_reparam A s flip]
    change E (t+i)∈Set.range A
    apply (hpat (t+i)).mpr
    simpa using hi
  refine ⟨s,flip,?_⟩
  exact alignment_prefix hmin F B l h0 h1 hm
theorem oriented_overlap_exists {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hn3 : ¬ DodecagonTheta.CleanTheta G 3)
    (hn5 : ¬ DodecagonTheta.CleanTheta G 5)
    (E A : (cycleGraph 12).Copy G) (hne : Set.range E≠Set.range A) :
    ∃ p : OverlapPattern, ∀ i j : Fin 12, E i=A j ↔ OverlapRel p i j := by
  classical
  by_cases hmeet : ∃ i, E i∈Set.range A
  · obtain ⟨t,l,hl,hpat⟩ :=
      CubicDodecagonIntersection.intersection_interval hdeg hmin E A hne hmeet
    have hnot (n : ℕ) (hn : ¬ DodecagonTheta.CleanTheta G n) : l.val≠n := by
      intro he
      obtain ⟨C,D,_,_,hmem,heq⟩ := DodecagonTheta.align_interval hmin E A t l hl hpat
      apply hn
      exact ⟨C,D,by simpa only [he] using hmem,by simpa only [he] using heq⟩
    have hfour : l.val≠4 := by
      intro h4
      obtain ⟨C,D,_,_,hmem,heq⟩ := DodecagonTheta.align_interval hmin E A t l hl hpat
      apply h16
      exact FourOverlapCycle16.cycle16_of_clean_four_overlap C D
        (fun i hi => heq i (by omega)) (fun i hi => by have h := (hmem i).mp hi; omega)
    have htypes : ∀ l : Fin 7, 1≤l.val → l.val≠3 → l.val≠4 → l.val≠5 →
        ∃ k : Fin 3, overlapLength k=l.val := by decide
    obtain ⟨k,hk⟩ := htypes l hl (hnot 3 hn3) hfour (hnot 5 hn5)
    obtain ⟨s,flip,halign⟩ := align_membership_interval hmin E A t l hl hpat
    refine ⟨some (t,s,flip,k),?_⟩
    intro i j
    change E i=A j ↔ (i-t).val≤overlapLength k ∧
      j=DodecagonTheta.reindex s flip (i-t)
    have hcancel : t+(i-t)=i := by abel
    constructor
    · intro he
      have hi := (hpat i).mp ⟨j,he.symm⟩
      refine ⟨by simpa only [hk] using hi,?_⟩
      have ha := halign (i-t) hi
      rw [hcancel] at ha
      exact A.injective (he.symm.trans ha)
    · rintro ⟨hi,rfl⟩
      have ha := halign (i-t) (by simpa only [hk] using hi)
      simpa only [hcancel] using ha
  · refine ⟨none,?_⟩
    intro i j
    change E i=A j ↔ False
    constructor
    · intro he; exact hmeet ⟨i,j,he.symm⟩
    · exact False.elim
theorem exactContacts_overlapPattern {U V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hn3 : ¬ DodecagonTheta.CleanTheta G 3)
    (hn5 : ¬ DodecagonTheta.CleanTheta G 5)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (A : (cycleGraph 12).Copy H)
    (hne : Set.range E≠Set.range (f.comp A)) :
    ∃ p : OverlapPattern, ∀ i j, contact i=some (A j) ↔ OverlapRel p i j := by
  obtain ⟨p,hp⟩ := oriented_overlap_exists hdeg hmin h16 hn3 hn5 E (f.comp A) hne
  refine ⟨p,?_⟩
  intro i j
  exact (hc i (A j)).trans (hp i j)
end FullTurnCertificate
namespace FullTurnCertificate
open Function SimpleGraph
open Fin.NatCast
section Partial
variable {U : Type*} [DecidableEq U]
def Recorded (S : Finset U) (m : Fin 12 → Option U) : Prop :=
  ∀ i u, m i=some u → u∈S
def Fits (contact : Fin 12 → Option U) (S : Finset U) (m : Fin 12 → Option U) : Prop :=
  Recorded S m ∧ ∀ i u, u∈S → (contact i=some u ↔ m i=some u)
def CompatibleAt (S : Finset U) (m : Fin 12 → Option U)
    (T : Finset U) (n : Fin 12 → Option U) (i : Fin 12) : Prop :=
    (match m i,n i with | some u,some v => u=v | _,_ => True) ∧
    (match m i with | some u => u∈T → n i=some u | none => True) ∧
    (match n i with | some u => u∈S → m i=some u | none => True)
def Compatible (S : Finset U) (m : Fin 12 → Option U)
    (T : Finset U) (n : Fin 12 → Option U) : Prop :=
  ∀ i, CompatibleAt S m T n i
instance [Fintype U] (S : Finset U) (m : Fin 12 → Option U) : Decidable (Recorded S m) := by
  unfold Recorded
  infer_instance
instance [Fintype U] (contact : Fin 12 → Option U) (S : Finset U)
    (m : Fin 12 → Option U) : Decidable (Fits contact S m) := by
  unfold Fits
  infer_instance
instance (S : Finset U) (m : Fin 12 → Option U)
    (T : Finset U) (n : Fin 12 → Option U) (i : Fin 12) : Decidable (CompatibleAt S m T n i) := by
  unfold CompatibleAt
  cases m i <;> cases n i <;> infer_instance
instance (S : Finset U) (m : Fin 12 → Option U)
    (T : Finset U) (n : Fin 12 → Option U) : Decidable (Compatible S m T n) := by
  unfold Compatible
  infer_instance
omit [DecidableEq U] in
theorem Fits.forced {contact : Fin 12 → Option U} {S : Finset U}
    {m : Fin 12 → Option U} (h : Fits contact S m) {i : Fin 12} {u : U}
    (hm : m i=some u) : contact i=some u :=
  (h.2 i u (h.1 i u hm)).mpr hm
omit [DecidableEq U] in
theorem compatible_of_fits {contact : Fin 12 → Option U} {S T : Finset U}
    {m n : Fin 12 → Option U} (hm : Fits contact S m) (hn : Fits contact T n) :
    Compatible S m T n := by
  intro i
  refine ⟨?_,?_,?_⟩
  · cases hi : m i with
    | none => trivial
    | some u =>
      cases hj : n i with
      | none => trivial
      | some v => exact Option.some.inj ((hm.forced hi).symm.trans (hn.forced hj))
  · cases hi : m i with
    | none => trivial
    | some u =>
      intro hu
      exact (hn.2 i u hu).mp (hm.forced hi)
  · cases hi : n i with
    | none => trivial
    | some u =>
      intro hu
      exact (hm.2 i u hu).mp (hn.forced hi)
def mergeAssignment (m n : Fin 12 → Option U) (i : Fin 12) : Option U :=
  match m i with
  | none => n i
  | some u => some u
theorem merge_fits {contact : Fin 12 → Option U} {S T : Finset U}
    {m n : Fin 12 → Option U} (hm : Fits contact S m) (hn : Fits contact T n) :
    Fits contact (S∪T) (mergeAssignment m n) := by
  constructor
  · intro i u hu
    cases hi : m i with
    | none =>
      have hn' : n i=some u := by simpa [mergeAssignment,hi] using hu
      exact Finset.mem_union.mpr (Or.inr (hn.1 i u hn'))
    | some v =>
      have he : v=u := by simpa [mergeAssignment,hi] using hu
      subst u
      exact Finset.mem_union.mpr (Or.inl (hm.1 i v hi))
  · intro i u hu
    constructor
    · intro hc
      by_cases hs : u∈S
      · have hi := (hm.2 i u hs).mp hc
        simp [mergeAssignment,hi]
      · have ht : u∈T := (Finset.mem_union.mp hu).resolve_left hs
        have hni := (hn.2 i u ht).mp hc
        cases hi : m i with
        | none => simp [mergeAssignment,hi,hni]
        | some v =>
          have hv : v=u := Option.some.inj ((hm.forced hi).symm.trans hc)
          subst v
          simp [mergeAssignment,hi]
    · intro hmerge
      cases hi : m i with
      | none =>
        have hni : n i=some u := by simpa [mergeAssignment,hi] using hmerge
        exact hn.forced hni
      | some v =>
        have hv : v=u := by simpa [mergeAssignment,hi] using hmerge
        subst v
        exact hm.forced hi
omit [DecidableEq U] in
theorem fits_univ_eq [Fintype U] {contact m : Fin 12 → Option U}
    (hm : Fits contact Finset.univ m) : contact=m := by
  funext i
  cases hc : contact i with
  | none =>
    cases hi : m i with
    | none => rfl
    | some u =>
      have hs := hm.forced hi
      rw [hc] at hs
      cases hs
  | some u =>
    have hs := (hm.2 i u (Finset.mem_univ u)).mp hc
    exact hs.symm
def OldInjective (contact : Fin 12 → Option U) : Prop :=
  ∀ i j u, contact i=some u → contact j=some u → i=j
omit [DecidableEq U] in
theorem exactContacts_oldInjective {V : Type*} {f : U → V} {E : Fin 12 → V}
    {contact : Fin 12 → Option U} (hE : Injective E) (hc : ExactContacts f E contact) :
    OldInjective contact := by
  intro i j u hi hj
  apply hE
  exact ((hc i u).mp hi).trans ((hc j u).mp hj).symm
def assignmentSupport [Fintype U] (m : Fin 12 → Option U) : Finset U :=
  Finset.univ.filter (fun u => ∃ i, m i=some u)
theorem fits_of_extends [Fintype U] {contact m : Fin 12 → Option U}
    (hinj : OldInjective contact)
    (hext : ∀ i u, m i=some u → contact i=some u) :
    Fits contact (assignmentSupport m) m := by
  constructor
  · intro i u hi
    simp only [assignmentSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i,hi⟩
  · intro i u hu
    simp only [assignmentSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    constructor
    · intro hi
      obtain ⟨j,hj⟩ := hu
      have hij := hinj i j u hi (hext j u hj)
      simpa only [hij] using hj
    · exact hext i u
end Partial
section Intervals
variable {U : Type*} [DecidableEq U]
def patternAssignment (A : Fin 12 → U) (p : OverlapPattern) (i : Fin 12) : Option U :=
  match p with
  | none => none
  | some (t,s,flip,k) =>
      if (i-t).val≤overlapLength k then
        some (A (DodecagonTheta.reindex s flip (i-t))) else none
def cycleSupport (A : Fin 12 → U) : Finset U := Finset.univ.image A
omit [DecidableEq U] in
theorem patternAssignment_eq_some_iff {A : Fin 12 → U} (hA : Injective A)
    (p : OverlapPattern) (i j : Fin 12) :
    patternAssignment A p i=some (A j) ↔ OverlapRel p i j := by
  cases p with
  | none => simp [patternAssignment,OverlapRel]
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    by_cases hi : (i-t).val≤overlapLength k
    · simp [patternAssignment,OverlapRel,hi,hA.eq_iff,eq_comm]
    · simp [patternAssignment,OverlapRel,hi]
theorem patternAssignment_recorded (A : Fin 12 → U) (p : OverlapPattern) :
    Recorded (cycleSupport A) (patternAssignment A p) := by
  intro i u hu
  cases p with
  | none => simp [patternAssignment] at hu
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    by_cases hi : (i-t).val≤overlapLength k
    · have he : A (DodecagonTheta.reindex s flip (i-t))=u := by
        simpa [patternAssignment,hi] using hu
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,he⟩
    · simp [patternAssignment,hi] at hu
theorem fits_of_overlapPattern {contact : Fin 12 → Option U} {A : Fin 12 → U}
    (hA : Injective A) (p : OverlapPattern)
    (hp : ∀ i j, contact i=some (A j) ↔ OverlapRel p i j) :
    Fits contact (cycleSupport A) (patternAssignment A p) := by
  refine ⟨patternAssignment_recorded A p,?_⟩
  intro i u hu
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
  exact (hp i j).trans (patternAssignment_eq_some_iff hA p i j).symm
end Intervals
end FullTurnCertificate
namespace FullTurnCertificate
open Fin.NatCast
def rootedOverlapPatterns (i j : Fin 12) : List OverlapPattern :=
  (List.finRange 3).flatMap (fun k =>
    [false,true].flatMap (fun flip =>
      ((List.finRange 7).filter (fun d => decide (d.val≤overlapLength k))).map
        (fun d => some (i-(d.val : Fin 12),
          (if flip then j+(d.val : Fin 12) else j-(d.val : Fin 12)),flip,k))))
theorem mem_rootedOverlapPatterns {p : OverlapPattern} {i j : Fin 12}
    (h : OverlapRel p i j) : p∈rootedOverlapPatterns i j := by
  cases p with
  | none => exact False.elim h
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    change (i-t).val≤overlapLength k ∧ j=DodecagonTheta.reindex s flip (i-t) at h
    have hk : ∀ k : Fin 3, overlapLength k≤6 := by decide
    let d : Fin 7 := ⟨(i-t).val,by have := hk k; omega⟩
    have hd : d.val≤overlapLength k := h.1
    have hcast : (d.val : Fin 12)=i-t := by simp [d]
    have ht : i-(d.val : Fin 12)=t := by rw [hcast]; abel
    have hs : (if flip then j+(d.val : Fin 12) else j-(d.val : Fin 12))=s := by
      rw [hcast]
      have hj := h.2
      cases flip
      · change j=s+(i-t) at hj
        change j-(i-t)=s
        rw [hj]
        abel
      · change j=s-(i-t) at hj
        change j+(i-t)=s
        rw [hj]
        abel
    unfold rootedOverlapPatterns
    apply List.mem_flatMap.mpr
    refine ⟨k,by simp,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨flip,by cases flip <;> simp,?_⟩
    apply List.mem_map.mpr
    refine ⟨d,?_,?_⟩
    · simp [hd]
    · rw [ht,hs]
theorem rootedOverlapPatterns_length (i j : Fin 12) :
    (rootedOverlapPatterns i j).length=24 := by
  decide +revert
def anchoredOverlapPatterns {U : Type*} [DecidableEq U]
    (fallback : List OverlapPattern) (A : Fin 12 → U)
    (m : Fin 12 → Option U) (anchor : Option (Fin 12 × Fin 12)) : List OverlapPattern :=
  match anchor with
  | none => fallback
  | some (i,j) => if m i=some (A j) then rootedOverlapPatterns i j else fallback
theorem mem_anchoredOverlapPatterns {U : Type*} [DecidableEq U]
    {contact : Fin 12 → Option U} {S : Finset U} {m : Fin 12 → Option U}
    (hm : Fits contact S m) (A : Fin 12 → U) (p : OverlapPattern)
    (hp : ∀ i j, contact i=some (A j) ↔ OverlapRel p i j)
    (fallback : List OverlapPattern) (hfull : p∈fallback)
    (anchor : Option (Fin 12 × Fin 12)) :
    p∈anchoredOverlapPatterns fallback A m anchor := by
  cases anchor with
  | none => exact hfull
  | some ij =>
    rcases ij with ⟨i,j⟩
    by_cases ha : m i=some (A j)
    · simp only [anchoredOverlapPatterns,if_pos ha]
      apply mem_rootedOverlapPatterns
      apply (hp i j).mp
      exact (hm.2 i (A j) (hm.1 i (A j) ha)).mpr ha
    · simpa only [anchoredOverlapPatterns,if_neg ha] using hfull
end FullTurnCertificate
namespace FullTurnCertificate
open Function
section Enumeration
variable {U : Type*} [Fintype U] [DecidableEq U]
abbrev PartialState (U : Type*) := Finset U × (Fin 12 → Option U)
def allOverlapPatterns : List OverlapPattern := none ::
  (List.finRange 12).flatMap (fun t =>
    (List.finRange 12).flatMap (fun s =>
      [false,true].flatMap (fun flip =>
        (List.finRange 3).map (fun k => some (t,s,flip,k)))))
theorem mem_allOverlapPatterns (p : OverlapPattern) : p∈allOverlapPatterns := by
  cases p with
  | none => exact List.mem_cons_self
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨t,by simp,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨s,by simp,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨flip,by cases flip <;> simp,?_⟩
    exact List.mem_map.mpr ⟨k,by simp,rfl⟩
def findPatternAnchor (A : Fin 12 → U) (m : Fin 12 → Option U) :
    Option (Fin 12 × Fin 12) :=
  ((List.finRange 12).flatMap (fun i => (List.finRange 12).map (fun j => (i,j)))).find?
    (fun ij => decide (m ij.1=some (A ij.2)))
def candidatePatterns (A : Fin 12 → U) (m : Fin 12 → Option U) : List OverlapPattern :=
  anchoredOverlapPatterns allOverlapPatterns A m (findPatternAnchor A m)
def supportAfter (S : Finset U) : List (Fin 12 → U) → Finset U
  | [] => S
  | A::rest => supportAfter (S∪cycleSupport A) rest
def enumerateStates (prune : PartialState U → Bool) (S : Finset U)
    (m : Fin 12 → Option U) : List (Fin 12 → U) → List (PartialState U)
  | [] => if prune (S,m) then [(S,m)] else []
  | A::rest => (candidatePatterns A m).flatMap (fun p =>
      let n := patternAssignment A p
      if Compatible S m (cycleSupport A) n then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m n
        if prune (nextS,nextM) then enumerateStates prune nextS nextM rest else []
      else [])
omit [Fintype U] in
theorem enumerateStates_complete (contact : Fin 12 → Option U)
    (prune : PartialState U → Bool)
    (hprune : ∀ S m, Fits contact S m → prune (S,m)=true)
    (faces : List (Fin 12 → U))
    (hinj : ∀ A∈faces, Injective A)
    (hpatterns : ∀ A∈faces, ∃ p : OverlapPattern, ∀ i j,
      contact i=some (A j) ↔ OverlapRel p i j)
    (S : Finset U) (m : Fin 12 → Option U) (hm : Fits contact S m) :
    ∃ result : Fin 12 → Option U,
      (supportAfter S faces,result)∈enumerateStates prune S m faces ∧
      Fits contact (supportAfter S faces) result := by
  induction faces generalizing S m with
  | nil =>
    refine ⟨m,?_,hm⟩
    simp only [supportAfter,enumerateStates,hprune S m hm,↓reduceIte,
      List.mem_singleton]
  | cons A rest ih =>
    obtain ⟨p,hp⟩ := hpatterns A List.mem_cons_self
    have hA : Injective A := hinj A List.mem_cons_self
    have hn := fits_of_overlapPattern hA p hp
    have hcompat := compatible_of_fits hm hn
    have hnext := merge_fits hm hn
    obtain ⟨result,hmem,hfits⟩ := ih
      (fun B hB => hinj B (List.mem_cons_of_mem A hB))
      (fun B hB => hpatterns B (List.mem_cons_of_mem A hB))
      (S∪cycleSupport A) (mergeAssignment m (patternAssignment A p)) hnext
    refine ⟨result,?_,hfits⟩
    rw [enumerateStates]
    apply List.mem_flatMap.mpr
    refine ⟨p,mem_anchoredOverlapPatterns hm A p hp allOverlapPatterns
      (mem_allOverlapPatterns p) (findPatternAnchor A m),?_⟩
    change (supportAfter S (A::rest),result)∈
      (if Compatible S m (cycleSupport A) (patternAssignment A p) then
        if prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p)) then
          enumerateStates prune (S∪cycleSupport A) (mergeAssignment m (patternAssignment A p)) rest
        else []
      else [])
    rw [if_pos hcompat]
    simp only [hprune _ _ hnext,↓reduceIte]
    exact hmem
theorem enumerateContacts_complete (contact : Fin 12 → Option U)
    (prune : PartialState U → Bool)
    (hprune : ∀ S m, Fits contact S m → prune (S,m)=true)
    (faces : List (Fin 12 → U))
    (hinj : ∀ A∈faces, Injective A)
    (hpatterns : ∀ A∈faces, ∃ p : OverlapPattern, ∀ i j,
      contact i=some (A j) ↔ OverlapRel p i j)
    (S : Finset U) (m : Fin 12 → Option U) (hm : Fits contact S m)
    (hcover : supportAfter S faces=Finset.univ) :
    (Finset.univ,contact)∈enumerateStates prune S m faces := by
  obtain ⟨result,hmem,hfits⟩ :=
    enumerateStates_complete contact prune hprune faces hinj hpatterns S m hm
  rw [hcover] at hmem hfits
  have heq : contact=result := fits_univ_eq hfits
  rwa [←heq] at hmem
theorem unpruned_enumeration_complete (contact : Fin 12 → Option U)
    (faces : List (Fin 12 → U))
    (hinj : ∀ A∈faces, Injective A)
    (hpatterns : ∀ A∈faces, ∃ p : OverlapPattern, ∀ i j,
      contact i=some (A j) ↔ OverlapRel p i j)
    (S : Finset U) (m : Fin 12 → Option U) (hm : Fits contact S m)
    (hcover : supportAfter S faces=Finset.univ) :
    (Finset.univ,contact)∈enumerateStates (fun _ => true) S m faces :=
  enumerateContacts_complete contact (fun _ => true) (fun _ _ _ => rfl)
    faces hinj hpatterns S m hm hcover
end Enumeration
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
def vertexLabel {n : ℕ} {contact : Fin 12 → Option (Fin n)} :
    ExtensionVertex contact → ℕ
  | .inl u => u.val
  | .inr i => n+i.val.val
theorem vertexLabel_injective {n : ℕ} {contact : Fin 12 → Option (Fin n)} :
    Injective (@vertexLabel n contact) := by
  intro a b hab
  cases a with
  | inl u =>
    cases b with
    | inl v => exact congrArg Sum.inl (Fin.ext hab)
    | inr i =>
      change u.val=n+i.val.val at hab
      have hu := u.isLt
      omega
  | inr i =>
    cases b with
    | inl u =>
      change n+i.val.val=u.val at hab
      have hu := u.isLt
      omega
    | inr j =>
      change n+i.val.val=n+j.val.val at hab
      exact congrArg Sum.inr (Subtype.ext (Fin.ext (by omega)))
noncomputable def natRealization {n : ℕ} {V : Type*}
    (contact : Fin 12 → Option (Fin n)) (f : Fin n → V) (E : Fin 12 → V) (z : ℕ) : V :=
  if h : z∈Set.range (@vertexLabel n contact) then
    realize f E (Classical.choose h) else E 0
theorem natRealization_label {n : ℕ} {V : Type*}
    {contact : Fin 12 → Option (Fin n)} (f : Fin n → V) (E : Fin 12 → V)
    (a : ExtensionVertex contact) :
    natRealization contact f E (vertexLabel a)=realize f E a := by
  classical
  have h : vertexLabel a∈Set.range (@vertexLabel n contact) := ⟨a,rfl⟩
  have ha : Classical.choose h=a := vertexLabel_injective (Classical.choose_spec h)
  simp only [natRealization,dif_pos h,ha]
theorem natRealization_injOn {n : ℕ} {V : Type*}
    {contact : Fin 12 → Option (Fin n)} {f : Fin n → V} {E : Fin 12 → V}
    (hf : Injective f) (hE : Injective E) (hc : ExactContacts f E contact) :
    Set.InjOn (natRealization contact f E) (Set.range (@vertexLabel n contact)) := by
  rintro x ⟨a,rfl⟩ y ⟨b,rfl⟩ hab
  rw [natRealization_label,natRealization_label] at hab
  exact congrArg vertexLabel (realize_injective hf hE hc hab)
def cycleLabel {n : ℕ} (contact : Fin 12 → Option (Fin n)) (i : Fin 12) : ℕ :=
  match contact i with
  | none => n+i.val
  | some u => u.val
theorem vertexLabel_encode {n : ℕ} (contact : Fin 12 → Option (Fin n)) (i : Fin 12) :
    vertexLabel (encode contact i)=cycleLabel contact i := by
  unfold encode cycleLabel
  split <;> simp_all [vertexLabel]
theorem natRealization_old {n : ℕ} {V : Type*}
    {contact : Fin 12 → Option (Fin n)} (f : Fin n → V) (E : Fin 12 → V) (u : Fin n) :
    @natRealization n V contact f E u.val=f u :=
  natRealization_label f E (.inl u)
theorem natRealization_new {n : ℕ} {V : Type*}
    {contact : Fin 12 → Option (Fin n)} {f : Fin n → V} {E : Fin 12 → V}
    (hc : ExactContacts f E contact) (i : Fin 12) :
    natRealization contact f E (cycleLabel contact i)=E i := by
  rw [←vertexLabel_encode contact i,natRealization_label]
  exact realize_encode hc i
theorem old_label_active {n : ℕ} {contact : Fin 12 → Option (Fin n)} (u : Fin n) :
    u.val∈Set.range (@vertexLabel n contact) := ⟨.inl u,rfl⟩
theorem cycle_label_active {n : ℕ} (contact : Fin 12 → Option (Fin n)) (i : Fin 12) :
    cycleLabel contact i∈Set.range (@vertexLabel n contact) :=
  ⟨encode contact i,vertexLabel_encode contact i⟩
theorem nat_extension_realization {n : ℕ} {V : Type*}
    {H : SimpleGraph (Fin n)} {G : SimpleGraph V}
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    {contact : Fin 12 → Option (Fin n)} (hc : ExactContacts f E contact) :
    ∃ F : ℕ → V,
      Set.InjOn F (Set.range (@vertexLabel n contact)) ∧
      (∀ u : Fin n, F u.val=f u) ∧
      (∀ i : Fin 12, F (cycleLabel contact i)=E i) ∧
      (∀ u v : Fin n, H.Adj u v → G.Adj (F u.val) (F v.val)) ∧
      (∀ i j : Fin 12, (cycleGraph 12).Adj i j →
        G.Adj (F (cycleLabel contact i)) (F (cycleLabel contact j))) := by
  refine ⟨natRealization contact f E,natRealization_injOn f.injective E.injective hc,
    natRealization_old f E,natRealization_new hc,?_,?_⟩
  · intro u v huv
    rw [natRealization_old,natRealization_old]
    exact f.toHom.map_rel' huv
  · intro i j hij
    rw [natRealization_new hc,natRealization_new hc]
    exact E.toHom.map_rel' hij
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
def copyOfNext {U : Type*} {n : ℕ} (H : SimpleGraph U) (v : Fin (n+2) → U)
    (hinj : Injective v) (hnext : ∀ i, H.Adj (v i) (v (i+1))) :
    (cycleGraph (n+2)).Copy H where
  toHom := {
    toFun := v
    map_rel' := by
      intro i j hij
      rw [cycleGraph_adj] at hij
      rcases hij with hij | hij
      · have heq : i=j+1 := (sub_eq_iff_eq_add').mp hij
        rw [heq]
        exact (hnext j).symm
      · have heq : j=i+1 := (sub_eq_iff_eq_add').mp hij
        rw [heq]
        exact hnext i
  }
  injective' := hinj
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
def Vertices (es : List (ℕ × ℕ)) : Set ℕ :=
  {z | ∃ e ∈ es, z = e.1 ∨ z = e.2}
theorem vertices_subset_of_endpoints {es : List (ℕ × ℕ)} {active : Set ℕ}
    (h : ∀ u v, (u,v) ∈ es → u ∈ active ∧ v ∈ active) :
    Vertices es ⊆ active := by
  rintro z ⟨⟨u,v⟩,he,hz⟩
  obtain ⟨hu,hv⟩ := h u v he
  rcases hz with rfl | rfl
  · exact hu
  · exact hv
def Edge (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  (u,v) ∈ es ∨ (v,u) ∈ es
instance (es : List (ℕ × ℕ)) (u v : ℕ) : Decidable (Edge es u v) := by
  unfold Edge
  infer_instance
theorem edge_left_mem {es : List (ℕ × ℕ)} {u v : ℕ} (h : Edge es u v) :
    u ∈ Vertices es := by
  rcases h with h | h
  · exact ⟨(u,v),h,Or.inl rfl⟩
  · exact ⟨(v,u),h,Or.inr rfl⟩
theorem edge_right_mem {es : List (ℕ × ℕ)} {u v : ℕ} (h : Edge es u v) :
    v ∈ Vertices es := by
  rcases h with h | h
  · exact ⟨(u,v),h,Or.inr rfl⟩
  · exact ⟨(v,u),h,Or.inl rfl⟩
structure EdgeRealization {V : Type*} (es : List (ℕ × ℕ)) (G : SimpleGraph V) where
  labels : ℕ → V
  injective : Set.InjOn labels (Vertices es)
  adjacent : ∀ u v, (u,v) ∈ es → G.Adj (labels u) (labels v)
variable {es : List (ℕ × ℕ)} {V : Type*} {G : SimpleGraph V}
  (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
  (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
include hadj in
theorem edge_map {u v : ℕ} (h : Edge es u v) : G.Adj (F u) (F v) := by
  rcases h with h | h
  · exact hadj u v h
  · exact (hadj v u h).symm
def codeAt (c : List ℕ) {n : ℕ} (i : Fin n) : ℕ := c.getD i.val 0
def CycleValid (es : List (ℕ × ℕ)) (n : ℕ) (c : List ℕ) : Prop :=
  c.length = n+3 ∧ c.Nodup ∧
    ∀ i : Fin (n+3), Edge es (codeAt c i) (codeAt c (i+1))
instance (es : List (ℕ × ℕ)) (n : ℕ) (c : List ℕ) :
    Decidable (CycleValid es n c) := by
  unfold CycleValid
  infer_instance
theorem cycle_code_mem {n : ℕ} {c : List ℕ} (h : CycleValid es n c)
    (i : Fin (n+3)) : codeAt c i ∈ Vertices es :=
  edge_left_mem (h.2.2 i)
theorem cycle_code_injective {n : ℕ} {c : List ℕ} (h : CycleValid es n c) :
    Injective (codeAt c : Fin (n+3) → ℕ) := by
  intro i j hij
  have hi : i.val < c.length := by simpa only [h.1] using i.isLt
  have hj : j.val < c.length := by simpa only [h.1] using j.isLt
  exact Fin.ext ((List.getD_inj hi hj h.2.1).mp hij)
def cycleCopy {n : ℕ} {c : List ℕ} (h : CycleValid es n c) :
    (cycleGraph (n+3)).Copy G :=
  copyOfNext G (fun i => F (codeAt c i))
    (by
      intro i j hij
      apply cycle_code_injective h
      exact hF (cycle_code_mem h i) (cycle_code_mem h j) hij)
    (fun i => edge_map F hadj (h.2.2 i))
include F hF hadj in
theorem cycle_contained {n : ℕ} {c : List ℕ} (h : CycleValid es n c) :
    cycleGraph (n+3) ⊑ G := ⟨cycleCopy F hF hadj h⟩
include F hF hadj in
theorem false_of_short_cycle {n : ℕ} {c : List ℕ} (h : CycleValid es n c)
    (hlen : n+3 < 12)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length) : False := by
  obtain ⟨v,q,hq,hL⟩ := (cycleGraph_isContained_iff (by omega : 2 < n+3)).mp
    (cycle_contained F hF hadj h)
  have := hmin v q hq
  omega
include F hF hadj in
theorem false_of_odd_cycle {n : ℕ} {c : List ℕ} (h : CycleValid es n c)
    (hodd : Odd (n+3)) (hbip : G.IsBipartite) : False := by
  obtain ⟨v,q,_,hL⟩ := (cycleGraph_isContained_iff (by omega : 2 < n+3)).mp
    (cycle_contained F hF hadj h)
  obtain ⟨k,hk⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
  obtain ⟨m,hm⟩ := hodd
  omega
include F hF hadj in
theorem contains16_of_valid {c : List ℕ} (h : CycleValid es 13 c) :
    cycleGraph 16 ⊑ G := cycle_contained F hF hadj h
include F hF hadj in
theorem contains32_of_valid {c : List ℕ} (h : CycleValid es 29 c) :
    cycleGraph 32 ⊑ G := cycle_contained F hF hadj h
def DegreeFourValid (es : List (ℕ × ℕ)) (center : ℕ) (neighbors : List ℕ) : Prop :=
  neighbors.length = 4 ∧ neighbors.Nodup ∧
    ∀ v ∈ neighbors, Edge es center v
instance (es : List (ℕ × ℕ)) (center : ℕ) (neighbors : List ℕ) :
    Decidable (DegreeFourValid es center neighbors) := by
  unfold DegreeFourValid
  infer_instance
include F hF hadj in
theorem false_of_degree_four [Fintype V] [DecidableRel G.Adj]
    {center : ℕ} {neighbors : List ℕ} (h : DegreeFourValid es center neighbors)
    (hdeg : ∀ v, G.degree v ≤ 3) : False := by
  classical
  let N : Finset V := neighbors.toFinset.image F
  have hi : Set.InjOn F (↑neighbors.toFinset : Set ℕ) := by
    intro u hu v hv huv
    apply hF
    · exact edge_right_mem (h.2.2 u (List.mem_toFinset.mp hu))
    · exact edge_right_mem (h.2.2 v (List.mem_toFinset.mp hv))
    · exact huv
  have hcard : N.card = 4 := by
    rw [Finset.card_image_of_injOn hi, List.toFinset_card_of_nodup h.2.1, h.1]
  have hsub : N ⊆ G.neighborFinset (F center) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact (G.mem_neighborFinset _ _).mpr
      (edge_map F hadj (h.2.2 u (List.mem_toFinset.mp hu)))
  have hc := Finset.card_le_card hsub
  have hd := hdeg (F center)
  rw [hcard, G.card_neighborFinset_eq_degree] at hc
  omega
def ThetaValid (es : List (ℕ × ℕ)) (l : ℕ) (a b : List ℕ) : Prop :=
  CycleValid es 9 a ∧ CycleValid es 9 b ∧
    (∀ i : Fin 12, (∃ j : Fin 12, codeAt a i = codeAt b j) ↔ i.val ≤ l) ∧
    (∀ i : Fin 12, i.val ≤ l → codeAt a i = codeAt b i)
instance (es : List (ℕ × ℕ)) (l : ℕ) (a b : List ℕ) :
    Decidable (ThetaValid es l a b) := by
  unfold ThetaValid
  infer_instance
include F hF hadj in
theorem clean_theta_of_valid {l : ℕ} {a b : List ℕ} (h : ThetaValid es l a b) :
    DodecagonTheta.CleanTheta G l := by
  let A := cycleCopy F hF hadj h.1
  let B := cycleCopy F hF hadj h.2.1
  refine ⟨A,B,?_,?_⟩
  · intro i
    constructor
    · rintro ⟨j,hj⟩
      apply (h.2.2.1 i).mp
      refine ⟨j,?_⟩
      exact hF (cycle_code_mem h.1 i) (cycle_code_mem h.2.1 j) hj.symm
    · intro hi
      obtain ⟨j,hj⟩ := (h.2.2.1 i).mpr hi
      exact ⟨j,congrArg F hj.symm⟩
  · intro i hi
    exact congrArg F (h.2.2.2 i hi)
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
inductive RejectionWitness where
  | degreeFour (center : ℕ) (neighbors : List ℕ)
  | shortCycle (cycle : List ℕ)
  | oddCycle (cycle : List ℕ)
  | cycle16 (cycle : List ℕ)
  | cycle32 (cycle : List ℕ)
  | theta (length : ℕ) (first second : List ℕ)
  deriving DecidableEq, Repr
def WitnessValid (es : List (ℕ × ℕ)) : RejectionWitness → Prop
  | .degreeFour center neighbors => DegreeFourValid es center neighbors
  | .shortCycle c => CycleValid es (c.length-3) c ∧ c.length < 12
  | .oddCycle c => CycleValid es (c.length-3) c ∧ Odd c.length
  | .cycle16 c => CycleValid es 13 c
  | .cycle32 c => CycleValid es 29 c
  | .theta l a b => (l=3 ∨ l=5) ∧ ThetaValid es l a b
instance (es : List (ℕ × ℕ)) (w : RejectionWitness) : Decidable (WitnessValid es w) := by
  cases w <;> unfold WitnessValid <;> infer_instance
structure AvoidsWitnesses {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop where
  degree : ∀ v, G.degree v ≤ 3
  girth : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length
  bipartite : G.IsBipartite
  no16 : ¬ cycleGraph 16 ⊑ G
  no32 : ¬ cycleGraph 32 ⊑ G
  noTheta3 : ¬ DodecagonTheta.CleanTheta G 3
  noTheta5 : ¬ DodecagonTheta.CleanTheta G 5
theorem false_of_valid_witness {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    (avoid : AvoidsWitnesses G) {w : RejectionWitness} (h : WitnessValid es w) : False := by
  cases w with
  | degreeFour center neighbors =>
    exact false_of_degree_four F hF hadj h avoid.degree
  | shortCycle c =>
    have hL := h.1.1
    have hshort : c.length < 12 := h.2
    exact false_of_short_cycle F hF hadj h.1 (by omega) avoid.girth
  | oddCycle c =>
    have hL := h.1.1
    exact false_of_odd_cycle F hF hadj h.1 (by simpa only [← hL] using h.2) avoid.bipartite
  | cycle16 c => exact avoid.no16 (contains16_of_valid F hF hadj h)
  | cycle32 c => exact avoid.no32 (contains32_of_valid F hF hadj h)
  | theta l a b =>
    rcases h.1 with rfl | rfl
    · exact avoid.noTheta3 (clean_theta_of_valid F hF hadj h.2)
    · exact avoid.noTheta5 (clean_theta_of_valid F hF hadj h.2)
def decodeDigit (c : Char) : Option ℕ :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n-48)
  else if 65 ≤ n ∧ n ≤ 90 then some (n-65+10)
  else if 97 ≤ n ∧ n ≤ 122 then some (n-97+36)
  else if n=45 then some 62
  else if n=95 then some 63
  else none
def readDigit : List Char → Option (ℕ × List Char)
  | [] => none
  | c::cs => do
      let n ← decodeDigit c
      pure (n,cs)
def readDigits : ℕ → List Char → Option (List ℕ × List Char)
  | 0, cs => some ([],cs)
  | n+1, cs => do
      let (v,tail) ← readDigit cs
      let (vs,rest) ← readDigits n tail
      pure (v::vs,rest)
def parseWitness : List Char → Option (RejectionWitness × List Char)
  | [] => none
  | tag::input =>
    if tag='D' then do
      let (v,tail) ← readDigit input
      let (neighbors,rest) ← readDigits 4 tail
      pure (.degreeFour v neighbors,rest)
    else if tag='S' ∨ tag='O' ∨ tag='C' then do
      let (n,tail) ← readDigit input
      let (c,rest) ← readDigits n tail
      if tag='S' then pure (.shortCycle c,rest)
      else if tag='O' then pure (.oddCycle c,rest)
      else if n=16 then pure (.cycle16 c,rest)
      else if n=32 then pure (.cycle32 c,rest)
      else none
    else if tag='T' then do
      let (l,tail) ← readDigit input
      let (a,tail) ← readDigits 12 tail
      let (b,rest) ← readDigits 12 tail
      pure (.theta l a b,rest)
    else none
def checkWitness (es : List (ℕ × ℕ)) (input : List Char) : Option (List Char) := do
  let (w,rest) ← parseWitness input
  if WitnessValid es w then pure rest else none
theorem valid_of_checked_parsed {es : List (ℕ × ℕ)} {input rest : List Char}
    {w : RejectionWitness} (hp : parseWitness input = some (w,rest))
    (hc : checkWitness es input = some rest) : WitnessValid es w := by
  by_contra hn
  simp [checkWitness,hp,hn] at hc
theorem checked_witness_exists {es : List (ℕ × ℕ)} {input rest : List Char}
    (hc : checkWitness es input = some rest) :
    ∃ w, parseWitness input = some (w,rest) ∧ WitnessValid es w := by
  cases hp : parseWitness input with
  | none => simp [checkWitness,hp] at hc
  | some pair =>
    rcases pair with ⟨w,tail⟩
    by_cases hv : WitnessValid es w
    · have he : tail=rest := by simpa [checkWitness,hp,hv] using hc
      subst tail
      exact ⟨w,rfl,hv⟩
    · simp [checkWitness,hp,hv] at hc
theorem false_of_checked_witness {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    (avoid : AvoidsWitnesses G) {input rest : List Char}
    (hc : checkWitness es input = some rest) : False := by
  obtain ⟨w,_,hw⟩ := checked_witness_exists hc
  exact false_of_valid_witness F hF hadj avoid hw
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
instance (es : List (ℕ × ℕ)) (z : ℕ) : Decidable (z ∈ Vertices es) := by
  unfold Vertices
  infer_instance
theorem edge_symm {es : List (ℕ × ℕ)} {u v : ℕ} (h : Edge es u v) :
    Edge es v u := h.elim Or.inr Or.inl
def copyOfLabelMap {V : Type*} {G : SimpleGraph V} {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    {n : ℕ} (K : SimpleGraph (Fin n)) (codes : Fin n → ℕ)
    (hinj : Injective codes) (hactive : ∀ i, codes i ∈ Vertices es)
    (hedges : ∀ i j, K.Adj i j → Edge es (codes i) (codes j)) : K.Copy G where
  toHom := {
    toFun := fun i => F (codes i)
    map_rel' := by
      intro i j hij
      exact edge_map F hadj (hedges i j hij)
  }
  injective' := by
    intro i j hij
    exact hinj (hF (hactive i) (hactive j) hij)
def EdgeRealization.copyOfLabelMap {V : Type*} {G : SimpleGraph V}
    {es : List (ℕ × ℕ)} (R : EdgeRealization es G) {n : ℕ}
    (K : SimpleGraph (Fin n)) (codes : Fin n → ℕ)
    (hinj : Injective codes) (hactive : ∀ i, codes i ∈ Vertices es)
    (hedges : ∀ i j, K.Adj i j → Edge es (codes i) (codes j)) : K.Copy G :=
  FullTurnCertificate.copyOfLabelMap R.labels R.injective R.adjacent K codes hinj hactive hedges
def natEdgeGraph (n : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => (u.val,v.val) ∈ es)
instance (n : ℕ) (es : List (ℕ × ℕ)) : DecidableRel (natEdgeGraph n es).Adj := by
  unfold natEdgeGraph
  infer_instance
def NextMapValid (es : List (ℕ × ℕ)) (n : ℕ)
    (targetEdges : List (ℕ × ℕ)) (codes : List ℕ) : Prop :=
  codes.length=n ∧ codes.Nodup ∧
    (∀ i : Fin n, codeAt codes i ∈ Vertices es) ∧
    (∀ e ∈ targetEdges, e.1<n ∧ e.2<n ∧
      Edge es (codes.getD e.1 0) (codes.getD e.2 0))
instance (es : List (ℕ × ℕ)) (n : ℕ) (targetEdges : List (ℕ × ℕ)) (codes : List ℕ) :
    Decidable (NextMapValid es n targetEdges codes) := by
  unfold NextMapValid
  infer_instance
def nextPatchCopy {V : Type*} {G : SimpleGraph V} {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    {n : ℕ} {targetEdges : List (ℕ × ℕ)} {codes : List ℕ}
    (h : NextMapValid es n targetEdges codes) : (natEdgeGraph n targetEdges).Copy G :=
  copyOfLabelMap F hF hadj (natEdgeGraph n targetEdges) (codeAt codes)
    (by
      intro i j hij
      have hi : i.val<codes.length := by simpa only [h.1] using i.isLt
      have hj : j.val<codes.length := by simpa only [h.1] using j.isLt
      exact Fin.ext ((List.getD_inj hi hj h.2.1).mp hij))
    h.2.2.1
    (by
      intro i j hij
      change i≠j ∧ ((i.val,j.val)∈targetEdges ∨ (j.val,i.val)∈targetEdges) at hij
      rcases hij.2 with he | he
      · exact (h.2.2.2 _ he).2.2
      · exact edge_symm (h.2.2.2 _ he).2.2)
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
structure NextTarget where
  vertexCount : ℕ
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr
def parseNext (targets : List NextTarget) :
    List Char → Option (ℕ × List ℕ × List Char)
  | [] => none
  | tag::input =>
    if tag='N' then do
      let (index,tail) ← readDigit input
      let target ← targets[index]?
      let (codes,rest) ← readDigits target.vertexCount tail
      pure (index,codes,rest)
    else none
def checkNext (targets : List NextTarget) (es : List (ℕ × ℕ))
    (input : List Char) : Option (ℕ × List Char) := do
  let (index,codes,rest) ← parseNext targets input
  let target ← targets[index]?
  if NextMapValid es target.vertexCount target.edges codes then
    pure (index,rest) else none
theorem next_valid_of_checked_parsed {targets : List NextTarget}
    {es : List (ℕ × ℕ)} {input rest : List Char} {index : ℕ}
    {target : NextTarget} {codes : List ℕ}
    (hp : parseNext targets input = some (index,codes,rest))
    (ht : targets[index]? = some target)
    (hc : checkNext targets es input = some (index,rest)) :
    NextMapValid es target.vertexCount target.edges codes := by
  by_contra hn
  simp [checkNext,hp,ht,hn] at hc
theorem checked_next_exists {targets : List NextTarget} {es : List (ℕ × ℕ)}
    {input rest : List Char} {index : ℕ}
    (hc : checkNext targets es input = some (index,rest)) :
    ∃ target codes,
      targets[index]? = some target ∧
      parseNext targets input = some (index,codes,rest) ∧
      NextMapValid es target.vertexCount target.edges codes := by
  cases hp : parseNext targets input with
  | none => simp [checkNext,hp] at hc
  | some triple =>
    rcases triple with ⟨next,codes,tail⟩
    cases ht : targets[next]? with
    | none => simp [checkNext,hp,ht] at hc
    | some target =>
      by_cases hv : NextMapValid es target.vertexCount target.edges codes
      · have he : (next,tail)=(index,rest) := by simpa [checkNext,hp,ht,hv] using hc
        have hi : next=index := congrArg Prod.fst he
        have hr : tail=rest := congrArg Prod.snd he
        subst next
        subst tail
        exact ⟨target,codes,ht,rfl,hv⟩
      · simp [checkNext,hp,ht,hv] at hc
theorem target_copy_of_checked_next {V : Type*} {G : SimpleGraph V}
    {targets : List NextTarget} {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    {input rest : List Char} {index : ℕ} {target : NextTarget}
    (ht : targets[index]? = some target)
    (hc : checkNext targets es input = some (index,rest)) :
    Nonempty ((natEdgeGraph target.vertexCount target.edges).Copy G) := by
  obtain ⟨t,codes,hT,_,hv⟩ := checked_next_exists hc
  have he : t=target := Option.some.inj (hT.symm.trans ht)
  subst t
  exact ⟨nextPatchCopy F hF hadj hv⟩
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
structure RawPatchData where
  target : NextTarget
  faces : List (List ℕ)
  turn : ℕ × ℕ × ℕ
  nextHop : String
  neighbors : String
def neighborLabels (es : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  es.flatMap (fun e => if e.1=v then [e.2] else if e.2=v then [e.1] else [])
def PatchPositive (p : RawPatchData) : Prop :=
  let n := p.target.vertexCount
  let es := p.target.edges
  let (x,v,y) := p.turn
  0<n ∧
  (∀ e ∈ es, e.1<n ∧ e.2<n ∧ e.1≠e.2) ∧
  (∀ c ∈ p.faces, CycleValid es 9 c) ∧
  (∀ i : Fin n, ∃ c ∈ p.faces, i.val∈c) ∧
  (x<n ∧ v<n ∧ y<n ∧ x≠v ∧ v≠y ∧ x≠y ∧ Edge es x v ∧ Edge es v y) ∧
  (neighborLabels es v).toFinset.card=3 ∧
  (∀ c ∈ p.faces, ¬ (x∈c ∧ v∈c ∧ y∈c))
instance (p : RawPatchData) : Decidable (PatchPositive p) := by
  unfold PatchPositive
  infer_instance
def cycleEdges12 (labels : Fin 12 → ℕ) : List (ℕ × ℕ) :=
  List.ofFn (fun i => (labels i,labels (i+1)))
def extensionEdges (es : List (ℕ × ℕ)) (labels : Fin 12 → ℕ) : List (ℕ × ℕ) :=
  es ++ cycleEdges12 labels
theorem vertex_bound_of_edges {es : List (ℕ × ℕ)} {n z : ℕ}
    (hb : ∀ e ∈ es, e.1<n ∧ e.2<n ∧ e.1≠e.2) (hz : z∈Vertices es) : z<n := by
  rcases hz with ⟨⟨u,v⟩,he,hz⟩
  obtain ⟨hu,hv,_⟩ := hb (u,v) he
  rcases hz with rfl | rfl
  · exact hu
  · exact hv
def boundedLabels (n : ℕ) (hn : 0<n) (z : ℕ) : Fin n :=
  ⟨z%n,Nat.mod_lt z hn⟩
def boundedEdgeRealization {n : ℕ} (hn : 0<n) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1<n ∧ e.2<n ∧ e.1≠e.2) :
    EdgeRealization es (natEdgeGraph n es) where
  labels := boundedLabels n hn
  injective := by
    intro x hx y hy hxy
    have hx' := vertex_bound_of_edges hb hx
    have hy' := vertex_bound_of_edges hb hy
    have he := congrArg Fin.val hxy
    change x%n=y%n at he
    simpa only [Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] using he
  adjacent := by
    intro u v huv
    obtain ⟨hu,hv,hne⟩ := hb (u,v) huv
    change boundedLabels n hn u ≠ boundedLabels n hn v ∧
      (((boundedLabels n hn u).val,(boundedLabels n hn v).val)∈es ∨
       ((boundedLabels n hn v).val,(boundedLabels n hn u).val)∈es)
    refine ⟨?_,Or.inl ?_⟩
    · intro he
      apply hne
      have he' := congrArg Fin.val he
      simpa only [boundedLabels,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] using he'
    · simpa only [boundedLabels,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] using huv
def patchFaceCopy (p : RawPatchData) (hp : PatchPositive p)
    (c : List ℕ) (hc : c∈p.faces) :
    (cycleGraph 12).Copy (natEdgeGraph p.target.vertexCount p.target.edges) :=
  let R := boundedEdgeRealization hp.1 p.target.edges hp.2.1
  cycleCopy R.labels R.injective R.adjacent (hp.2.2.1 c hc)
theorem patchFaces_cover (p : RawPatchData) (hp : PatchPositive p)
    (u : Fin p.target.vertexCount) :
    ∃ c, ∃ hc : c∈p.faces, ∃ i : Fin 12, patchFaceCopy p hp c hc i=u := by
  obtain ⟨c,hc,hu⟩ := hp.2.2.2.1 u
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hu
  have hlen : c.length=12 := (hp.2.2.1 c hc).1
  let i : Fin 12 := ⟨j.val,by omega⟩
  have hcode : codeAt c i=u.val := by
    have he : codeAt c i=c.get j := List.getD_eq_get c 0 j
    exact he.trans hj
  refine ⟨c,hc,i,?_⟩
  change boundedLabels p.target.vertexCount hp.1 (codeAt c i)=u
  apply Fin.ext
  change codeAt c i % p.target.vertexCount=u.val
  rw [hcode,Nat.mod_eq_of_lt u.isLt]
theorem patchFace_mem_iff (p : RawPatchData) (hp : PatchPositive p)
    (c : List ℕ) (hc : c∈p.faces) {z : ℕ} (hz : z<p.target.vertexCount) :
    boundedLabels p.target.vertexCount hp.1 z ∈ Set.range (patchFaceCopy p hp c hc) ↔
      z∈c := by
  have hface := hp.2.2.1 c hc
  constructor
  · rintro ⟨i,hi⟩
    change boundedLabels p.target.vertexCount hp.1 (codeAt c i)=
      boundedLabels p.target.vertexCount hp.1 z at hi
    have hb := vertex_bound_of_edges hp.2.1 (cycle_code_mem hface i)
    have he := congrArg Fin.val hi
    change codeAt c i % p.target.vertexCount = z % p.target.vertexCount at he
    have hcode : codeAt c i=z := by
      simpa only [Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hz] using he
    have hlen : c.length=12 := hface.1
    have hi' : i.val<c.length := by omega
    have hget : c.get ⟨i.val,hi'⟩=codeAt c i := (List.getD_eq_get c 0 ⟨i.val,hi'⟩).symm
    exact List.mem_iff_get.mpr ⟨⟨i.val,hi'⟩,hget.trans hcode⟩
  · intro hmem
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hmem
    have hlen : c.length=12 := hface.1
    let i : Fin 12 := ⟨j.val,by omega⟩
    have hcode : codeAt c i=z := (List.getD_eq_get c 0 j).trans hj
    refine ⟨i,?_⟩
    change boundedLabels p.target.vertexCount hp.1 (codeAt c i)=
      boundedLabels p.target.vertexCount hp.1 z
    rw [hcode]
theorem patchFace_missing_support (p : RawPatchData) (hp : PatchPositive p)
    (c : List ℕ) (hc : c∈p.faces) :
    ¬ (boundedLabels p.target.vertexCount hp.1 p.turn.1 ∈ Set.range (patchFaceCopy p hp c hc) ∧
       boundedLabels p.target.vertexCount hp.1 p.turn.2.1 ∈ Set.range (patchFaceCopy p hp c hc) ∧
       boundedLabels p.target.vertexCount hp.1 p.turn.2.2 ∈ Set.range (patchFaceCopy p hp c hc)) := by
  intro ⟨hx,hv,hy⟩
  have ht := hp.2.2.2.2.1
  apply hp.2.2.2.2.2.2 c hc
  exact ⟨(patchFace_mem_iff p hp c hc ht.1).mp hx,
    (patchFace_mem_iff p hp c hc ht.2.1).mp hv,
    (patchFace_mem_iff p hp c hc ht.2.2.1).mp hy⟩
theorem patchTurn_adjacent (p : RawPatchData) (hp : PatchPositive p) :
    let H := natEdgeGraph p.target.vertexCount p.target.edges
    let F := boundedLabels p.target.vertexCount hp.1
    H.Adj (F p.turn.1) (F p.turn.2.1) ∧ H.Adj (F p.turn.2.1) (F p.turn.2.2) ∧
      F p.turn.1≠F p.turn.2.2 := by
  let R := boundedEdgeRealization hp.1 p.target.edges hp.2.1
  obtain ⟨_,_,_,_,_,hxy,hxv,hvy⟩ := hp.2.2.2.2.1
  refine ⟨edge_map R.labels R.adjacent hxv,edge_map R.labels R.adjacent hvy,?_⟩
  intro he
  exact hxy (R.injective (edge_left_mem hxv) (edge_right_mem hvy) he)
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
def LeafEvidence (es : List (ℕ × ℕ)) (targets : List NextTarget) : Prop :=
  (∃ w : RejectionWitness, WitnessValid es w) ∨
  ∃ (index : ℕ) (target : NextTarget) (codes : List ℕ), targets[index]?=some target ∧
    NextMapValid es target.vertexCount target.edges codes
def checkLeaf (targets : List NextTarget) (es : List (ℕ × ℕ))
    (input : List Char) : Option (List Char) :=
  match checkWitness es input with
  | some rest => some rest
  | none => match checkNext targets es input with
    | none => none
    | some (_,rest) => some rest
theorem leafEvidence_of_checked {targets : List NextTarget} {es : List (ℕ × ℕ)}
    {input rest : List Char} (h : checkLeaf targets es input=some rest) :
    LeafEvidence es targets := by
  cases hw : checkWitness es input with
  | some tail =>
    obtain ⟨w,_,hv⟩ := checked_witness_exists hw
    exact Or.inl ⟨w,hv⟩
  | none =>
    cases hn : checkNext targets es input with
    | none => simp [checkLeaf,hw,hn] at h
    | some pair =>
      rcases pair with ⟨index,tail⟩
      obtain ⟨target,codes,ht,_,hv⟩ := checked_next_exists hn
      exact Or.inr ⟨index,target,codes,ht,hv⟩
def ClosesTargets {V : Type*} (G : SimpleGraph V) (targets : List NextTarget) : Prop :=
  ∀ (index : ℕ) (target : NextTarget), targets[index]?=some target →
    ¬ (natEdgeGraph target.vertexCount target.edges) ⊑ G
theorem false_of_leafEvidence {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)} {targets : List NextTarget}
    (R : EdgeRealization es G) (avoid : AvoidsWitnesses G)
    (hnext : ClosesTargets G targets) (h : LeafEvidence es targets) : False := by
  rcases h with ⟨w,hw⟩ | ⟨index,target,codes,ht,hv⟩
  · exact false_of_valid_witness R.labels R.injective R.adjacent avoid hw
  · exact hnext index target ht ⟨nextPatchCopy R.labels R.injective R.adjacent hv⟩
theorem next_of_leafEvidence {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)} {targets : List NextTarget}
    (R : EdgeRealization es G) (avoid : AvoidsWitnesses G)
    (h : LeafEvidence es targets) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  rcases h with ⟨w,hw⟩ | ⟨index,target,codes,ht,hv⟩
  · exact False.elim (false_of_valid_witness R.labels R.injective R.adjacent avoid hw)
  · exact ⟨index,target,ht,⟨nextPatchCopy R.labels R.injective R.adjacent hv⟩⟩
def checkStates {n : ℕ} (targets : List NextTarget) (oldEdges : List (ℕ × ℕ)) :
    List (PartialState (Fin n)) → List Char → Option (List Char)
  | [],input => some input
  | state::states,input => do
      let rest ← checkLeaf targets (extensionEdges oldEdges (cycleLabel state.2)) input
      checkStates targets oldEdges states rest
theorem evidence_of_checked_mem {n : ℕ} {targets : List NextTarget}
    {oldEdges : List (ℕ × ℕ)} {states : List (PartialState (Fin n))}
    {input rest : List Char} (h : checkStates targets oldEdges states input=some rest)
    {state : PartialState (Fin n)} (hm : state∈states) :
    LeafEvidence (extensionEdges oldEdges (cycleLabel state.2)) targets := by
  induction states generalizing input with
  | nil => simp at hm
  | cons first states ih =>
    cases hl : checkLeaf targets (extensionEdges oldEdges (cycleLabel first.2)) input with
    | none => simp [checkStates,hl] at h
    | some tail =>
      have hs : checkStates targets oldEdges states tail=some rest := by
        simpa [checkStates,hl] using h
      rcases List.mem_cons.mp hm with he | hm
      · subst state
        exact leafEvidence_of_checked hl
      · exact ih hs hm
theorem extension_edge_realization {n : ℕ} {V : Type*}
    {G : SimpleGraph V} (oldEdges : List (ℕ × ℕ))
    (hb : ∀ e∈oldEdges, e.1<n ∧ e.2<n ∧ e.1≠e.2)
    (f : (natEdgeGraph n oldEdges).Copy G) (E : (cycleGraph 12).Copy G)
    {contact : Fin 12 → Option (Fin n)} (hc : ExactContacts f E contact) :
    Nonempty (EdgeRealization (extensionEdges oldEdges (cycleLabel contact)) G) := by
  obtain ⟨F,hF,_,_,hOldAdj,hNewAdj⟩ := nat_extension_realization f E hc
  have hend : ∀ u v, (u,v)∈extensionEdges oldEdges (cycleLabel contact) →
      u∈Set.range (@vertexLabel n contact) ∧ v∈Set.range (@vertexLabel n contact) := by
    intro u v huv
    rcases List.mem_append.mp huv with hold | hnew
    · have hh := hb (u,v) hold
      exact ⟨old_label_active ⟨u,hh.1⟩,old_label_active ⟨v,hh.2.1⟩⟩
    · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hnew
      have hu := congrArg Prod.fst hi
      have hv := congrArg Prod.snd hi
      change cycleLabel contact i=u at hu
      change cycleLabel contact (i+1)=v at hv
      exact ⟨hu ▸ cycle_label_active contact i,hv ▸ cycle_label_active contact (i+1)⟩
  refine ⟨⟨F,hF.mono (vertices_subset_of_endpoints hend),?_⟩⟩
  intro u v huv
  rcases List.mem_append.mp huv with hold | hnew
  · have hh := hb (u,v) hold
    let a : Fin n := ⟨u,hh.1⟩
    let b : Fin n := ⟨v,hh.2.1⟩
    apply hOldAdj a b
    change a≠b ∧ ((a.val,b.val)∈oldEdges ∨ (b.val,a.val)∈oldEdges)
    refine ⟨?_,Or.inl hold⟩
    intro he
    exact hh.2.2 (congrArg Fin.val he)
  · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hnew
    have hu := congrArg Prod.fst hi
    have hv := congrArg Prod.snd hi
    change cycleLabel contact i=u at hu
    change cycleLabel contact (i+1)=v at hv
    rw [←hu,←hv]
    exact hNewAdj i (i+1) (DodecagonTheta.step_adj i)
theorem false_of_checked_actual_contact {n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {targets : List NextTarget} {oldEdges : List (ℕ × ℕ)}
    {states : List (PartialState (Fin n))} {input rest : List Char}
    (hcheck : checkStates targets oldEdges states input=some rest)
    (avoid : AvoidsWitnesses G) (hnext : ClosesTargets G targets)
    (hb : ∀ e∈oldEdges, e.1<n ∧ e.2<n ∧ e.1≠e.2)
    (f : (natEdgeGraph n oldEdges).Copy G) (E : (cycleGraph 12).Copy G)
    {contact : Fin 12 → Option (Fin n)} (hc : ExactContacts f E contact)
    (hm : (Finset.univ,contact)∈states) : False := by
  have he := evidence_of_checked_mem hcheck hm
  obtain ⟨R⟩ := extension_edge_realization oldEdges hb f E hc
  exact false_of_leafEvidence R avoid hnext he
theorem next_of_checked_actual_contact {n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {targets : List NextTarget} {oldEdges : List (ℕ × ℕ)}
    {states : List (PartialState (Fin n))} {input rest : List Char}
    (hcheck : checkStates targets oldEdges states input=some rest)
    (avoid : AvoidsWitnesses G)
    (hb : ∀ e∈oldEdges, e.1<n ∧ e.2<n ∧ e.1≠e.2)
    (f : (natEdgeGraph n oldEdges).Copy G) (E : (cycleGraph 12).Copy G)
    {contact : Fin 12 → Option (Fin n)} (hc : ExactContacts f E contact)
    (hm : (Finset.univ,contact)∈states) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have he := evidence_of_checked_mem hcheck hm
  obtain ⟨R⟩ := extension_edge_realization oldEdges hb f E hc
  exact next_of_leafEvidence R avoid he
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
private theorem mem_of_index {α : Type*} {l : List α} {index : ℕ} {a : α}
    (h : l[index]?=some a) : a∈l := by
  induction l generalizing index with
  | nil => simp at h
  | cons b l ih =>
    cases index with
    | zero =>
      have hb : b=a := by simpa using h
      subst a
      exact List.mem_cons_self
    | succ index =>
      exact List.mem_cons_of_mem b (ih h)
theorem catalogue_targets_closed {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (catalogue : Fin n → NextTarget)
    (closed : ∀ i, ¬ (natEdgeGraph (catalogue i).vertexCount (catalogue i).edges) ⊑ G)
    (indices : List (Fin n)) : ClosesTargets G (indices.map catalogue) := by
  intro index target htarget
  obtain ⟨i,_,hi⟩ := List.mem_map.mp (mem_of_index htarget)
  subst target
  exact closed i
theorem catalogue_excluded_of_local_closures {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (catalogue : Fin n → NextTarget) (nextIndices : Fin n → List (Fin n))
    (ascending : ∀ i j, j∈nextIndices i → i.val<j.val)
    (localClose : ∀ i, ClosesTargets G ((nextIndices i).map catalogue) →
      ¬ (natEdgeGraph (catalogue i).vertexCount (catalogue i).edges) ⊑ G) :
    ∀ i, ¬ (natEdgeGraph (catalogue i).vertexCount (catalogue i).edges) ⊑ G := by
  have aux : ∀ k : ℕ, ∀ i : Fin n, n-i.val=k →
      ¬ (natEdgeGraph (catalogue i).vertexCount (catalogue i).edges) ⊑ G := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      apply localClose i
      intro index target htarget
      obtain ⟨j,hj,he⟩ := List.mem_map.mp (mem_of_index htarget)
      subst target
      have hij := ascending i j hj
      have hjk : n-j.val<k := by have := j.isLt; omega
      exact ih (n-j.val) hjk j rfl
  intro i
  exact aux (n-i.val) i rfl
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
def FullTurnCoverage {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
    ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y
private theorem mem_comp_range_iff {U V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H.Copy G) (A : (cycleGraph 12).Copy H) (u : U) :
    f u∈Set.range (f.comp A) ↔ u∈Set.range A := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,f.injective hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,congrArg f hj⟩
theorem extend_at_turn {U V K : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hn3 : ¬ DodecagonTheta.CleanTheta G 3)
    (hn5 : ¬ DodecagonTheta.CleanTheta G 5)
    (hcover : FullTurnCoverage G)
    (f : H.Copy G) (A : K → (cycleGraph 12).Copy H) (x v y : U)
    (hxv : H.Adj x v) (hvy : H.Adj v y) (hxy : x≠y)
    (hmissing : ∀ k, ¬ (x∈Set.range (A k) ∧ v∈Set.range (A k) ∧ y∈Set.range (A k))) :
    ∃ E : (cycleGraph 12).Copy G, ∃ contact : Fin 12 → Option U,
      ∃ patterns : K → OverlapPattern,
        E 0=f x ∧ E 1=f v ∧ E 2=f y ∧ ExactContacts f E contact ∧
        contact 0=some x ∧ contact 1=some v ∧ contact 2=some y ∧
        (∀ k i j, contact i=some (A k j) ↔ OverlapRel (patterns k) i j) ∧
        ∃ F : (extensionGraph H contact).Copy G,
          (∀ u, F (.inl u)=f u) ∧ (∀ i, F (encode contact i)=E i) := by
  classical
  obtain ⟨E,hE0,hE1,hE2⟩ := hcover (f x) (f v) (f y)
    (f.toHom.map_rel' hxv) (f.toHom.map_rel' hvy) (fun h => hxy (f.injective h))
  obtain ⟨contact,hc,F,hFold,hFnew⟩ := extend_copy f E
  have hne (k : K) : Set.range E≠Set.range (f.comp (A k)) := by
    intro he
    apply hmissing k
    refine ⟨?_,?_,?_⟩
    · apply (mem_comp_range_iff f (A k) x).mp
      rw [←he]
      exact ⟨0,hE0⟩
    · apply (mem_comp_range_iff f (A k) v).mp
      rw [←he]
      exact ⟨1,hE1⟩
    · apply (mem_comp_range_iff f (A k) y).mp
      rw [←he]
      exact ⟨2,hE2⟩
  have hp : ∀ k, ∃ p : OverlapPattern, ∀ i j,
      contact i=some (A k j) ↔ OverlapRel p i j := by
    intro k
    exact exactContacts_overlapPattern hdeg hmin h16 hn3 hn5 f E hc (A k) (hne k)
  choose patterns hpatterns using hp
  exact ⟨E,contact,patterns,hE0,hE1,hE2,hc,(hc 0 x).mpr hE0,(hc 1 v).mpr hE1,
    (hc 2 y).mpr hE2,hpatterns,F,hFold,hFnew⟩
end FullTurnCertificate
namespace ThetaTwoCoverage
open SimpleGraph
theorem neighborFinset_of_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (v p q r : V)
    (hp : G.Adj v p) (hq : G.Adj v q) (hr : G.Adj v r)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) :
    G.neighborFinset v = {p,q,r} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr hp
    · exact (G.mem_neighborFinset _ _).mpr hq
    · exact (G.mem_neighborFinset _ _).mpr hr
  · have hc : ({p,q,r} : Finset V).card=3 := by simp [hpq,hpr,hqr]
    rw [hc]
    exact (hdeg v).le
end ThetaTwoCoverage
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
def initialAIndex (i : Fin 12) : Fin 22 := ⟨i.val,by omega⟩
def initialBIndex (i : Fin 12) : Fin 22 :=
  if i.val≤2 then ⟨i.val,by omega⟩ else ⟨i.val+9,by omega⟩
def initialThetaTwoEdges : List (ℕ×ℕ) :=
  (List.finRange 12).map (fun i => ((initialAIndex i).val,(initialAIndex (i+1)).val)) ++
  (List.finRange 12).map (fun i => ((initialBIndex i).val,(initialBIndex (i+1)).val)) ++
  [(1,21)]
def initialThetaTwoGraph : SimpleGraph (Fin 22) :=
  .fromRel (fun u v => (u.val,v.val)∈initialThetaTwoEdges)
instance : DecidableRel initialThetaTwoGraph.Adj := by
  unfold initialThetaTwoGraph
  infer_instance
private theorem initialA_inj : Injective initialAIndex := by
  intro i j h
  exact Fin.ext (congrArg (fun x : Fin 22 => x.val) h)
private theorem initialB_inj : Injective initialBIndex := by decide
private theorem initialA_adj : ∀ i : Fin 12,
    initialThetaTwoGraph.Adj (initialAIndex i) (initialAIndex (i+1)) := by decide
private theorem initialB_adj : ∀ i : Fin 12,
    initialThetaTwoGraph.Adj (initialBIndex i) (initialBIndex (i+1)) := by decide
def initialA : (cycleGraph 12).Copy initialThetaTwoGraph :=
  copyOfNext initialThetaTwoGraph initialAIndex initialA_inj initialA_adj
def initialB : (cycleGraph 12).Copy initialThetaTwoGraph :=
  copyOfNext initialThetaTwoGraph initialBIndex initialB_inj initialB_adj
private theorem third_neighbor_not_on_cycle {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (C : (cycleGraph 12).Copy G) {w : V}
    (hw : G.Adj (C 1) w) (h0 : w≠C 0) (h2 : w≠C 2) :
    w∉Set.range C := by
  rintro ⟨i,hi⟩
  have hadj : (cycleGraph 12).Adj 1 i :=
    (ThetaSixNoFourth.copy_adj_iff hmin C 1 i).mp (by simpa [hi] using hw)
  have hfinite : ∀ i : Fin 12, (cycleGraph 12).Adj 1 i → i=0 ∨ i=2 := by decide
  rcases hfinite i hadj with rfl | rfl
  · exact h0 hi.symm
  · exact h2 hi.symm
private theorem exists_middle_third_neighbor {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (A : (cycleGraph 12).Copy G) :
    ∃ w, G.Adj (A 1) w ∧ w≠A 0 ∧ w≠A 2 := by
  classical
  have h02 : A 0≠A 2 := fun h => (by decide : (0 : Fin 12)≠2) (A.injective h)
  by_contra hn
  have hsub : G.neighborFinset (A 1) ⊆ ({A 0,A 2} : Finset V) := by
    intro w hw
    have hw' : w=A 0 ∨ w=A 2 := by
      by_contra h
      have hh := not_or.mp h
      exact hn ⟨w,(G.mem_neighborFinset _ _).mp hw,hh.1,hh.2⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hw'
  have hle := Finset.card_le_card hsub
  have hc : (G.neighborFinset (A 1)).card=3 := hdeg (A 1)
  have hd : ({A 0,A 2} : Finset V).card=2 := by simp [h02]
  omega
private def initialRealize {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G) (w : V) (u : Fin 22) : V :=
  if h : u.val<12 then A ⟨u.val,h⟩
  else if h : u.val<21 then B ⟨u.val-9,by omega⟩ else w
private theorem initialRealize_A {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G) (w : V) (i : Fin 12) :
    initialRealize A B w (initialAIndex i)=A i := by
  simp [initialRealize,initialAIndex,i.isLt]
private theorem initialRealize_B {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G) (w : V)
    (heq : ∀ i : Fin 12, i.val≤2 → A i=B i) (i : Fin 12) :
    initialRealize A B w (initialBIndex i)=B i := by
  by_cases hi : i.val≤2
  · simpa only [initialBIndex,if_pos hi,initialAIndex] using
      (initialRealize_A A B w i).trans (heq i hi)
  · have hi12 : ¬ i.val+9<12 := by omega
    have hi21 : i.val+9<21 := by omega
    simp [initialBIndex,hi,initialRealize,hi12,hi21]
private theorem initialRealize_w {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G) (w : V) :
    initialRealize A B w 21=w := by simp [initialRealize]
private theorem initialRealize_cases {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G) (w : V)
    (heq : ∀ i : Fin 12, i.val≤2 → A i=B i) (u : Fin 22) :
    (∃ i : Fin 12, u=initialAIndex i ∧ initialRealize A B w u=A i) ∨
    (∃ i : Fin 12, 2 < i.val ∧ u=initialBIndex i ∧ initialRealize A B w u=B i) ∨
    (u=21 ∧ initialRealize A B w u=w) := by
  by_cases h12 : u.val<12
  · left
    refine ⟨⟨u.val,h12⟩,rfl,?_⟩
    exact initialRealize_A A B w ⟨u.val,h12⟩
  · by_cases h21 : u.val<21
    · right; left
      let i : Fin 12 := ⟨u.val-9,by omega⟩
      have hi : 2 < i.val := by dsimp [i]; omega
      have hu : u=initialBIndex i := by
        apply Fin.ext
        simp only [initialBIndex,if_neg (by omega : ¬ i.val≤2)]
        dsimp [i]
        omega
      exact ⟨i,hi,hu,hu ▸ initialRealize_B A B w heq i⟩
    · right; right
      have hu : u=21 := Fin.ext (by have := u.isLt; omega)
      exact ⟨hu,hu ▸ initialRealize_w A B w⟩
private theorem initialRealize_inj {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G) (w : V)
    (hmem : ∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2)
    (heq : ∀ i : Fin 12, i.val≤2 → A i=B i)
    (hwA : w∉Set.range A) (hwB : w∉Set.range B) :
    Injective (initialRealize A B w) := by
  intro u v huv
  rcases initialRealize_cases A B w heq u with ⟨i,rfl,hi⟩ | ⟨i,hi2,rfl,hi⟩ | ⟨rfl,hi⟩
  · rcases initialRealize_cases A B w heq v with ⟨j,rfl,hj⟩ | ⟨j,hj2,rfl,hj⟩ | ⟨rfl,hj⟩
    · exact congrArg initialAIndex (A.injective (hi.symm.trans (huv.trans hj)))
    · have hij : A i=B j := hi.symm.trans (huv.trans hj)
      have hi2 := (hmem i).mp ⟨j,hij.symm⟩
      have he : i=j := B.injective ((heq i hi2).symm.trans hij)
      subst j
      omega
    · exact False.elim (hwA ⟨i,hi.symm.trans (huv.trans hj)⟩)
  · rcases initialRealize_cases A B w heq v with ⟨j,rfl,hj⟩ | ⟨j,hj2,rfl,hj⟩ | ⟨rfl,hj⟩
    · have hij : A j=B i := (hi.symm.trans (huv.trans hj)).symm
      have hj2 := (hmem j).mp ⟨i,hij.symm⟩
      have he : j=i := B.injective ((heq j hj2).symm.trans hij)
      subst j
      omega
    · exact congrArg initialBIndex (B.injective (hi.symm.trans (huv.trans hj)))
    · exact False.elim (hwB ⟨i,hi.symm.trans (huv.trans hj)⟩)
  · rcases initialRealize_cases A B w heq v with ⟨j,rfl,hj⟩ | ⟨j,hj2,rfl,hj⟩ | ⟨rfl,hj⟩
    · exact False.elim (hwA ⟨j,(hi.symm.trans (huv.trans hj)).symm⟩)
    · exact False.elim (hwB ⟨j,(hi.symm.trans (huv.trans hj)).symm⟩)
    · rfl
private theorem initialRealize_direct_edge {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G) (w : V)
    (heq : ∀ i : Fin 12, i.val≤2 → A i=B i) (hw : G.Adj (A 1) w)
    (u v : Fin 22) (h : (u.val,v.val)∈initialThetaTwoEdges) :
    G.Adj (initialRealize A B w u) (initialRealize A B w v) := by
  simp only [initialThetaTwoEdges,List.mem_append,List.mem_singleton] at h
  rcases h with (h | h) | h
  · obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    have hu : u=initialAIndex i := Fin.ext (congrArg Prod.fst hi).symm
    have hv : v=initialAIndex (i+1) := Fin.ext (congrArg Prod.snd hi).symm
    rw [hu,hv,initialRealize_A,initialRealize_A]
    exact A.toHom.map_rel' (by decide +revert)
  · obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    have hu : u=initialBIndex i := Fin.ext (congrArg Prod.fst hi).symm
    have hv : v=initialBIndex (i+1) := Fin.ext (congrArg Prod.snd hi).symm
    rw [hu,hv,initialRealize_B A B w heq,initialRealize_B A B w heq]
    exact B.toHom.map_rel' (by decide +revert)
  · have hu : u=1 := Fin.ext (congrArg Prod.fst h)
    have hv : v=21 := Fin.ext (congrArg Prod.snd h)
    subst u; subst v
    simpa only [show (1 : Fin 22)=initialAIndex 1 from rfl,
      initialRealize_A,initialRealize_w] using hw
theorem initialThetaTwo_copy {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (htheta : DodecagonTheta.CleanTheta G 2) :
    Nonempty (initialThetaTwoGraph.Copy G) := by
  classical
  obtain ⟨A,B,hmem,heq⟩ := htheta
  obtain ⟨w,hw,hw0,hw2⟩ := exists_middle_third_neighbor G hdeg A
  have hwA : w∉Set.range A := third_neighbor_not_on_cycle hmin A hw hw0 hw2
  have hwB : w∉Set.range B := third_neighbor_not_on_cycle hmin B
    (by rw [←heq 1 (by decide)]; exact hw)
    (by rw [←heq 0 (by decide)]; exact hw0)
    (by rw [←heq 2 (by decide)]; exact hw2)
  refine ⟨{
    toHom := {
      toFun := initialRealize A B w
      map_rel' := ?_
    }
    injective' := initialRealize_inj A B w hmem heq hwA hwB
  }⟩
  intro u v huv
  rcases (show u≠v ∧ ((u.val,v.val)∈initialThetaTwoEdges ∨
    (v.val,u.val)∈initialThetaTwoEdges) from huv).2 with h | h
  · exact initialRealize_direct_edge A B w heq hw u v h
  · exact (initialRealize_direct_edge A B w heq hw v u h).symm
def initialSwap (u : Fin 22) : Fin 22 :=
  if u.val≤2 then u
  else if h : u.val<12 then ⟨u.val+9,by omega⟩
  else if h : u.val<21 then ⟨u.val-9,by omega⟩ else u
private theorem initialSwap_inj : Injective initialSwap := by decide
private theorem initialSwap_adj : ∀ u v : Fin 22,
    initialThetaTwoGraph.Adj u v →
      initialThetaTwoGraph.Adj (initialSwap u) (initialSwap v) := by decide
def initialSwapCopy : initialThetaTwoGraph.Copy initialThetaTwoGraph where
  toHom := {
    toFun := initialSwap
    map_rel' := initialSwap_adj _ _
  }
  injective' := initialSwap_inj
theorem initialThetaTwo_normalized {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (htheta : DodecagonTheta.CleanTheta G 2)
    (hcover : FullTurnCoverage G) :
    ∃ f : initialThetaTwoGraph.Copy G, ∃ C : (cycleGraph 12).Copy G,
      C 0=f 0 ∧ C 1=f 1 ∧ C 2=f 21 ∧ C 11=f 11 := by
  classical
  obtain ⟨f⟩ := initialThetaTwo_copy G hdeg hmin htheta
  obtain ⟨C,h0,h1,h2⟩ := hcover (f 0) (f 1) (f 21)
    (f.toHom.map_rel' (by decide)) (f.toHom.map_rel' (by decide))
    (fun h => (by decide : (0 : Fin 22)≠21) (f.injective h))
  have hN : G.neighborFinset (f 0)={f 1,f 11,f 20} := by
    apply ThetaTwoCoverage.neighborFinset_of_three hdeg
    · exact f.toHom.map_rel' (by decide)
    · exact f.toHom.map_rel' (by decide)
    · exact f.toHom.map_rel' (by decide)
    · intro h; exact (by decide : (1 : Fin 22)≠11) (f.injective h)
    · intro h; exact (by decide : (1 : Fin 22)≠20) (f.injective h)
    · intro h; exact (by decide : (11 : Fin 22)≠20) (f.injective h)
  have hm : C 11∈G.neighborFinset (f 0) := by
    apply (G.mem_neighborFinset _ _).mpr
    rw [←h0]
    exact C.toHom.map_rel' (by decide)
  rw [hN] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with hm | hm | hm
  · have he : (11 : Fin 12)=1 := C.injective (hm.trans h1.symm)
    exact False.elim ((by decide : (11 : Fin 12)≠1) he)
  · exact ⟨f,C,h0,h1,h2,hm⟩
  · refine ⟨f.comp initialSwapCopy,C,?_,?_,?_,?_⟩
    · change C 0=f (initialSwap 0)
      simpa [initialSwap] using h0
    · change C 1=f (initialSwap 1)
      simpa [initialSwap] using h1
    · change C 2=f (initialSwap 21)
      simpa [initialSwap] using h2
    · change C 11=f (initialSwap 11)
      simpa [initialSwap] using hm
theorem initial_named_faces_cover : ∀ u : Fin 22,
    (∃ i : Fin 12, initialA i=u) ∨ (∃ i : Fin 12, initialB i=u) ∨ u=21 := by
  decide
theorem initial_turn_missing_A :
    ¬ ((0 : Fin 22)∈Set.range initialA ∧ (1 : Fin 22)∈Set.range initialA ∧
      (21 : Fin 22)∈Set.range initialA) := by decide
theorem initial_turn_missing_B :
    ¬ ((0 : Fin 22)∈Set.range initialB ∧ (1 : Fin 22)∈Set.range initialB ∧
      (21 : Fin 22)∈Set.range initialB) := by decide
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
def initialFaceFunctions : List (Fin 12 → Fin 22) := [initialA,initialB]
def initialRootAssignment (i : Fin 12) : Option (Fin 22) :=
  if i=0 then some 0 else if i=1 then some 1 else if i=2 then some 21
  else if i=11 then some 11 else none
theorem initial_faces_and_forced_cover :
    supportAfter (assignmentSupport initialRootAssignment) initialFaceFunctions=Finset.univ := by
  decide
theorem initialThetaTwo_enumerated_extension {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (htheta : DodecagonTheta.CleanTheta G 2)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hn3 : ¬ DodecagonTheta.CleanTheta G 3)
    (hn5 : ¬ DodecagonTheta.CleanTheta G 5)
    (hcover : FullTurnCoverage G) :
    ∃ f : initialThetaTwoGraph.Copy G, ∃ E : (cycleGraph 12).Copy G,
      ∃ contact : Fin 12 → Option (Fin 22),
      ExactContacts f E contact ∧
      Fits contact (assignmentSupport initialRootAssignment) initialRootAssignment ∧
      (∀ A∈initialFaceFunctions, ∃ p : OverlapPattern,
        ∀ i j, contact i=some (A j) ↔ OverlapRel p i j) ∧
      (Finset.univ,contact)∈enumerateStates (fun _ => true)
        (assignmentSupport initialRootAssignment) initialRootAssignment initialFaceFunctions := by
  obtain ⟨f,E,h0,h1,h2,h11⟩ := initialThetaTwo_normalized G hdeg hmin htheta hcover
  obtain ⟨contact,hc⟩ := exists_exactContacts f.injective E
  have hfit : Fits contact (assignmentSupport initialRootAssignment) initialRootAssignment := by
    apply fits_of_extends (exactContacts_oldInjective E.injective hc)
    intro i u hi
    apply (hc i u).mpr
    fin_cases i <;> simp_all [initialRootAssignment]
  have hpattern (D : (cycleGraph 12).Copy initialThetaTwoGraph)
      (h21 : (21 : Fin 22)∉Set.range D) :
      ∃ p : OverlapPattern, ∀ i j, contact i=some (D j) ↔ OverlapRel p i j := by
    have hne : Set.range E≠Set.range (f.comp D) := by
      intro he
      have hm : E 2∈Set.range E := ⟨2,rfl⟩
      rw [h2,he] at hm
      obtain ⟨j,hj⟩ := hm
      exact h21 ⟨j,f.injective hj⟩
    exact exactContacts_overlapPattern (fun v => (hdeg v).le)
      hmin h16 hn3 hn5 f E hc D hne
  have hp : ∀ A∈initialFaceFunctions, ∃ p : OverlapPattern,
      ∀ i j, contact i=some (A j) ↔ OverlapRel p i j := by
    intro A hA
    simp [initialFaceFunctions] at hA
    rcases hA with rfl | rfl
    · exact hpattern initialA (by decide)
    · exact hpattern initialB (by decide)
  refine ⟨f,E,contact,hc,hfit,hp,?_⟩
  apply unpruned_enumeration_complete contact initialFaceFunctions ?_ hp
    (assignmentSupport initialRootAssignment) initialRootAssignment hfit initial_faces_and_forced_cover
  intro A hA
  simp [initialFaceFunctions] at hA
  rcases hA with rfl | rfl
  · exact initialA.injective
  · exact initialB.injective
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
def patchFaceFunction (p : RawPatchData) (hp : PatchPositive p)
    (c : List ℕ) (i : Fin 12) : Fin p.target.vertexCount :=
  boundedLabels p.target.vertexCount hp.1 (codeAt c i)
def patchFaceFunctions (p : RawPatchData) (hp : PatchPositive p) :
    List (Fin 12 → Fin p.target.vertexCount) := p.faces.map (patchFaceFunction p hp)
def patchRootAssignment (p : RawPatchData) (hp : PatchPositive p)
    (i : Fin 12) : Option (Fin p.target.vertexCount) :=
  if i=0 then some (boundedLabels p.target.vertexCount hp.1 p.turn.1)
  else if i=1 then some (boundedLabels p.target.vertexCount hp.1 p.turn.2.1)
  else if i=2 then some (boundedLabels p.target.vertexCount hp.1 p.turn.2.2)
  else none
theorem patchFaceFunctions_injective (p : RawPatchData) (hp : PatchPositive p)
    (A : Fin 12 → Fin p.target.vertexCount) (hA : A∈patchFaceFunctions p hp) :
    Injective A := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hA
  exact (patchFaceCopy p hp c hc).injective
private theorem mem_supportAfter_of_initial {U : Type*} [DecidableEq U]
    {S : Finset U} (faces : List (Fin 12 → U)) {u : U} (hu : u∈S) :
    u∈supportAfter S faces := by
  induction faces generalizing S with
  | nil => exact hu
  | cons A rest ih => exact ih (Finset.mem_union_left _ hu)
private theorem mem_supportAfter_of_face {U : Type*} [DecidableEq U]
    (S : Finset U) {faces : List (Fin 12 → U)} {A : Fin 12 → U}
    (hA : A∈faces) {u : U} (hu : u∈cycleSupport A) :
    u∈supportAfter S faces := by
  induction faces generalizing S with
  | nil => simp at hA
  | cons B rest ih =>
    rcases List.mem_cons.mp hA with hA | hA
    · subst A
      exact mem_supportAfter_of_initial rest (Finset.mem_union_right _ hu)
    · exact ih (S∪cycleSupport B) hA
theorem patchFaceFunctions_cover (p : RawPatchData) (hp : PatchPositive p) :
    supportAfter (assignmentSupport (patchRootAssignment p hp))
      (patchFaceFunctions p hp)=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro u
  obtain ⟨c,hc,i,hi⟩ := patchFaces_cover p hp u
  apply mem_supportAfter_of_face _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  apply Finset.mem_image.mpr
  exact ⟨i,Finset.mem_univ _,hi⟩
theorem rawPatch_extend_at_turn {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hn3 : ¬ DodecagonTheta.CleanTheta G 3)
    (hn5 : ¬ DodecagonTheta.CleanTheta G 5)
    (hcover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ E : (cycleGraph 12).Copy G, ∃ contact : Fin 12 → Option (Fin p.target.vertexCount),
      ExactContacts f E contact ∧
      Fits contact (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp) ∧
      (∀ A∈patchFaceFunctions p hp, ∃ pattern : OverlapPattern,
        ∀ i j, contact i=some (A j) ↔ OverlapRel pattern i j) ∧
      E 0=f (boundedLabels p.target.vertexCount hp.1 p.turn.1) ∧
      E 1=f (boundedLabels p.target.vertexCount hp.1 p.turn.2.1) ∧
      E 2=f (boundedLabels p.target.vertexCount hp.1 p.turn.2.2) := by
  classical
  let K := {c : List ℕ // c∈p.faces}
  let A : K → (cycleGraph 12).Copy (natEdgeGraph p.target.vertexCount p.target.edges) :=
    fun c => patchFaceCopy p hp c.val c.property
  obtain ⟨hxv,hvy,hxy⟩ := patchTurn_adjacent p hp
  obtain ⟨E,contact,patterns,h0,h1,h2,hc,hc0,hc1,hc2,hpatterns,_⟩ :=
    extend_at_turn hdeg hmin h16 hn3 hn5 hcover f A
      (boundedLabels p.target.vertexCount hp.1 p.turn.1)
      (boundedLabels p.target.vertexCount hp.1 p.turn.2.1)
      (boundedLabels p.target.vertexCount hp.1 p.turn.2.2) hxv hvy hxy
      (fun c => patchFace_missing_support p hp c.val c.property)
  refine ⟨E,contact,hc,?_,?_,h0,h1,h2⟩
  · apply fits_of_extends (exactContacts_oldInjective E.injective hc)
    intro i u hi
    by_cases hi0 : i=0
    · subst i
      have hu : boundedLabels p.target.vertexCount hp.1 p.turn.1=u := by
        simpa [patchRootAssignment] using hi
      subst u
      exact hc0
    · by_cases hi1 : i=1
      · subst i
        have hu : boundedLabels p.target.vertexCount hp.1 p.turn.2.1=u := by
          simpa [patchRootAssignment] using hi
        subst u
        exact hc1
      · by_cases hi2 : i=2
        · subst i
          have hu : boundedLabels p.target.vertexCount hp.1 p.turn.2.2=u := by
            simpa [patchRootAssignment] using hi
          subst u
          exact hc2
        · simp [patchRootAssignment,hi0,hi1,hi2] at hi
  · intro B hB
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hB
    exact ⟨patterns ⟨c,hc⟩,hpatterns ⟨c,hc⟩⟩
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
theorem old_path_agrees_with_cycle_path {U V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    {u v : U} {i j : Fin 12} (p : H.Walk u v) (q : (cycleGraph 12).Walk i j)
    (hp : p.IsPath) (hq : q.IsPath) (hi : E i=f u) (hj : E j=f v)
    (hsmall : p.length+q.length<12) :
    p.length=q.length ∧ ∀ k : ℕ, f (p.getVert k)=E (q.getVert k) := by
  let P := (p.map f.toHom).copy hi.symm hj.symm
  let Q := q.map E.toHom
  have hP : P.IsPath := by
    simpa only [P, Walk.isPath_copy] using
      (Walk.isPath_map_iff_of_injective f.injective).mpr hp
  have hQ : Q.IsPath :=
    (Walk.isPath_map_iff_of_injective E.injective).mpr hq
  have heq : P=Q := CubicDodecagonIntersection.paths_eq_of_add_lt_girth hmin hP hQ
    (by simpa [P,Q] using hsmall)
  constructor
  · have hh := congrArg Walk.length heq
    simpa [P,Q] using hh
  · intro k
    have hh := congrArg (fun r : G.Walk (E i) (E j) => r.getVert k) heq
    change f.toHom (p.getVert k)=E.toHom (q.getVert k)
    simpa only [P,Q,Walk.getVert_copy,Walk.getVert_map] using hh
def forwardArc (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s+(d : Fin 12))
  | 0 => Walk.nil.copy rfl (by simp)
  | d+1 => (forwardArc s d).concat (by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using
        DodecagonTheta.step_adj (s+(d : Fin 12)))
@[simp] theorem forwardArc_length (s : Fin 12) (d : ℕ) : (forwardArc s d).length=d := by
  induction d with
  | zero => simp [forwardArc]
  | succ d ih => simp [forwardArc,ih]
set_option maxRecDepth 100000 in
theorem forwardArc_isPath : ∀ s : Fin 12, ∀ d : Fin 7, (forwardArc s d.val).IsPath := by
  intro s d
  rw [Walk.isPath_def]
  have hfinite : ∀ s : Fin 12, ∀ d : Fin 7, (forwardArc s d.val).support.Nodup := by decide
  exact hfinite s d
set_option maxRecDepth 100000 in
theorem forwardArc_getVert : ∀ s : Fin 12, ∀ d k : Fin 7, k.val≤d.val →
    (forwardArc s d.val).getVert k.val=s+(k.val : Fin 12) := by decide
theorem short_arc_metric_constraint {U V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    {u v : U} (i : Fin 12) (d : Fin 7) (p : H.Walk u v) (hp : p.IsPath)
    (hi : E i=f u) (hj : E (i+(d.val : Fin 12))=f v)
    (hsmall : p.length+d.val<12) :
    p.length=d.val ∧ ∀ k : Fin 7, k.val≤d.val →
      f (p.getVert k.val)=E (i+(k.val : Fin 12)) := by
  have hh := old_path_agrees_with_cycle_path hmin f E p (forwardArc i d.val) hp
    (forwardArc_isPath i d) hi hj (by simpa using hsmall)
  refine ⟨by simpa using hh.1,?_⟩
  intro k hk
  simpa only [forwardArc_getVert i d k hk] using hh.2 k.val
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
section Degree
variable {U : Type*} [DecidableEq U]
def optionSet : Option U → Finset U
  | none => ∅
  | some u => {u}
omit [DecidableEq U] in
theorem mem_optionSet (u : U) (o : Option U) : u∈optionSet o ↔ o=some u := by
  cases o <;> simp [optionSet,eq_comm]
def localNeighbors (neighbors : U → Finset U) (m : Fin 12 → Option U)
    (i : Fin 12) (u : U) : Finset U :=
  neighbors u ∪ optionSet (m (i+11)) ∪ optionSet (m (i+1))
def degreePruneBool (neighbors : U → Finset U) (m : Fin 12 → Option U) : Bool :=
  (List.finRange 12).all (fun i => match m i with
    | none => true
    | some u => decide ((localNeighbors neighbors m i u).card≤3))
theorem degreePruneBool_sound {V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (neighbors : U → Finset U) (hneighbors : ∀ u v, v∈neighbors u → H.Adj u v)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact m : Fin 12 → Option U}
    (hc : ExactContacts f E contact) {S : Finset U} (hm : Fits contact S m) :
    degreePruneBool neighbors m=true := by
  apply List.all_eq_true.mpr
  intro i _
  cases hi : m i with
  | none => rfl
  | some u =>
    simp only [decide_eq_true_eq]
    have hEi : E i=f u := (hc i u).mp (hm.forced hi)
    have hadj (v : U) (hv : v∈localNeighbors neighbors m i u) : G.Adj (f u) (f v) := by
      rcases Finset.mem_union.mp hv with hv | hv
      · rcases Finset.mem_union.mp hv with hv | hv
        · exact f.toHom.map_rel' (hneighbors u v hv)
        · have hprev := (mem_optionSet v _).mp hv
          have hEp := (hc (i+11) v).mp (hm.forced hprev)
          have ha : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+11) := by decide
          have hh := E.toHom.map_rel' (ha i)
          change G.Adj (E i) (E (i+11)) at hh
          rwa [hEi,hEp] at hh
      · have hnext := (mem_optionSet v _).mp hv
        have hEn := (hc (i+1) v).mp (hm.forced hnext)
        have hh := E.toHom.map_rel' (DodecagonTheta.step_adj i)
        change G.Adj (E i) (E (i+1)) at hh
        rwa [hEi,hEn] at hh
    let e : U ↪ V := ⟨f,f.injective⟩
    have hsub : (localNeighbors neighbors m i u).map e ⊆ G.neighborFinset (f u) := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
      exact (G.mem_neighborFinset _ _).mpr (hadj v hv)
    have hcard : (localNeighbors neighbors m i u).card≤G.degree (f u) := by
      change _≤(G.neighborFinset (f u)).card
      simpa only [Finset.card_map] using Finset.card_le_card hsub
    exact hcard.trans (hdeg (f u))
end Degree
section Paths
variable {U : Type*}
def OldPathValid (H : SimpleGraph U) (u v : U) (p : List U) : Prop :=
  p.head?=some u ∧ p.getLast?=some v ∧ p.Nodup ∧ p.IsChain H.Adj
instance [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj] (u v : U) (p : List U) :
    Decidable (OldPathValid H u v p) := by
  unfold OldPathValid
  infer_instance
def oldPathFromValid (H : SimpleGraph U) (u v : U) (p : List U)
    (hp : OldPathValid H u v p) : H.Walk u v := by
  have hne : p≠[] := by intro he; simp [OldPathValid,he] at hp
  have hhead : p.head hne=u := (List.head_eq_iff_head?_eq_some hne).mpr hp.1
  have hlast : p.getLast hne=v := (List.getLast_eq_iff_getLast?_eq_some hne).mpr hp.2.1
  exact (Walk.ofSupport p hne hp.2.2.2).copy hhead hlast
theorem oldPathFromValid_support (H : SimpleGraph U) (u v : U) (p : List U)
    (hp : OldPathValid H u v p) : (oldPathFromValid H u v p hp).support=p := by
  simp [oldPathFromValid]
theorem oldPathFromValid_length (H : SimpleGraph U) (u v : U) (p : List U)
    (hp : OldPathValid H u v p) : (oldPathFromValid H u v p hp).length=p.length-1 := by
  simp [oldPathFromValid]
theorem oldPathFromValid_isPath (H : SimpleGraph U) (u v : U) (p : List U)
    (hp : OldPathValid H u v p) : (oldPathFromValid H u v p hp).IsPath := by
  apply Walk.IsPath.mk'
  rw [oldPathFromValid_support]
  exact hp.2.2.1
theorem oldPathFromValid_getVert (H : SimpleGraph U) (u v : U) (p : List U)
    (hp : OldPathValid H u v p) (k : ℕ) :
    (oldPathFromValid H u v p hp).getVert k=p.getD k v := by
  rw [Walk.getVert_eq_getD_support,oldPathFromValid_support]
def OracleEntryValid (H : SimpleGraph U) (u v : U) : Option (List U) → Prop
  | none => True
  | some p => OldPathValid H u v p
instance [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj] (u v : U) (p : Option (List U)) :
    Decidable (OracleEntryValid H u v p) := by
  cases p <;> unfold OracleEntryValid <;> infer_instance
def OracleValid (H : SimpleGraph U) (oracle : U → U → Option (List U)) : Prop :=
  ∀ u v, OracleEntryValid H u v (oracle u v)
instance [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj]
    (oracle : U → U → Option (List U)) : Decidable (OracleValid H oracle) := by
  unfold OracleValid
  infer_instance
theorem valid_of_oracle {H : SimpleGraph U} {oracle : U → U → Option (List U)}
    (h : OracleValid H oracle) {u v : U} {p : List U} (hp : oracle u v=some p) :
    OldPathValid H u v p := by
  have hh := h u v
  simpa only [hp,OracleEntryValid] using hh
def traceOldPath [DecidableEq U] (hop : U → U → Option U) (target : U) : ℕ → U → Option (List U)
  | fuel,u => if u=target then some [u] else
      match fuel with
      | 0 => none
      | fuel+1 => do
          let w ← hop u target
          let tail ← traceOldPath hop target fuel w
          pure (u::tail)
def hintOracle [DecidableEq U] (hop : U → U → Option U) (u v : U) : Option (List U) :=
  traceOldPath hop v 11 u
end Paths
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
section Metric
variable {U : Type*} [DecidableEq U]
def metricPairBool (oracle : U → U → Option (List U)) (m : Fin 12 → Option U)
    (i j : Fin 12) : Bool :=
  match m i,m j with
  | some u,some v =>
    let d := (j-i).val
    if d≤6 then
      match oracle u v with
      | none => true
      | some p => if p.length-1+d<12 then
          decide (p.length-1=d) && (List.finRange 7).all (fun k =>
            if k.val≤d then
              match m (i+(k.val : Fin 12)) with
              | none => true
              | some w => decide (p.getD k.val v=w)
            else true)
        else true
    else true
  | _,_ => true
def metricPruneBool (oracle : U → U → Option (List U)) (m : Fin 12 → Option U) : Bool :=
  (List.finRange 12).all (fun i => (List.finRange 12).all (fun j => metricPairBool oracle m i j))
theorem metricPairBool_sound {V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (oracle : U → U → Option (List U)) (horacle : OracleValid H oracle)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact m : Fin 12 → Option U}
    (hc : ExactContacts f E contact) {S : Finset U} (hm : Fits contact S m) (i j : Fin 12) :
    metricPairBool oracle m i j=true := by
  cases hi : m i with
  | none => simp [metricPairBool,hi]
  | some u =>
    cases hj : m j with
    | none => simp [metricPairBool,hj]
    | some v =>
      by_cases hd : (j-i).val≤6
      · cases ho : oracle u v with
        | none => simp [metricPairBool,hi,hj,hd,ho]
        | some p =>
          by_cases hs : p.length-1+(j-i).val<12
          · have hp := valid_of_oracle horacle ho
            let q := oldPathFromValid H u v p hp
            let d : Fin 7 := ⟨(j-i).val,by omega⟩
            have hEi : E i=f u := (hc i u).mp (hm.forced hi)
            have hEj : E (i+(d.val : Fin 12))=f v := by
              have hcancel : ∀ i j : Fin 12, i+((j-i).val : Fin 12)=j := by decide
              rw [show i+(d.val : Fin 12)=j from hcancel i j]
              exact (hc j v).mp (hm.forced hj)
            have hsmall : q.length+d.val<12 := by
              simpa only [q,oldPathFromValid_length,d] using hs
            have hmetric := short_arc_metric_constraint hmin f E i d q
              (oldPathFromValid_isPath H u v p hp) hEi hEj hsmall
            have hlength : p.length-1=(j-i).val := by
              simpa only [q,oldPathFromValid_length,d] using hmetric.1
            simp only [metricPairBool,hi,hj,hd,ho,hs,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq]
            refine ⟨hlength,?_⟩
            apply List.all_eq_true.mpr
            intro k _
            by_cases hk : k.val≤(j-i).val
            · cases hw : m (i+(k.val : Fin 12)) with
              | none => simp [hk]
              | some w =>
                simp only [hk,↓reduceIte,decide_eq_true_eq]
                have hpoint := hmetric.2 k hk
                dsimp only [q] at hpoint
                rw [oldPathFromValid_getVert] at hpoint
                have hEk := (hc (i+(k.val : Fin 12)) w).mp (hm.forced hw)
                exact f.injective (hpoint.trans hEk)
            · simp [hk]
          · simp [metricPairBool,hi,hj,hd,ho,hs]
      · simp [metricPairBool,hi,hj,hd]
theorem metricPruneBool_sound {V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (oracle : U → U → Option (List U)) (horacle : OracleValid H oracle)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact m : Fin 12 → Option U}
    (hc : ExactContacts f E contact) {S : Finset U} (hm : Fits contact S m) :
    metricPruneBool oracle m=true := by
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  exact metricPairBool_sound hmin oracle horacle f E hc hm i j
end Metric
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def neighborHintsValid {U : Type*} (H : SimpleGraph U) (neighbors : U → Finset U) : Prop :=
  ∀ u v, v∈neighbors u → H.Adj u v
instance {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (neighbors : U → Finset U) : Decidable (neighborHintsValid H neighbors) := by
  unfold neighborHintsValid
  infer_instance
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def HopEntryAdjacent {U : Type*} (H : SimpleGraph U) (hop : U → U → Option U)
    (u v : U) : Prop :=
  match hop u v with
  | none => True
  | some w => u=v ∨ H.Adj u w
instance {U : Type*} [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj]
    (hop : U → U → Option U) (u v : U) : Decidable (HopEntryAdjacent H hop u v) := by
  unfold HopEntryAdjacent
  cases hop u v <;> infer_instance
theorem adjacent_hops_of_entries {U : Type*} (H : SimpleGraph U)
    (hop : U → U → Option U) (h : ∀u v, HopEntryAdjacent H hop u v) :
    ∀u v w,u≠v → hop u v=some w → H.Adj u w := by
  intro u v w hne hw
  have hh := h u v
  simp only [HopEntryAdjacent,hw] at hh
  exact hh.resolve_left hne
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
section DeterministicTrace
variable {U : Type*} [DecidableEq U]
variable (hop : U → U → Option U) (target : U)
theorem traceOldPath_at_target (fuel : ℕ) :
    traceOldPath hop target fuel target=some [target] := by
  cases fuel <;> simp [traceOldPath]
theorem traceOldPath_success_step {fuel : ℕ} {u : U} {p : List U}
    (hne : u≠target) (h : traceOldPath hop target fuel u=some p) :
    ∃ n w tail, fuel=n+1 ∧ hop u target=some w ∧
      traceOldPath hop target n w=some tail ∧ p=u::tail := by
  cases fuel with
  | zero => simp [traceOldPath,hne] at h
  | succ n =>
    rw [traceOldPath] at h
    simp only [if_neg hne] at h
    cases hw : hop u target with
    | none => simp [hw] at h
    | some w =>
      cases ht : traceOldPath hop target n w with
      | none => simp [hw,ht] at h
      | some tail =>
        have hp : u::tail=p := by simpa [hw,ht] using h
        exact ⟨n,w,tail,rfl,rfl,ht,hp.symm⟩
theorem traceOldPath_success_unique {fuel other : ℕ} {u : U} {p q : List U}
    (hp : traceOldPath hop target fuel u=some p)
    (hq : traceOldPath hop target other u=some q) : p=q := by
  induction fuel generalizing other u p q with
  | zero =>
    by_cases hu : u=target
    · subst u
      have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target 0).symm.trans hp)
      have hq' : [target]=q := Option.some.inj ((traceOldPath_at_target hop target other).symm.trans hq)
      exact hp'.symm.trans hq'
    · simp [traceOldPath,hu] at hp
  | succ fuel ih =>
    by_cases hu : u=target
    · subst u
      have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target (fuel+1)).symm.trans hp)
      have hq' : [target]=q := Option.some.inj ((traceOldPath_at_target hop target other).symm.trans hq)
      exact hp'.symm.trans hq'
    · obtain ⟨n,w,tail,hn,hw,ht,rfl⟩ := traceOldPath_success_step hop target hu hp
      have hn' : n=fuel := by omega
      subst n
      obtain ⟨m,z,rest,_,hz,hr,rfl⟩ := traceOldPath_success_step hop target hu hq
      have hwz : w=z := Option.some.inj (hw.symm.trans hz)
      subst z
      rw [ih ht hr]
theorem traceOldPath_member_success {fuel : ℕ} {u x : U} {p : List U}
    (hp : traceOldPath hop target fuel u=some p) (hx : x∈p) :
    ∃ n q, traceOldPath hop target n x=some q ∧ q.length≤p.length := by
  induction fuel generalizing u p x with
  | zero =>
    by_cases hu : u=target
    · subst u
      have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target 0).symm.trans hp)
      subst p
      have hx' : x=target := by simpa using hx
      subst x
      exact ⟨0,[target],traceOldPath_at_target hop target 0,le_rfl⟩
    · simp [traceOldPath,hu] at hp
  | succ fuel ih =>
    by_cases hu : u=target
    · subst u
      have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target (fuel+1)).symm.trans hp)
      subst p
      have hx' : x=target := by simpa using hx
      subst x
      exact ⟨0,[target],traceOldPath_at_target hop target 0,le_rfl⟩
    · obtain ⟨n,w,tail,hn,_,ht,rfl⟩ := traceOldPath_success_step hop target hu hp
      have hn' : n=fuel := by omega
      subst n
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨fuel+1,x::tail,hp,le_rfl⟩
      · obtain ⟨m,q,hq,hlen⟩ := ih ht hx
        exact ⟨m,q,hq,by simp only [List.length_cons]; omega⟩
theorem traceOldPath_success_nodup {fuel : ℕ} {u : U} {p : List U}
    (hp : traceOldPath hop target fuel u=some p) : p.Nodup := by
  induction fuel generalizing u p with
  | zero =>
    by_cases hu : u=target
    · subst u
      have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target 0).symm.trans hp)
      subst p
      simp
    · simp [traceOldPath,hu] at hp
  | succ fuel ih =>
    by_cases hu : u=target
    · subst u
      have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target (fuel+1)).symm.trans hp)
      subst p
      simp
    · obtain ⟨n,w,tail,hn,_,ht,rfl⟩ := traceOldPath_success_step hop target hu hp
      have hn' : n=fuel := by omega
      subst n
      apply List.nodup_cons.mpr
      refine ⟨?_,ih ht⟩
      intro huMem
      obtain ⟨m,q,hq,hlen⟩ := traceOldPath_member_success hop target ht huMem
      have he : u::tail=q := traceOldPath_success_unique hop target hp hq
      have hlen' := congrArg List.length he
      simp only [List.length_cons] at hlen'
      omega
theorem traceOldPath_valid_of_adjacent_hops (H : SimpleGraph U)
    (hadj : ∀ u v w, u≠v → hop u v=some w → H.Adj u w)
    {fuel : ℕ} {u : U} {p : List U}
    (hp : traceOldPath hop target fuel u=some p) : OldPathValid H u target p := by
  have hnodup : p.Nodup := traceOldPath_success_nodup hop target hp
  induction fuel generalizing u p with
  | zero =>
    by_cases hu : u=target
    · subst u
      have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target 0).symm.trans hp)
      subst p
      simp [OldPathValid]
    · simp [traceOldPath,hu] at hp
  | succ fuel ih =>
    by_cases hu : u=target
    · subst u
      have hp' : [target]=p := Option.some.inj ((traceOldPath_at_target hop target (fuel+1)).symm.trans hp)
      subst p
      simp [OldPathValid]
    · obtain ⟨n,w,tail,hn,hw,ht,rfl⟩ := traceOldPath_success_step hop target hu hp
      have hn' : n=fuel := by omega
      subst n
      have htail : OldPathValid H w target tail := ih ht (traceOldPath_success_nodup hop target ht)
      refine ⟨rfl,?_,hnodup,?_⟩
      · simp only [List.getLast?_cons,htail.2.1,Option.getD_some]
      · apply htail.2.2.2.cons
        intro y hy
        have hy' : w=y := by simpa only [htail.1,Option.mem_some_iff] using hy
        subst y
        exact hadj u target w hu hw
theorem hintOracle_valid_of_adjacent_hops (H : SimpleGraph U)
    (hadj : ∀ u v w, u≠v → hop u v=some w → H.Adj u w) :
    OracleValid H (hintOracle hop) := by
  intro u v
  cases hp : hintOracle hop u v with
  | none => trivial
  | some p =>
    exact traceOldPath_valid_of_adjacent_hops hop v H hadj hp
end DeterministicTrace
end FullTurnCertificate
namespace FullTurnCertificate
def LengthSummaryValid {U : Type*}
    (oracle : U → U → Option (List U)) (lengths : U → U → Option ℕ) : Prop :=
  ∀u v d, lengths u v=some d →
    ∃p, oracle u v=some p ∧ p.length-1=d
def lengthPairBool {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (m : Fin 12 → Option U) (i j : Fin 12) : Bool :=
  match m i,m j with
  | some u,some v =>
      let d := (j-i).val
      if d≤6 then
        match lengths u v with
        | none => true
        | some length => if length+d<12 then decide (length=d) else true
      else true
  | _,_ => true
def lengthPruneBool {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (m : Fin 12 → Option U) : Bool :=
  (List.finRange 12).all (fun i => (List.finRange 12).all (lengthPairBool lengths m i))
theorem lengthPairBool_of_metricPairBool {U : Type*} [DecidableEq U]
    (oracle : U → U → Option (List U)) (lengths : U → U → Option ℕ)
    (hsound : LengthSummaryValid oracle lengths) (m : Fin 12 → Option U) (i j : Fin 12)
    (h : metricPairBool oracle m i j=true) : lengthPairBool lengths m i j=true := by
  cases hi : m i with
  | none => simp [lengthPairBool,hi]
  | some u =>
    cases hj : m j with
    | none => simp [lengthPairBool,hi,hj]
    | some v =>
      by_cases hd : (j-i).val≤6
      · cases hl : lengths u v with
        | none => simp [lengthPairBool,hi,hj,hd,hl]
        | some length =>
          by_cases hs : length+(j-i).val<12
          · obtain ⟨p,hp,hlen⟩ := hsound u v length hl
            have hh : decide (length=(j-i).val)=true := by
              simp only [metricPairBool,hi,hj,hd,hp,hlen,hs,↓reduceIte,Bool.and_eq_true] at h
              exact h.1
            simpa only [lengthPairBool,hi,hj,hd,hl,hs,↓reduceIte] using hh
          · simp [lengthPairBool,hi,hj,hd,hl,hs]
      · simp [lengthPairBool,hi,hj,hd]
theorem lengthPruneBool_of_metricPruneBool {U : Type*} [DecidableEq U]
    (oracle : U → U → Option (List U)) (lengths : U → U → Option ℕ)
    (hsound : LengthSummaryValid oracle lengths) (m : Fin 12 → Option U)
    (h : metricPruneBool oracle m=true) : lengthPruneBool lengths m=true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  exact lengthPairBool_of_metricPairBool oracle lengths hsound m i j
    ((List.all_eq_true.mp ((List.all_eq_true.mp h) i hi)) j hj)
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
inductive LiteralLookup (α : Type*) where
  | leaf (value : α)
  | split (pivot : ℕ) (left right : LiteralLookup α)
def LiteralLookup.get {α : Type*} : LiteralLookup α → ℕ → α
  | .leaf value,_ => value
  | .split pivot left right,index =>
      if index<pivot then left.get index else right.get index
end FullTurnCertificate
namespace FullTurnCertificate
def packedLengthOracle {n : ℕ} (rows : LiteralLookup ℕ) (u v : Fin n) : Option ℕ :=
  let d := (rows.get u.val).shiftRight (4*v.val) % 16
  if d≤11 then some d else none
end FullTurnCertificate
namespace FullTurnCertificate
section Ranks
variable {U : Type*} [DecidableEq U]
def HopRankEntryValid (hop : U → U → Option U) (rank : U → U → Option ℕ)
    (u v : U) : Prop :=
  match rank u v with
  | none => True
  | some 0 => u=v
  | some (d+1) => d+1≤11 ∧ u≠v ∧
      match hop u v with
      | none => False
      | some w => rank w v=some d
instance (hop : U → U → Option U) (rank : U → U → Option ℕ) (u v : U) :
    Decidable (HopRankEntryValid hop rank u v) := by
  unfold HopRankEntryValid
  cases rank u v with
  | none => infer_instance
  | some d =>
    cases d with
    | zero => infer_instance
    | succ d => cases hop u v <;> infer_instance
def HopRankValid (hop : U → U → Option U) (rank : U → U → Option ℕ) : Prop :=
  ∀ u v, HopRankEntryValid hop rank u v
instance [Fintype U] (hop : U → U → Option U) (rank : U → U → Option ℕ) :
    Decidable (HopRankValid hop rank) := by
  unfold HopRankValid
  infer_instance
omit [DecidableEq U] in
theorem valid_rank_zero {hop : U → U → Option U} {rank : U → U → Option ℕ}
    (h : HopRankValid hop rank) {u v : U} (hr : rank u v=some 0) : u=v := by
  have hh := h u v
  simpa only [HopRankEntryValid,hr] using hh
omit [DecidableEq U] in
theorem valid_rank_succ {hop : U → U → Option U} {rank : U → U → Option ℕ}
    (h : HopRankValid hop rank) {u v : U} {d : ℕ}
    (hr : rank u v=some (d+1)) :
    d+1≤11 ∧ u≠v ∧ ∃ w, hop u v=some w ∧ rank w v=some d := by
  have hh := h u v
  simp only [HopRankEntryValid,hr] at hh
  refine ⟨hh.1,hh.2.1,?_⟩
  cases hw : hop u v with
  | none => simp only [hw] at hh; exact False.elim hh.2.2
  | some w => exact ⟨w,rfl,by simpa only [hw] using hh.2.2⟩
theorem traceOldPath_of_valid_rank (hop : U → U → Option U) (rank : U → U → Option ℕ)
    (h : HopRankValid hop rank) :
    ∀ d : ℕ, ∀ u v : U, ∀ fuel : ℕ, rank u v=some d → d≤fuel →
      ∃ p, traceOldPath hop v fuel u=some p ∧ p.length=d+1 := by
  intro d
  induction d with
  | zero =>
    intro u v fuel hr _
    have huv := valid_rank_zero h hr
    subst v
    refine ⟨[u],?_,rfl⟩
    cases fuel <;> simp [traceOldPath]
  | succ d ih =>
    intro u v fuel hr hf
    obtain ⟨_,hne,w,hw,hrw⟩ := valid_rank_succ h hr
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨p,hp,hlen⟩ := ih w v fuel hrw (by omega)
      refine ⟨u::p,?_,?_⟩
      · simp [traceOldPath,hne,hw,hp]
      · simp only [List.length_cons,hlen]
theorem hintOracle_length_of_valid_rank (hop : U → U → Option U)
    (rank : U → U → Option ℕ) (h : HopRankValid hop rank)
    (u v : U) (d : ℕ) (hr : rank u v=some d) :
    ∃ p, hintOracle hop u v=some p ∧ p.length-1=d := by
  have hd : d≤11 := by
    cases d with
    | zero => omega
    | succ d => exact (valid_rank_succ h hr).1
  obtain ⟨p,hp,hlen⟩ := traceOldPath_of_valid_rank hop rank h d u v 11 hr hd
  exact ⟨p,hp,by omega⟩
end Ranks
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def foldStates {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α) :
    List (PartialState (Fin n)) → α → Option α
  | [],input => some input
  | state::states,input => do
      let rest ← leaf state input
      foldStates leaf states rest
theorem foldStates_append {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (xs ys : List (PartialState (Fin n))) (input : α) :
    foldStates leaf (xs++ys) input =
      (foldStates leaf xs input).bind (foldStates leaf ys) := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,foldStates]
    cases h : leaf x input <;> simp [ih]
theorem foldStates_flatMap {n : ℕ} {α β : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (xs : List β) (f : β → List (PartialState (Fin n))) (input : α) :
    foldStates leaf (xs.flatMap f) input =
      xs.foldlM (fun tail x => foldStates leaf (f x) tail) input := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,foldStates_append,List.foldlM_cons]
    cases h : foldStates leaf (f x) input <;> simp [ih]
def foldEnumeration {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → α → Option α
  | [],input => if prune (S,m) then leaf (S,m) input else some input
  | A::rest,input => (candidatePatterns A m).foldlM (fun tail p =>
      let a := patternAssignment A p
      if Compatible S m (cycleSupport A) a then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m a
        if prune (nextS,nextM) then
          foldEnumeration leaf prune nextS nextM rest tail else some tail
      else some tail) input
theorem foldEnumeration_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldStates leaf (enumerateStates prune S m faces) input =
      foldEnumeration leaf prune S m faces input := by
  induction faces generalizing S m input with
  | nil =>
    simp only [enumerateStates,foldEnumeration]
    cases prune (S,m) <;> simp [foldStates]
  | cons A rest ih =>
    simp only [enumerateStates,foldEnumeration,foldStates_flatMap]
    congr 1
    funext tail p
    by_cases hc : Compatible S m (cycleSupport A) (patternAssignment A p)
    · simp only [if_pos hc]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _
    · simp only [if_neg hc,foldStates]
theorem evidence_of_foldStates_mem {n : ℕ} {α : Type*}
    {leaf : PartialState (Fin n) → α → Option α}
    {targets : List NextTarget} {edges : List (ℕ × ℕ)}
    (hleaf : ∀ state input rest, leaf state input=some rest →
      LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets)
    {states : List (PartialState (Fin n))} {input rest : α}
    (h : foldStates leaf states input=some rest) {state : PartialState (Fin n)}
    (hm : state∈states) : LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets := by
  induction states generalizing input with
  | nil => simp at hm
  | cons first states ih =>
    cases hl : leaf first input with
    | none => simp [foldStates,hl] at h
    | some tail =>
      have hs : foldStates leaf states tail=some rest := by
        simpa [foldStates,hl] using h
      rcases List.mem_cons.mp hm with he | hm
      · subst state
        exact hleaf first input tail hl
      · exact ih hs hm
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def lengthDegreePrune {U : Type*} [DecidableEq U]
    (neighbors : U → Finset U) (lengths : U → U → Option ℕ)
    (state : PartialState U) : Bool :=
  lengthPruneBool lengths state.2 && degreePruneBool neighbors state.2
theorem lengthDegreePrune_sound {U V : Type*} [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀v,G.degree v≤3)
    (hmin : ∀v (r : G.Walk v v),r.IsCycle → 12≤r.length)
    (neighbors : U → Finset U) (hn : ∀u v,v∈neighbors u → H.Adj u v)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (S : Finset U) (m : Fin 12 → Option U)
    (hm : Fits contact S m) : lengthDegreePrune neighbors lengths (S,m)=true := by
  simp only [lengthDegreePrune,Bool.and_eq_true]
  exact ⟨lengthPruneBool_of_metricPruneBool oracle lengths hl m
      (metricPruneBool_sound hmin oracle ho f E hc hm),
    degreePruneBool_sound hdeg neighbors hn f E hc hm⟩
def rawLengthEnumeration (p : RawPatchData) (hp : PatchPositive p)
    (neighbors : Fin p.target.vertexCount → Finset (Fin p.target.vertexCount))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ) :
    List (PartialState (Fin p.target.vertexCount)) :=
  enumerateStates (lengthDegreePrune neighbors lengths)
    (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp)
    (patchFaceFunctions p hp)
theorem raw_contact_mem_lengthEnumeration {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (neighbors : Fin p.target.vertexCount → Finset (Fin p.target.vertexCount))
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (hn : neighborHintsValid (natEdgeGraph p.target.vertexCount p.target.edges) neighbors)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃E : (cycleGraph 12).Copy G, ∃contact : Fin 12 → Option (Fin p.target.vertexCount),
      ExactContacts f E contact ∧ (Finset.univ,contact)∈rawLengthEnumeration p hp neighbors lengths := by
  obtain ⟨E,contact,hc,hm,hpatterns,_⟩ := rawPatch_extend_at_turn avoid.degree avoid.girth
    avoid.no16 avoid.noTheta3 avoid.noTheta5 cover p hp f
  refine ⟨E,contact,hc,?_⟩
  exact enumerateContacts_complete contact (lengthDegreePrune neighbors lengths)
    (fun S m hfit => lengthDegreePrune_sound avoid.degree avoid.girth
      neighbors hn oracle ho lengths hl f E hc S m hfit)
    (patchFaceFunctions p hp) (patchFaceFunctions_injective p hp) hpatterns
    (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp) hm
    (patchFaceFunctions_cover p hp)
theorem rawPatch_transitionWith_of_lengthFolded {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (neighbors : Fin p.target.vertexCount → Finset (Fin p.target.vertexCount))
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (hn : neighborHintsValid (natEdgeGraph p.target.vertexCount p.target.edges) neighbors)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths) (targets : List NextTarget) {α : Type*}
    (leaf : PartialState (Fin p.target.vertexCount) → α → Option α)
    (hleaf : ∀state input rest,leaf state input=some rest →
      LeafEvidence (extensionEdges p.target.edges (cycleLabel state.2)) targets)
    (input rest : α)
    (checked : foldEnumeration leaf (lengthDegreePrune neighbors lengths)
      (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp)
      (patchFaceFunctions p hp) input=some rest)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃index : ℕ, ∃target : NextTarget, targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm⟩ := raw_contact_mem_lengthEnumeration avoid cover p hp
    neighbors oracle lengths hn ho hl f
  have hfold : foldStates leaf (rawLengthEnumeration p hp neighbors lengths) input=some rest := by
    simpa only [rawLengthEnumeration,foldEnumeration_eq] using checked
  have he := evidence_of_foldStates_mem hleaf hfold hm
  obtain ⟨R⟩ := extension_edge_realization p.target.edges hp.2.1 f E hc
  exact next_of_leafEvidence R avoid he
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
inductive AssignmentTree (n : ℕ) where
  | node (assignment : Fin 12 → Option (Fin n)) (children : List (AssignmentTree n))
def AssignmentTree.assignment {n : ℕ} : AssignmentTree n → Fin 12 → Option (Fin n)
  | .node m _ => m
def AssignmentTree.children {n : ℕ} : AssignmentTree n → List (AssignmentTree n)
  | .node _ children => children
structure RefinementFace (n : ℕ) where
  support : Finset (Fin n)
  nextSupport : Finset (Fin n)
  face : Fin 12 → Fin n
def SupportPlanValid {n : ℕ} (S : Finset (Fin n)) : List (RefinementFace n) → Prop
  | [] => S=Finset.univ
  | F::rest => F.support=cycleSupport F.face ∧
      F.nextSupport=S∪F.support ∧ SupportPlanValid F.nextSupport rest
def assignmentEqBool {n : ℕ} (m a : Fin 12 → Option (Fin n)) : Bool :=
  (List.finRange 12).all (fun i => decide (m i=a i))
theorem assignmentEqBool_sound {n : ℕ} {m a : Fin 12 → Option (Fin n)}
    (h : assignmentEqBool m a=true) : m=a := by
  funext i
  exact of_decide_eq_true ((List.all_eq_true.mp h) i (by simp))
def checkRefinementChildren {n : ℕ} (prune : PartialState (Fin n) → Bool)
    (S : Finset (Fin n)) (m : Fin 12 → Option (Fin n)) (F : RefinementFace n) :
    List OverlapPattern → List (AssignmentTree n) → Bool
  | [],children => children.isEmpty
  | p::patterns,children =>
      let a := patternAssignment F.face p
      if Compatible S m F.support a then
        let next := mergeAssignment m a
        if prune (F.nextSupport,next) then
          match children with
          | [] => false
          | child::children => assignmentEqBool next child.assignment &&
              checkRefinementChildren prune S m F patterns children
        else checkRefinementChildren prune S m F patterns children
      else checkRefinementChildren prune S m F patterns children
theorem child_of_checked_refinement {n : ℕ} (prune : PartialState (Fin n) → Bool)
    (S : Finset (Fin n)) (m : Fin 12 → Option (Fin n)) (F : RefinementFace n)
    {patterns : List OverlapPattern} {children : List (AssignmentTree n)}
    (h : checkRefinementChildren prune S m F patterns children=true)
    {p : OverlapPattern} (hp : p∈patterns)
    (hc : Compatible S m F.support (patternAssignment F.face p))
    (hq : prune (F.nextSupport,mergeAssignment m (patternAssignment F.face p))=true) :
    ∃ child∈children, child.assignment=mergeAssignment m (patternAssignment F.face p) := by
  induction patterns generalizing children with
  | nil => simp at hp
  | cons q patterns ih =>
    by_cases hqc : Compatible S m F.support (patternAssignment F.face q)
    · cases hqp : prune (F.nextSupport,mergeAssignment m (patternAssignment F.face q)) with
      | false =>
        have hh : checkRefinementChildren prune S m F patterns children=true := by
          simpa [checkRefinementChildren,hqc,hqp] using h
        rcases List.mem_cons.mp hp with rfl | hp
        · simp [hqp] at hq
        · exact ih hh hp
      | true =>
        cases children with
        | nil => simp [checkRefinementChildren,hqc,hqp] at h
        | cons child children =>
          have hh : assignmentEqBool (mergeAssignment m (patternAssignment F.face q)) child.assignment=true ∧
              checkRefinementChildren prune S m F patterns children=true := by
            simpa [checkRefinementChildren,hqc,hqp] using h
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨child,List.mem_cons_self,(assignmentEqBool_sound hh.1).symm⟩
          · obtain ⟨next,hn,he⟩ := ih hh.2 hp
            exact ⟨next,List.mem_cons_of_mem _ hn,he⟩
    · have hh : checkRefinementChildren prune S m F patterns children=true := by
        simpa [checkRefinementChildren,hqc] using h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (hqc hc).elim
      · exact ih hh hp
def checkRefinementTree {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n)) :
    List (RefinementFace n) → AssignmentTree n → α → Option α
  | [],tree,input => if prune (S,tree.assignment) then leaf (S,tree.assignment) input else some input
  | F::rest,tree,input =>
      if checkRefinementChildren prune S tree.assignment F
          (candidatePatterns F.face tree.assignment) tree.children then
        tree.children.foldlM (fun tail child =>
          checkRefinementTree leaf prune F.nextSupport rest child tail) input
      else none
theorem success_of_foldlM_mem {α β : Type*} (f : α → β → Option α)
    {xs : List β} {input rest : α} (h : xs.foldlM f input=some rest)
    {x : β} (hx : x∈xs) : ∃ before after, f before x=some after := by
  induction xs generalizing input with
  | nil => simp at hx
  | cons first xs ih =>
    simp only [List.foldlM_cons] at h
    cases hf : f input first with
    | none => simp [hf] at h
    | some tail =>
      have hs : xs.foldlM f tail=some rest := by simpa [hf] using h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨input,tail,hf⟩
      · exact ih hs hx
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
instance {n : ℕ} (S : Finset (Fin n)) (faces : List (RefinementFace n)) :
    Decidable (SupportPlanValid S faces) := by
  induction faces generalizing S with
  | nil => unfold SupportPlanValid; infer_instance
  | cons F rest ih =>
    unfold SupportPlanValid
    have : Decidable (SupportPlanValid F.nextSupport rest) := ih _
    infer_instance
theorem evidence_of_checked_refinementTree {n : ℕ} {α : Type*}
    (edges : List (ℕ × ℕ)) (targets : List NextTarget)
    (contact : Fin 12 → Option (Fin n))
    (leaf : PartialState (Fin n) → α → Option α)
    (hleaf : ∀ state input rest, leaf state input=some rest →
      LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets)
    (prune : PartialState (Fin n) → Bool)
    (hprune : ∀ S m, Fits contact S m → prune (S,m)=true)
    (faces : List (RefinementFace n))
    (hinj : ∀F∈faces, Injective F.face)
    (hpatterns : ∀F∈faces, ∃p : OverlapPattern,
      ∀i j, contact i=some (F.face j) ↔ OverlapRel p i j)
    (S : Finset (Fin n)) (hvalid : SupportPlanValid S faces)
    (tree : AssignmentTree n) (hm : Fits contact S tree.assignment)
    {input rest : α} (checked : checkRefinementTree leaf prune S faces tree input=some rest) :
    LeafEvidence (extensionEdges edges (cycleLabel contact)) targets := by
  induction faces generalizing S tree input rest with
  | nil =>
    have hS : S=Finset.univ := hvalid
    have hp := hprune S tree.assignment hm
    have hleafChecked : leaf (S,tree.assignment) input=some rest := by
      simpa only [checkRefinementTree,hp,↓reduceIte] using checked
    have hfull : contact=tree.assignment := fits_univ_eq (hS ▸ hm)
    have he := hleaf (S,tree.assignment) input rest hleafChecked
    simpa only [hfull] using he
  | cons F faces ih =>
    obtain ⟨hT,hS,hvalidRest⟩ := hvalid
    have hcheck : checkRefinementChildren prune S tree.assignment F
        (candidatePatterns F.face tree.assignment) tree.children=true := by
      by_contra hf
      simp [checkRefinementTree,hf] at checked
    have hfold : tree.children.foldlM (fun tail child =>
        checkRefinementTree leaf prune F.nextSupport faces child tail) input=some rest := by
      simpa only [checkRefinementTree,hcheck,↓reduceIte] using checked
    obtain ⟨p,hp⟩ := hpatterns F List.mem_cons_self
    have hA := hinj F List.mem_cons_self
    have hfit : Fits contact F.support (patternAssignment F.face p) := by
      rw [hT]
      exact fits_of_overlapPattern hA p hp
    have hc := compatible_of_fits hm hfit
    have hnext : Fits contact F.nextSupport
        (mergeAssignment tree.assignment (patternAssignment F.face p)) := by
      rw [hS]
      exact merge_fits hm hfit
    have hpass := hprune F.nextSupport _ hnext
    have hmem : p∈candidatePatterns F.face tree.assignment := by
      exact mem_anchoredOverlapPatterns hm F.face p hp allOverlapPatterns
        (mem_allOverlapPatterns p) (findPatternAnchor F.face tree.assignment)
    obtain ⟨child,hchild,he⟩ := child_of_checked_refinement prune S tree.assignment F
      hcheck hmem hc hpass
    have hchildFit : Fits contact F.nextSupport child.assignment := by
      rw [he]
      exact hnext
    obtain ⟨before,after,hchildCheck⟩ := success_of_foldlM_mem _ hfold hchild
    exact ih (fun B hB => hinj B (List.mem_cons_of_mem _ hB))
      (fun B hB => hpatterns B (List.mem_cons_of_mem _ hB))
      F.nextSupport hvalidRest child hchildFit hchildCheck
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
def RefinementEvidence {n : ℕ} (edges : List (ℕ × ℕ)) (targets : List NextTarget)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (faces : List (RefinementFace n)) (tree : AssignmentTree n) : Prop :=
  ∀contact : Fin 12 → Option (Fin n),
    (∀S m,Fits contact S m → prune (S,m)=true) →
    (∀F∈faces,Injective F.face) →
    (∀F∈faces,∃p : OverlapPattern,∀i j,contact i=some (F.face j) ↔ OverlapRel p i j) →
    SupportPlanValid S faces → Fits contact S tree.assignment →
    LeafEvidence (extensionEdges edges (cycleLabel contact)) targets
theorem refinementEvidence_checked {n : ℕ} {α : Type*}
    (edges : List (ℕ × ℕ)) (targets : List NextTarget)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (faces : List (RefinementFace n)) (tree : AssignmentTree n)
    (leaf : PartialState (Fin n) → α → Option α)
    (hleaf : ∀state input rest,leaf state input=some rest →
      LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets)
    (input rest : α)
    (checked : checkRefinementTree leaf prune S faces tree input=some rest) :
    RefinementEvidence edges targets prune S faces tree := by
  intro contact hprune hinj hpatterns hvalid hm
  exact evidence_of_checked_refinementTree edges targets contact leaf hleaf prune hprune
    faces hinj hpatterns S hvalid tree hm checked
theorem refinementEvidence_leaf {n : ℕ} (edges : List (ℕ × ℕ))
    (targets : List NextTarget) (prune : PartialState (Fin n) → Bool)
    (S : Finset (Fin n)) (tree : AssignmentTree n) (code : List Char)
    (h : checkLeaf targets (extensionEdges edges (cycleLabel tree.assignment)) code=some []) :
    RefinementEvidence edges targets prune S [] tree := by
  intro contact _ _ _ hvalid hm
  have hS : S=Finset.univ := hvalid
  have hfull : contact=tree.assignment := fits_univ_eq (hS ▸ hm)
  have he := leafEvidence_of_checked h
  simpa only [hfull] using he
theorem refinementEvidence_node {n : ℕ} (edges : List (ℕ × ℕ))
    (targets : List NextTarget) (prune : PartialState (Fin n) → Bool)
    (S : Finset (Fin n)) (F : RefinementFace n) (rest : List (RefinementFace n))
    (tree : AssignmentTree n)
    (hnode : checkRefinementChildren prune S tree.assignment F
      (candidatePatterns F.face tree.assignment) tree.children=true)
    (hchildren : ∀child∈tree.children,
      RefinementEvidence edges targets prune F.nextSupport rest child) :
    RefinementEvidence edges targets prune S (F::rest) tree := by
  intro contact hprune hinj hpatterns hvalid hm
  obtain ⟨hT,hS,hvalidRest⟩ := hvalid
  obtain ⟨p,hp⟩ := hpatterns F List.mem_cons_self
  have hfit : Fits contact F.support (patternAssignment F.face p) := by
    rw [hT]
    exact fits_of_overlapPattern (hinj F List.mem_cons_self) p hp
  have hc := compatible_of_fits hm hfit
  have hnext : Fits contact F.nextSupport
      (mergeAssignment tree.assignment (patternAssignment F.face p)) := by
    rw [hS]
    exact merge_fits hm hfit
  have hmem : p∈candidatePatterns F.face tree.assignment :=
    mem_anchoredOverlapPatterns hm F.face p hp allOverlapPatterns
      (mem_allOverlapPatterns p) (findPatternAnchor F.face tree.assignment)
  obtain ⟨child,hchild,he⟩ := child_of_checked_refinement prune S tree.assignment F
    hnode hmem hc (hprune F.nextSupport _ hnext)
  have hm' : Fits contact F.nextSupport child.assignment := by rw [he]; exact hnext
  exact hchildren child hchild contact hprune
    (fun B hB => hinj B (List.mem_cons_of_mem _ hB))
    (fun B hB => hpatterns B (List.mem_cons_of_mem _ hB)) hvalidRest hm'
theorem rawPatch_transition_of_lengthEvidence {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (neighbors : Fin p.target.vertexCount → Finset (Fin p.target.vertexCount))
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (hn : neighborHintsValid (natEdgeGraph p.target.vertexCount p.target.edges) neighbors)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths) (targets : List NextTarget)
    (S : Finset (Fin p.target.vertexCount)) (faces : List (RefinementFace p.target.vertexCount))
    (tree : AssignmentTree p.target.vertexCount)
    (hS : S=assignmentSupport (patchRootAssignment p hp))
    (hroot : tree.assignment=patchRootAssignment p hp)
    (hvalid : SupportPlanValid S faces)
    (hfaces : faces.map RefinementFace.face=patchFaceFunctions p hp)
    (hcert : RefinementEvidence p.target.edges targets (lengthDegreePrune neighbors lengths) S faces tree)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm,hpatterns,_⟩ := rawPatch_extend_at_turn avoid.degree avoid.girth
    avoid.no16 avoid.noTheta3 avoid.noTheta5 cover p hp f
  have hm' : Fits contact S tree.assignment := by rw [hS,hroot]; exact hm
  have hinj : ∀F∈faces,Injective F.face := by
    intro F hF
    apply patchFaceFunctions_injective p hp
    rw [←hfaces]
    exact List.mem_map.mpr ⟨F,hF,rfl⟩
  have hpatterns' : ∀F∈faces,∃pattern : OverlapPattern,
      ∀i j,contact i=some (F.face j) ↔ OverlapRel pattern i j := by
    intro F hF
    apply hpatterns F.face
    rw [←hfaces]
    exact List.mem_map.mpr ⟨F,hF,rfl⟩
  have he := hcert contact
    (fun S m hfit => lengthDegreePrune_sound avoid.degree avoid.girth
      neighbors hn oracle ho lengths hl f E hc S m hfit)
    hinj hpatterns' hvalid hm'
  obtain ⟨R⟩ := extension_edge_realization p.target.edges hp.2.1 f E hc
  exact next_of_leafEvidence R avoid he
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
theorem girth_twelve_of_bipartite_and_four_exclusions {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G) :
    ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length := by
  intro v q hq
  have h3 := hq.three_le_length
  obtain ⟨n, hn⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
  by_contra hlt
  have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
  rcases hcases with hL | hL | hL | hL
  · exact h4 ((cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨v,q,hq,hL⟩)
  · exact h6 ((cycleGraph_isContained_iff (by decide : 2 < 6)).mpr ⟨v,q,hq,hL⟩)
  · exact h8 ((cycleGraph_isContained_iff (by decide : 2 < 8)).mpr ⟨v,q,hq,hL⟩)
  · exact h10 ((cycleGraph_isContained_iff (by decide : 2 < 10)).mpr ⟨v,q,hq,hL⟩)
def PureThetaTwoCoverageStatement : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v=3) → G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 10 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y) →
    (∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2) ∧
      (∀ i : Fin 12, i.val≤2 → A i=B i)) →
    (¬ ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤3) ∧
      (∀ i : Fin 12, i.val≤3 → A i=B i)) →
    (¬ ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤5) ∧
      (∀ i : Fin 12, i.val≤5 → A i=B i)) →
    cycleGraph 32 ⊑ G
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
lemma closure_of_local_transition {V : Type*} {G : SimpleGraph V}
    (n : ℕ) (edges : List (ℕ×ℕ)) (targets : List NextTarget)
    (transition : ∀ _f : (natEdgeGraph n edges).Copy G,
      ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
        (natEdgeGraph target.vertexCount target.edges) ⊑ G)
    (closed : ClosesTargets G targets) : ¬ (natEdgeGraph n edges) ⊑ G := by
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := transition f
  exact closed index target ht hcopy
end FullTurnCertificate
