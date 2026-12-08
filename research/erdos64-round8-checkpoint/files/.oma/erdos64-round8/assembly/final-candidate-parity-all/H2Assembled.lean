import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2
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
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
def literalArcRows : List (Fin 12 × List (Fin 12 × ℕ)) := [(0,[(1,1),(2,2),(3,3),(4,4),(5,5),(6,6)]),(1,[(2,1),(3,2),(4,3),(5,4),(6,5),(7,6)]),(2,[(3,1),(4,2),(5,3),(6,4),(7,5),(8,6)]),(3,[(4,1),(5,2),(6,3),(7,4),(8,5),(9,6)]),(4,[(5,1),(6,2),(7,3),(8,4),(9,5),(10,6)]),(5,[(6,1),(7,2),(8,3),(9,4),(10,5),(11,6)]),(6,[(7,1),(8,2),(9,3),(10,4),(11,5),(0,6)]),(7,[(8,1),(9,2),(10,3),(11,4),(0,5),(1,6)]),(8,[(9,1),(10,2),(11,3),(0,4),(1,5),(2,6)]),(9,[(10,1),(11,2),(0,3),(1,4),(2,5),(3,6)]),(10,[(11,1),(0,2),(1,3),(2,4),(3,5),(4,6)]),(11,[(0,1),(1,2),(2,3),(3,4),(4,5),(5,6)])]
def literalArcPrune {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (state : PartialState U) : Bool :=
  literalArcRows.all (fun row => match state.2 row.1 with
    | none => true
    | some u => row.2.all (fun entry =>
      match state.2 entry.1 with
      | none => true
      | some v => match lengths u v with
        | none => true
        | some length => if length+entry.2<12 then decide (length=entry.2) else true))
theorem literalArcPrune_of_lengthPruneBool {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (S : Finset U) (m : Fin 12 → Option U)
    (h : lengthPruneBool lengths m=true) : literalArcPrune lengths (S,m)=true := by
  have hvalid : ∀ row∈literalArcRows, ∀ entry∈row.2,
      (entry.1-row.1).val=entry.2 ∧ entry.2≤6 := by decide
  unfold literalArcPrune
  dsimp only
  apply List.all_eq_true.mpr
  intro row hrow
  cases hu : m row.1 with
  | none => rfl
  | some u =>
    apply List.all_eq_true.mpr
    intro entry hentry
    obtain ⟨hd,hle⟩ := hvalid row hrow entry hentry
    have hp := List.all_eq_true.mp ((List.all_eq_true.mp h) row.1 (by simp)) entry.1 (by simp)
    cases hv : m entry.1 with
    | none => rfl
    | some v =>
      cases hl : lengths u v with
      | none => simp only [hl]
      | some length =>
        by_cases hs : length+entry.2<12
        · simp only [hl,if_pos hs,decide_eq_true_eq]
          simpa only [lengthPairBool,hu,hv,hd,if_pos hle,hl,if_pos hs,decide_eq_true_eq] using hp
        · simp only [hl,if_neg hs]
theorem literalArcPrune_sound {U V : Type*} [DecidableEq U]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (S : Finset U) (m : Fin 12 → Option U)
    (hm : Fits contact S m) : literalArcPrune lengths (S,m)=true :=
  literalArcPrune_of_lengthPruneBool lengths S m
    (lengthPruneBool_of_metricPruneBool oracle lengths hl m
      (metricPruneBool_sound hmin oracle ho f E hc hm))
theorem rawPatch_transition_of_literalArcFolded {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths) (targets : List NextTarget) {α : Type*}
    (leaf : PartialState (Fin p.target.vertexCount) → α → Option α)
    (hleaf : ∀ state input rest, leaf state input=some rest →
      LeafEvidence (extensionEdges p.target.edges (cycleLabel state.2)) targets)
    (input rest : α)
    (checked : foldEnumeration leaf (literalArcPrune lengths)
      (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp)
      (patchFaceFunctions p hp) input=some rest)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm,hpatterns,_⟩ := rawPatch_extend_at_turn avoid.degree avoid.girth
    avoid.no16 avoid.noTheta3 avoid.noTheta5 cover p hp f
  have hmem := enumerateContacts_complete contact (literalArcPrune lengths)
    (fun S m hfit => literalArcPrune_sound avoid.girth oracle ho lengths hl f E hc S m hfit)
    (patchFaceFunctions p hp) (patchFaceFunctions_injective p hp) hpatterns
    (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp) hm
    (patchFaceFunctions_cover p hp)
  have hfold : foldStates leaf
      (enumerateStates (literalArcPrune lengths) (assignmentSupport (patchRootAssignment p hp))
        (patchRootAssignment p hp) (patchFaceFunctions p hp)) input=some rest := by
    simpa only [foldEnumeration_eq] using checked
  have he := evidence_of_foldStates_mem hleaf hfold hmem
  obtain ⟨R⟩ := extension_edge_realization p.target.edges hp.2.1 f E hc
  exact next_of_leafEvidence R avoid he
theorem rawPatch_transition_of_literalArcEvidence {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths) (targets : List NextTarget)
    (S : Finset (Fin p.target.vertexCount)) (faces : List (RefinementFace p.target.vertexCount))
    (tree : AssignmentTree p.target.vertexCount)
    (hS : S=assignmentSupport (patchRootAssignment p hp))
    (hroot : tree.assignment=patchRootAssignment p hp)
    (hvalid : SupportPlanValid S faces)
    (hfaces : faces.map RefinementFace.face=patchFaceFunctions p hp)
    (hcert : RefinementEvidence p.target.edges targets (literalArcPrune lengths) S faces tree)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm,hpatterns,_⟩ := rawPatch_extend_at_turn avoid.degree avoid.girth
    avoid.no16 avoid.noTheta3 avoid.noTheta5 cover p hp f
  have hm' : Fits contact S tree.assignment := by rw [hS,hroot]; exact hm
  have hinj : ∀ F∈faces, Injective F.face := by
    intro F hF
    apply patchFaceFunctions_injective p hp
    rw [←hfaces]
    exact List.mem_map.mpr ⟨F,hF,rfl⟩
  have hpatterns' : ∀ F∈faces, ∃ pattern : OverlapPattern,
      ∀ i j, contact i=some (F.face j) ↔ OverlapRel pattern i j := by
    intro F hF
    apply hpatterns F.face
    rw [←hfaces]
    exact List.mem_map.mpr ⟨F,hF,rfl⟩
  have he := hcert contact
    (fun S m hfit => literalArcPrune_sound avoid.girth oracle ho lengths hl f E hc S m hfit)
    hinj hpatterns' hvalid hm'
  obtain ⟨R⟩ := extension_edge_realization p.target.edges hp.2.1 f E hc
  exact next_of_leafEvidence R avoid he
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def rawPatch0 : RawPatchData :=
  ⟨⟨38,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(3,37),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,29),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(21,22),(21,30),(22,23),(23,24),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,26,27,28,29,11],[1,2,3,37,36,35,34,33,32,31,30,21]],(11,0,20),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch0_positive : PatchPositive rawPatch0 := by decide
def rawPatch1 : RawPatchData :=
  ⟨⟨37,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(3,36),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,29),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(21,22),(22,23),(22,30),(23,24),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,26,27,28,29,11],[1,2,3,36,35,34,33,32,31,30,22,21]],(11,0,20),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch1_positive : PatchPositive rawPatch1 := by decide
def rawPatch2 : RawPatchData :=
  ⟨⟨38,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,29),(12,13),(12,37),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(21,22),(21,30),(22,23),(23,24),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,26,27,28,29,11],[1,2,12,37,36,35,34,33,32,31,30,21]],(11,0,20),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch2_positive : PatchPositive rawPatch2 := by decide
def rawPatch3 : RawPatchData :=
  ⟨⟨37,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,29),(12,13),(12,36),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(21,22),(22,23),(22,30),(23,24),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,26,27,28,29,11],[1,2,12,36,35,34,33,32,31,30,22,21]],(11,0,20),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch3_positive : PatchPositive rawPatch3 := by decide
def rawPatch4 : RawPatchData :=
  ⟨⟨34,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,29),(12,13),(13,14),(14,15),(15,16),(16,17),(16,33),(17,18),(18,19),(19,20),(21,22),(21,30),(22,23),(23,24),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,26,27,28,29,11],[0,1,21,30,31,32,33,16,17,18,19,20],[1,2,12,13,14,15,16,33,32,31,30,21]],(11,0,20),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch4_positive : PatchPositive rawPatch4 := by decide
def rawPatch5 : RawPatchData :=
  ⟨⟨26,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(5,6),(6,7),(7,8),(7,25),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(21,22),(22,23),(23,24),(24,25)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,7,8,9,10,11],[1,2,3,4,5,6,7,25,24,23,22,21]],(11,0,20),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch5_positive : PatchPositive rawPatch5 := by decide
def rawPatch6 : RawPatchData :=
  ⟨⟨34,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(5,6),(6,7),(7,8),(7,25),(8,9),(9,10),(10,11),(12,13),(12,33),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(21,22),(21,26),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,7,8,9,10,11],[1,2,3,4,5,6,7,25,24,23,22,21],[1,2,12,33,32,31,30,29,28,27,26,21]],(3,2,12),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch6_positive : PatchPositive rawPatch6 := by decide
def rawPatch7 : RawPatchData :=
  ⟨⟨30,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(5,6),(6,7),(7,8),(7,25),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(16,29),(17,18),(18,19),(19,20),(21,22),(21,26),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,7,8,9,10,11],[0,1,21,26,27,28,29,16,17,18,19,20],[1,2,3,4,5,6,7,25,24,23,22,21],[1,2,12,13,14,15,16,29,28,27,26,21]],(11,0,20),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch7_positive : PatchPositive rawPatch7 := by decide
def rawPatch8 : RawPatchData :=
  ⟨⟨45,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(3,37),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,29),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(19,38),(21,22),(21,30),(22,23),(23,24),(24,25),(25,26),(26,27),(27,28),(28,29),(29,44),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(36,37),(38,39),(39,40),(40,41),(41,42),(42,43),(43,44)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,26,27,28,29,11],[0,11,29,44,43,42,41,40,39,38,19,20],[1,2,3,37,36,35,34,33,32,31,30,21]],(3,2,12),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch8_positive : PatchPositive rawPatch8 := by decide
def rawPatch9 : RawPatchData :=
  ⟨⟨44,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(3,36),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(10,43),(11,29),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(19,37),(21,22),(22,23),(22,30),(23,24),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,26,27,28,29,11],[0,11,10,43,42,41,40,39,38,37,19,20],[1,2,3,36,35,34,33,32,31,30,22,21]],(3,2,12),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch9_positive : PatchPositive rawPatch9 := by decide
def rawPatch10 : RawPatchData :=
  ⟨⟨45,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(10,44),(11,29),(12,13),(12,36),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(20,37),(21,22),(22,23),(22,30),(23,24),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43),(43,44)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,26,27,28,29,11],[0,11,10,44,43,42,41,40,39,38,37,20],[1,2,12,36,35,34,33,32,31,30,22,21]],(10,11,29),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch10_positive : PatchPositive rawPatch10 := by decide
def rawPatch11 : RawPatchData :=
  ⟨⟨34,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(5,6),(6,7),(7,8),(7,25),(8,9),(9,10),(10,11),(11,33),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(19,26),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,7,8,9,10,11],[0,11,33,32,31,30,29,28,27,26,19,20],[1,2,3,4,5,6,7,25,24,23,22,21]],(3,2,12),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch11_positive : PatchPositive rawPatch11 := by decide
def rawPatch12 : RawPatchData :=
  ⟨⟨33,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(5,6),(6,7),(7,8),(7,25),(8,9),(9,10),(10,11),(10,32),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(19,26),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,7,8,9,10,11],[0,11,10,32,31,30,29,28,27,26,19,20],[1,2,3,4,5,6,7,25,24,23,22,21]],(3,2,12),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch12_positive : PatchPositive rawPatch12 := by decide
def rawPatch13 : RawPatchData :=
  ⟨⟨37,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(5,6),(6,7),(7,8),(7,25),(8,9),(9,10),(10,11),(10,36),(12,13),(13,14),(14,15),(15,16),(16,17),(16,29),(17,18),(18,19),(19,20),(19,30),(21,22),(21,26),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,7,8,9,10,11],[0,1,21,26,27,28,29,16,17,18,19,20],[0,11,10,36,35,34,33,32,31,30,19,20],[1,2,3,4,5,6,7,25,24,23,22,21],[1,2,12,13,14,15,16,29,28,27,26,21]],(3,2,12),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch13_positive : PatchPositive rawPatch13 := by decide
def rawPatch14 : RawPatchData :=
  ⟨⟨51,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(3,36),(4,5),(4,50),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(10,43),(11,29),(12,13),(13,14),(13,44),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(19,37),(21,22),(22,23),(22,30),(23,24),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43),(44,45),(45,46),(46,47),(47,48),(48,49),(49,50)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,26,27,28,29,11],[0,11,10,43,42,41,40,39,38,37,19,20],[1,2,3,36,35,34,33,32,31,30,22,21],[2,3,4,50,49,48,47,46,45,44,13,12]],(4,3,36),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch14_positive : PatchPositive rawPatch14 := by decide
def rawPatch15 : RawPatchData :=
  ⟨⟨41,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(4,40),(5,6),(6,7),(7,8),(7,25),(8,9),(9,10),(10,11),(11,33),(12,13),(13,14),(13,34),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(19,26),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37),(37,38),(38,39),(39,40)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,7,8,9,10,11],[0,11,33,32,31,30,29,28,27,26,19,20],[1,2,3,4,5,6,7,25,24,23,22,21],[2,3,4,40,39,38,37,36,35,34,13,12]],(5,4,40),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch15_positive : PatchPositive rawPatch15 := by decide
def rawPatch16 : RawPatchData :=
  ⟨⟨41,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(3,40),(4,5),(5,6),(6,7),(7,8),(7,25),(8,9),(9,10),(10,11),(10,32),(12,13),(13,14),(13,33),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(19,26),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39),(39,40)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,7,8,9,10,11],[0,11,10,32,31,30,29,28,27,26,19,20],[1,2,3,4,5,6,7,25,24,23,22,21],[2,3,40,39,38,37,36,35,34,33,13,12]],(9,10,32),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch16_positive : PatchPositive rawPatch16 := by decide
def rawPatch17 : RawPatchData :=
  ⟨⟨40,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(4,39),(5,6),(6,7),(7,8),(7,25),(8,9),(9,10),(10,11),(10,32),(12,13),(13,14),(13,33),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(19,26),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,7,8,9,10,11],[0,11,10,32,31,30,29,28,27,26,19,20],[1,2,3,4,5,6,7,25,24,23,22,21],[2,3,4,39,38,37,36,35,34,33,13,12]],(5,4,39),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch17_positive : PatchPositive rawPatch17 := by decide
def rawPatch18 : RawPatchData :=
  ⟨⟨44,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(4,43),(5,6),(6,7),(7,8),(7,25),(8,9),(9,10),(10,11),(10,36),(12,13),(13,14),(13,37),(14,15),(15,16),(16,17),(16,29),(17,18),(18,19),(19,20),(19,30),(21,22),(21,26),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,7,8,9,10,11],[0,1,21,26,27,28,29,16,17,18,19,20],[0,11,10,36,35,34,33,32,31,30,19,20],[1,2,3,4,5,6,7,25,24,23,22,21],[1,2,12,13,14,15,16,29,28,27,26,21],[2,3,4,43,42,41,40,39,38,37,13,12]],(22,21,26),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch18_positive : PatchPositive rawPatch18 := by decide
def rawPatch19 : RawPatchData :=
  ⟨⟨48,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(4,40),(5,6),(6,7),(6,47),(7,8),(7,25),(8,9),(9,10),(10,11),(11,33),(12,13),(13,14),(13,34),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(19,26),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(32,33),(34,35),(35,36),(36,37),(37,38),(38,39),(39,40),(39,41),(41,42),(42,43),(43,44),(44,45),(45,46),(46,47)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,7,8,9,10,11],[0,11,33,32,31,30,29,28,27,26,19,20],[1,2,3,4,5,6,7,25,24,23,22,21],[2,3,4,40,39,38,37,36,35,34,13,12],[4,5,6,47,46,45,44,43,42,41,39,40]],(7,6,47),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch19_positive : PatchPositive rawPatch19 := by decide
def rawPatch20 : RawPatchData :=
  ⟨⟨48,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(3,40),(4,5),(5,6),(6,7),(7,8),(7,25),(8,9),(8,47),(9,10),(10,11),(10,32),(12,13),(13,14),(13,33),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(19,26),(21,22),(22,23),(23,24),(24,25),(26,27),(27,28),(28,29),(29,30),(30,31),(31,32),(31,41),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39),(39,40),(41,42),(42,43),(43,44),(44,45),(45,46),(46,47)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,7,8,9,10,11],[0,11,10,32,31,30,29,28,27,26,19,20],[1,2,3,4,5,6,7,25,24,23,22,21],[2,3,40,39,38,37,36,35,34,33,13,12],[8,9,10,32,31,41,42,43,44,45,46,47]],(7,8,47),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch20_positive : PatchPositive rawPatch20 := by decide
def rawPatch21 : RawPatchData :=
  ⟨⟨51,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(4,43),(5,6),(6,7),(7,8),(7,25),(8,9),(9,10),(10,11),(10,36),(12,13),(13,14),(13,37),(14,15),(15,16),(16,17),(16,29),(17,18),(18,19),(19,20),(19,30),(21,22),(21,26),(22,23),(23,24),(23,50),(24,25),(26,27),(27,28),(27,44),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35),(35,36),(37,38),(38,39),(39,40),(40,41),(41,42),(42,43),(44,45),(45,46),(46,47),(47,48),(48,49),(49,50)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,7,8,9,10,11],[0,1,21,26,27,28,29,16,17,18,19,20],[0,11,10,36,35,34,33,32,31,30,19,20],[1,2,3,4,5,6,7,25,24,23,22,21],[1,2,12,13,14,15,16,29,28,27,26,21],[2,3,4,43,42,41,40,39,38,37,13,12],[21,22,23,50,49,48,47,46,45,44,27,26]],(5,4,43),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawPatch21_positive : PatchPositive rawPatch21 := by decide
def rawPatches : List RawPatchData := [rawPatch0,rawPatch1,rawPatch2,rawPatch3,rawPatch4,rawPatch5,rawPatch6,rawPatch7,rawPatch8,rawPatch9,rawPatch10,rawPatch11,rawPatch12,rawPatch13,rawPatch14,rawPatch15,rawPatch16,rawPatch17,rawPatch18,rawPatch19,rawPatch20,rawPatch21]
def rawTargets : List NextTarget := rawPatches.map (fun p => p.target)
theorem rawPatches_positive : ∀ p∈rawPatches, PatchPositive p := by
  intro p hp
  simp only [rawPatches,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rawPatch0_positive
  · exact rawPatch1_positive
  · exact rawPatch2_positive
  · exact rawPatch3_positive
  · exact rawPatch4_positive
  · exact rawPatch5_positive
  · exact rawPatch6_positive
  · exact rawPatch7_positive
  · exact rawPatch8_positive
  · exact rawPatch9_positive
  · exact rawPatch10_positive
  · exact rawPatch11_positive
  · exact rawPatch12_positive
  · exact rawPatch13_positive
  · exact rawPatch14_positive
  · exact rawPatch15_positive
  · exact rawPatch16_positive
  · exact rawPatch17_positive
  · exact rawPatch18_positive
  · exact rawPatch19_positive
  · exact rawPatch20_positive
  · exact rawPatch21_positive
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
def initialRawSeedTargets : List NextTarget :=
  [rawPatch0.target,rawPatch1.target,rawPatch2.target,rawPatch3.target,rawPatch4.target,rawPatch5.target,rawPatch6.target,rawPatch7.target]
def initialTriple2 : RawPatchData :=
  ⟨⟨30,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,29),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(21,22),(22,23),(23,24),(24,25),(25,26),(26,27),(27,28),(28,29)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,26,27,28,29,11]],(2,1,21),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
theorem initialTriple2_positive : PatchPositive initialTriple2 := by decide
def initialTriple6 : RawPatchData :=
  ⟨⟨26,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(5,6),(6,7),(7,8),(7,25),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(21,22),(22,23),(23,24),(24,25)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,7,8,9,10,11]],(2,1,21),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
theorem initialTriple6_positive : PatchPositive initialTriple6 := by decide
def initialTripleTargets : List NextTarget := [initialTriple2.target,initialTriple6.target]
def initialCStates : List (PartialState (Fin 22)) :=
  enumerateStates (fun _ => true) (assignmentSupport initialRootAssignment)
    initialRootAssignment initialFaceFunctions
def initialCStream : String := String.ofList ([78,48,48,49,50,51,52,53,54,55,56,57,65,66,67,68,69,70,71,72,73,74,75,76,80,81,82,83,84,85,86,87,78,49,48,49,50,51,52,53,54,55,56,57,65,66,67,68,69,70,71,72,73,74,75,76,80,81,82,83].map Char.ofNat)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem initialC_checked :
    checkStates initialTripleTargets initialThetaTwoEdges initialCStates initialCStream.toList=some [] := by decide
def initialD2States : List (PartialState (Fin 30)) :=
  enumerateStates (fun _ => true) (assignmentSupport (patchRootAssignment initialTriple2 initialTriple2_positive))
    (patchRootAssignment initialTriple2 initialTriple2_positive)
    (patchFaceFunctions initialTriple2 initialTriple2_positive)
def initialD2Stream : String := String.ofList ([68,50,49,51,67,102,68,50,49,51,67,102,68,50,49,51,67,102,78,50,50,49,48,75,74,73,72,71,70,69,68,67,66,65,57,56,55,54,53,52,51,76,88,89,90,97,98,99,100,101,77,78,79,80,81,82,83,84,78,51,50,49,48,75,74,73,72,71,70,69,68,67,66,65,57,56,55,54,53,52,51,76,77,89,90,97,98,99,100,101,78,79,80,81,82,83,84,84,51,50,49,48,66,65,57,56,55,54,53,52,51,50,49,48,66,84,83,82,81,99,100,101,67,78,52,48,49,50,51,52,53,54,55,56,57,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,88,89,90,97,84,51,48,49,76,77,78,79,80,81,82,83,84,66,48,49,76,77,89,90,97,71,72,73,74,75,78,48,50,49,48,66,65,57,56,55,54,53,52,51,75,74,73,72,71,70,69,68,67,76,88,89,90,97,98,99,100,101,77,78,79,80,81,82,83,84,78,49,50,49,48,66,65,57,56,55,54,53,52,51,75,74,73,72,71,70,69,68,67,76,77,89,90,97,98,99,100,101,78,79,80,81,82,83,84,67,71,51,52,53,54,55,56,57,65,66,84,83,82,81,99,100,101,84,51,66,48,49,76,77,78,79,80,81,82,83,84,66,48,49,76,88,89,90,97,55,56,57,65,67,71,55,56,57,65,66,84,83,82,81,80,79,78,77,89,90,97].map Char.ofNat)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem initialD2_checked :
    checkStates initialRawSeedTargets initialTriple2.target.edges initialD2States initialD2Stream.toList=some [] := by decide
def initialD6States : List (PartialState (Fin 26)) :=
  enumerateStates (fun _ => true) (assignmentSupport (patchRootAssignment initialTriple6 initialTriple6_positive))
    (patchRootAssignment initialTriple6 initialTriple6_positive)
    (patchFaceFunctions initialTriple6 initialTriple6_positive)
def initialD6Stream : String := String.ofList ([68,50,49,51,67,98,68,50,49,51,67,98,78,52,50,49,76,84,85,86,87,88,89,90,97,67,77,78,79,80,55,54,53,52,51,48,75,74,73,72,71,70,69,68,66,65,57,56,84,51,50,49,76,77,78,79,80,55,54,53,52,51,50,49,76,77,85,86,87,88,89,90,97,67,78,55,50,49,76,77,78,79,80,55,54,53,52,51,84,85,86,87,71,70,69,68,67,48,66,65,57,56,75,74,73,72,84,51,48,49,76,77,78,79,80,55,56,57,65,66,48,49,76,77,85,86,87,71,72,73,74,75,84,51,51,50,49,76,77,78,79,80,55,54,53,52,51,50,49,76,84,85,86,87,88,89,90,97,67,71,51,52,53,54,55,80,79,78,77,85,86,87,88,89,90,97,78,53,50,49,48,66,65,57,56,55,54,53,52,51,75,74,73,72,71,70,69,68,67,76,77,78,79,80].map Char.ofNat)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem initialD6_checked :
    checkStates initialRawSeedTargets initialTriple6.target.edges initialD6States initialD6Stream.toList=some [] := by decide
end FullTurnCertificate
namespace FullTurnCertificate
def packedRanks {n : ℕ} (rows : Array ℕ) (u v : Fin n) : Option ℕ :=
  let d := ((rows[u.val]?).getD 0).shiftRight (4*v.val) % 16
  if d≤11 then some d else none
end FullTurnCertificate
namespace FullTurnCertificate
def sixWord (pool : List (List ℕ)) (index : ℕ) : Option ℕ := do
  let block ← pool[index/16]?
  block[index%16]?
def unpackIds : ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ => []
  | count+1,bits,word => word%(2^bits)::unpackIds count bits (word.shiftRight bits)
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def rankHintHop {U : Type*} [DecidableEq U] (neighbors : U → List U)
    (ranks : U → U → Option ℕ) (u v : U) : Option U :=
  match ranks u v with
  | none => none
  | some 0 => none
  | some (d+1) => (neighbors u).find? (fun w => decide (ranks w v=some d))
theorem rankHintHop_adjacent {U : Type*} [DecidableEq U]
    (H : SimpleGraph U) (neighbors : U → List U)
    (hn : ∀u w,w∈neighbors u → H.Adj u w) (ranks : U → U → Option ℕ) :
    ∀u v w,u≠v → rankHintHop neighbors ranks u v=some w → H.Adj u w := by
  intro u v w _ hw
  unfold rankHintHop at hw
  cases hr : ranks u v with
  | none => simp only [hr] at hw; cases hw
  | some d =>
    cases d with
    | zero => simp only [hr] at hw; cases hw
    | succ d =>
      simp only [hr] at hw
      exact hn u w (List.mem_of_find?_eq_some hw)
def packedNeighborList {n : ℕ} (word : ℕ) (u : Fin n) : List (Fin n) :=
  (List.finRange 3).filterMap (fun j =>
    let v := word.shiftRight (6*(3*u.val+j.val)) % 64
    if h : v<n then some ⟨v,h⟩ else none)
structure RankBundle where
  neighbors : ℕ
  ranks : Array ℕ
def RankBundleValid (n : ℕ) (edges : List (ℕ×ℕ)) (data : RankBundle) : Prop :=
  (∀u w : Fin n,w∈packedNeighborList data.neighbors u → (natEdgeGraph n edges).Adj u w) ∧
  HopRankValid (rankHintHop (packedNeighborList data.neighbors) (packedRanks data.ranks))
    (packedRanks (n:=n) data.ranks)
instance (n : ℕ) (edges : List (ℕ×ℕ)) (data : RankBundle) :
    Decidable (RankBundleValid n edges data) := by
  unfold RankBundleValid
  infer_instance
def rankBundleOracle {n : ℕ} (data : RankBundle) : Fin n → Fin n → Option (List (Fin n)) :=
  hintOracle (rankHintHop (packedNeighborList data.neighbors) (packedRanks data.ranks))
theorem rankBundle_oracle_valid {n : ℕ} {edges : List (ℕ×ℕ)} {data : RankBundle}
    (h : RankBundleValid n edges data) : OracleValid (natEdgeGraph n edges) (rankBundleOracle data) :=
  hintOracle_valid_of_adjacent_hops _ _
    (rankHintHop_adjacent _ (packedNeighborList data.neighbors) h.1 (packedRanks data.ranks))
theorem rankBundle_length_summary {n : ℕ} {edges : List (ℕ×ℕ)} {data : RankBundle}
    (h : RankBundleValid n edges data) :
    LengthSummaryValid (rankBundleOracle data) (packedRanks (n:=n) data.ranks) :=
  hintOracle_length_of_valid_rank _ _ h.2
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw0Ranks : RankBundle := ⟨0xfe40ff963fe48bf8e1fe283f85ffe07bf7d5fdc2ff75bfdc6bf6d9fda63f657fd85bf5d579607f4c0fd44bf4d1fd243f44ffd03bf3cdfce33f34274a03f2c9fca23f247fc81bf1c5fc613f14394408c0c15420142c1,#[0x45676543234565432123456543123456543210,0x34565432345654321234565432234565432101,0x23456543456765432345654321345654321012,0x12345654567876543456765432456543210123,0x23456765678987654567876543565432101234,0x34567876789a98765678987654654321012345,0x456789876789a9876789a98765543210123456,0x56789a9856789a9876789a9876432101234565,0x6789a98745678987656789a987321012345654,0x789a9876345678765456789876210123456543,0x67898765234567654345678765101234565432,0x56787654123456543234567654012345654321,0x34567654567876543456543210456765432123,0x45678765678987654565432101567876543234,0x56789876789a98765654321012678987654345,0x6789a98789aba9876543210123789a98765456,0x789aba98789aba9874321012346789a9876565,0x89aba9876789a987632101234556789a987654,0x789a9876567898765210123456456789876543,0x67898765456787654101234565345678765432,0x56787654345676543012345654234567654321,0x45654321456543210345676543345676543212,0x56765432565432101456787654456787654323,0x67876543654321012567898765567898765434,0x789876545432101236789a98766789a9876545,0x89a98765432101234789aba98756789a987656,0x9aba98763210123456789aba98456789a98765,0x89aba98721012345656789a987345678987654,0x789a9876101234565456789876234567876543,0x67898765012345654345678765123456765432,0x56543210567654321456787654456787654323,0x65432101678765432567898765567898765434,0x543210127898765436789a98766789a9876545,0x4321012389a987654789aba987789a98765656,0x321012349aba9876589aba987689a987654567,0x2101234589aba9876789a98765789876543456,0x10123456789a98765678987654678765432345,0x1234565678987654567876543567654321234]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw0_ranks_valid : RankBundleValid 38 rawPatch0.target.edges raw0Ranks := by
  decide +kernel
abbrev raw0FastOracle : Fin 38 → Fin 38 → Option (List (Fin 38)) := rankBundleOracle raw0Ranks
abbrev raw0CompactLengthOracle : Fin 38 → Fin 38 → Option ℕ := packedRanks raw0Ranks.ranks
theorem raw0_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch0.target.vertexCount rawPatch0.target.edges) raw0FastOracle := rankBundle_oracle_valid raw0_ranks_valid
theorem raw0_compact_length_summary : LengthSummaryValid raw0FastOracle raw0CompactLengthOracle :=
  rankBundle_length_summary raw0_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw1Ranks : RankBundle := ⟨0x3f8c3fe48bf8e1fe283f85ffe07bf7d6fdc2ff75bfdc6bf6d9fda63f657fd859e5d5fd607f4c0fd44bf4d1fd243f44ffd03bf3cdfce33f34274a03f2c9fca23f247fc81bf1c5fc613f14390408c0c15420142c1,#[0x4567654234565432123456543123456543210,0x3456543345654321234565432234565432101,0x2345654456765432345654321345654321012,0x1234565567876543456765432456543210123,0x2345676678987654567876543565432101234,0x3456787789a98765678987654654321012345,0x45678986789a9876789a98765543210123456,0x56789a956789a9876789a9876432101234565,0x6789a9845678987656789a987321012345654,0x789a987345678765456789876210123456543,0x6789876234567654345678765101234565432,0x5678765123456543234567654012345654321,0x3456765567876543456543210456765432123,0x4567876678987654565432101567876543234,0x5678987789a98765654321012678987654345,0x6789a9889aba9876543210123789a98765456,0x789aba9789aba9874321012346789a9876565,0x89aba986789a987632101234556789a987654,0x789a987567898765210123456456789876543,0x6789876456787654101234565345678765432,0x5678765345676543012345654234567654321,0x4565432456543210345676543345676543212,0x5654321565432101456787654456787654323,0x6765432654321012567898765567898765434,0x78765435432101236789a98766789a9876545,0x8987654432101234789aba98756789a987656,0x9a987653210123456789aba98456789a98765,0x89a987621012345656789a987345678987654,0x789a987101234565456789876234567876543,0x6789876012345654345678765123456765432,0x6543210676543212567898765567898765434,0x54321017876543236789a98766789a9876545,0x4321012898765434789aba987789a98765656,0x32101239a987654589aba987689a987654567,0x210123489a987656789a98765789876543456,0x1012345789a98765678987654678765432345,0x123456678987654567876543567654321234]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw1_ranks_valid : RankBundleValid 37 rawPatch1.target.edges raw1Ranks := by
  decide +kernel
abbrev raw1FastOracle : Fin 37 → Fin 37 → Option (List (Fin 37)) := rankBundleOracle raw1Ranks
abbrev raw1CompactLengthOracle : Fin 37 → Fin 37 → Option ℕ := packedRanks raw1Ranks.ranks
theorem raw1_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch1.target.vertexCount rawPatch1.target.edges) raw1FastOracle := rankBundle_oracle_valid raw1_ranks_valid
theorem raw1_compact_length_summary : LengthSummaryValid raw1FastOracle raw1CompactLengthOracle :=
  rankBundle_length_summary raw1_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw2Ranks : RankBundle := ⟨0xfe433f963fe48bf8e1fe283f85ffe07bf7d5fdc2ff75bfdc6bf6d9fda63f657fd85bf5d579607f4c0fd44bf4d1fd243f44ffd03bf3cdfce32534274a03f2c9fca23f247fc81bf1c5fc613f143fc408c0c15420142c1,#[0x45676543234565432123456543123456543210,0x34565432345654321234565432234565432101,0x23456543456765432345654321345654321012,0x34567654567876543456765432456543210123,0x45678765678987654567876543565432101234,0x56789876789a98765678987654654321012345,0x6789a9876789a9876789a98765543210123456,0x789aba9856789a9876789a9876432101234565,0x89aba98745678987656789a987321012345654,0x789a9876345678765456789876210123456543,0x67898765234567654345678765101234565432,0x56787654123456543234567654012345654321,0x12345654567876543456543210456765432123,0x23456765678987654565432101567876543234,0x34567876789a98765654321012678987654345,0x4567898789aba9876543210123789a98765456,0x56789a98789aba9874321012346789a9876565,0x6789a9876789a987632101234556789a987654,0x789a9876567898765210123456456789876543,0x67898765456787654101234565345678765432,0x56787654345676543012345654234567654321,0x45654321456543210345676543345676543212,0x56765432565432101456787654456787654323,0x67876543654321012567898765567898765434,0x789876545432101236789a98766789a9876545,0x89a98765432101234789aba98756789a987656,0x9aba98763210123456789aba98456789a98765,0x89aba98721012345656789a987345678987654,0x789a9876101234565456789876234567876543,0x67898765012345654345678765123456765432,0x56543210567654321456787654456787654323,0x65432101678765432567898765567898765434,0x543210127898765436789a98766789a9876545,0x4321012389a987654789a98765789aba987656,0x321012349aba9876589a98765489aba9876567,0x2101234589aba9876789876543789a98765456,0x10123456789a98765678765432678987654345,0x1234565678987654567654321567876543234]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw2_ranks_valid : RankBundleValid 38 rawPatch2.target.edges raw2Ranks := by
  decide +kernel
abbrev raw2FastOracle : Fin 38 → Fin 38 → Option (List (Fin 38)) := rankBundleOracle raw2Ranks
abbrev raw2CompactLengthOracle : Fin 38 → Fin 38 → Option ℕ := packedRanks raw2Ranks.ranks
theorem raw2_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch2.target.vertexCount rawPatch2.target.edges) raw2FastOracle := rankBundle_oracle_valid raw2_ranks_valid
theorem raw2_compact_length_summary : LengthSummaryValid raw2FastOracle raw2CompactLengthOracle :=
  rankBundle_length_summary raw2_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw3Ranks : RankBundle := ⟨0x3f8ccfe48bf8e1fe283f85ffe07bf7d6fdc2ff75bfdc6bf6d9fda63f657fd859e5d5fd607f4c0fd44bf4d1fd243f44ffd03bf3cdfce32434274a03f2c9fca23f247fc81bf1c5fc613f143fc408c0c15420142c1,#[0x4567654234565432123456543123456543210,0x3456543345654321234565432234565432101,0x2345654456765432345654321345654321012,0x3456765567876543456765432456543210123,0x4567876678987654567876543565432101234,0x5678987789a98765678987654654321012345,0x6789a986789a9876789a98765543210123456,0x789aba956789a9876789a9876432101234565,0x89aba9845678987656789a987321012345654,0x789a987345678765456789876210123456543,0x6789876234567654345678765101234565432,0x5678765123456543234567654012345654321,0x1234565567876543456543210456765432123,0x2345676678987654565432101567876543234,0x3456787789a98765654321012678987654345,0x456789889aba9876543210123789a98765456,0x56789a9789aba9874321012346789a9876565,0x6789a986789a987632101234556789a987654,0x789a987567898765210123456456789876543,0x6789876456787654101234565345678765432,0x5678765345676543012345654234567654321,0x4565432456543210345676543345676543212,0x5654321565432101456787654456787654323,0x6765432654321012567898765567898765434,0x78765435432101236789a98766789a9876545,0x8987654432101234789aba98756789a987656,0x9a987653210123456789aba98456789a98765,0x89a987621012345656789a987345678987654,0x789a987101234565456789876234567876543,0x6789876012345654345678765123456765432,0x6543210676543212567898765567898765434,0x54321017876543236789a98766789a9876545,0x4321012898765434789a98765789aba987656,0x32101239a987654589a98765489aba9876567,0x210123489a987656789876543789a98765456,0x1012345789a98765678765432678987654345,0x123456678987654567654321567876543234]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw3_ranks_valid : RankBundleValid 37 rawPatch3.target.edges raw3Ranks := by
  decide +kernel
abbrev raw3FastOracle : Fin 37 → Fin 37 → Option (List (Fin 37)) := rankBundleOracle raw3Ranks
abbrev raw3CompactLengthOracle : Fin 37 → Fin 37 → Option ℕ := packedRanks raw3Ranks.ranks
theorem raw3_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch3.target.vertexCount rawPatch3.target.edges) raw3FastOracle := rankBundle_oracle_valid raw3_ranks_valid
theorem raw3_compact_length_summary : LengthSummaryValid raw3FastOracle raw3CompactLengthOracle :=
  rankBundle_length_summary raw3_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw4Ranks : RankBundle := ⟨0xfe043f85ffe07bf7d5fdc2ff75bfdc6bf6d9fda63f657fd85bf5d579607f4c0fd44bf4d1fd242144ffd03bf3cdfce33f34274a03f2c9fca23f247fc81bf1c5fc613f143fc408c0c15420142c1,#[0x6543234565432123456543123456543210,0x5432345654321234565432234565432101,0x6543456765432345654321345654321012,0x7654567876543456765432456543210123,0x8765678987654567876543565432101234,0x9876789a98765678987654654321012345,0xa9876789a9876789a98765543210123456,0xba9856789a9876789a9876432101234565,0xa98745678987656789a987321012345654,0x9876345678765456789876210123456543,0x8765234567654345678765101234565432,0x7654123456543234567654012345654321,0x5654567876543456543210456765432123,0x4565678987654565432101567876543234,0x3456789a98765654321012678987654345,0x234589aba9876543210123789a98765456,0x1234789a987654321012346789a9876565,0x23456789a987632101234556789a987654,0x3456567898765210123456456789876543,0x4565456787654101234565345678765432,0x5654345676543012345654234567654321,0x4321456543210345656543345676543212,0x5432565432101456767654456787654323,0x6543654321012567878765567898765434,0x76545432101236789898766789a9876545,0x8765432101234789a9a98756789a987656,0x98763210123456789aba98456789a98765,0xa98721012345656789a987345678987654,0x9876101234565456789876234567876543,0x8765012345654345678765123456765432,0x3210567654321456545654456787654323,0x2101678765432565434565567898765434,0x10127898765436543234566789a9876545,0x12389a987654543212345789aba987656]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw4_ranks_valid : RankBundleValid 34 rawPatch4.target.edges raw4Ranks := by
  decide +kernel
abbrev raw4FastOracle : Fin 34 → Fin 34 → Option (List (Fin 34)) := rankBundleOracle raw4Ranks
abbrev raw4CompactLengthOracle : Fin 34 → Fin 34 → Option ℕ := packedRanks raw4Ranks.ranks
theorem raw4_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch4.target.vertexCount rawPatch4.target.edges) raw4FastOracle := rankBundle_oracle_valid raw4_ranks_valid
theorem raw4_compact_length_summary : LengthSummaryValid raw4FastOracle raw4CompactLengthOracle :=
  rankBundle_length_summary raw4_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw5Ranks : RankBundle := ⟨0xfd81ff657fd85bf5d5fd607f4c0fd44bf4d1fd243f44ffd03bf3cdfce33f342fca03f2c9fca23f2476481bf1c5fc613f143fc408c0c15420142c1,#[0x65432123456543123456543210,0x54321234565432234565432101,0x65432345654321345654321012,0x56543456765432456543210123,0x45654567876543565432101234,0x34565678987654654321012345,0x23456789a98765543210123456,0x123456789a9876432101234565,0x2345656789a987321012345654,0x34565456789876210123456543,0x45654345678765101234565432,0x56543234567654012345654321,0x76543456543210456765432123,0x87654565432101567876543234,0x98765654321012678987654345,0xa9876543210123789a98765456,0xba9874321012346789a9876565,0xa987632101234556789a987654,0x98765210123456456789876543,0x87654101234565345678765432,0x76543012345654234567654321,0x43210345676543345656543212,0x32101456787654456545654323,0x21012567898765565434565434,0x101236789a9876654323456545,0x1234789aba987543212345656]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw5_ranks_valid : RankBundleValid 26 rawPatch5.target.edges raw5Ranks := by
  decide +kernel
abbrev raw5FastOracle : Fin 26 → Fin 26 → Option (List (Fin 26)) := rankBundleOracle raw5Ranks
abbrev raw5CompactLengthOracle : Fin 26 → Fin 26 → Option ℕ := packedRanks raw5Ranks.ranks
theorem raw5_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch5.target.vertexCount rawPatch5.target.edges) raw5FastOracle := rankBundle_oracle_valid raw5_ranks_valid
theorem raw5_compact_length_summary : LengthSummaryValid raw5FastOracle raw5CompactLengthOracle :=
  rankBundle_length_summary raw5_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw6Ranks : RankBundle := ⟨0xfe033f85ffe07bf7ddfde73f75bfdc6bf6d5fd81ff657fd85bf5d569607f4c0fd44bf4d1fd243f44ffd03bf3cdfce321342fca03f2c9fca23f2476481bf1c5fc613f143fc408c0c15420142c1,#[0x4567654365432123456543123456543210,0x3456543254321234565432234565432101,0x2345654365432345654321345654321012,0x3456765456543456765432456543210123,0x4567876545654567876543565432101234,0x5678987634565678987654654321012345,0x6789a98723456789a98765543210123456,0x789a9876123456789a9876432101234565,0x89aba9872345656789a987321012345654,0x789a987634565456789876210123456543,0x6789876545654345678765101234565432,0x5678765456543234567654012345654321,0x1234565476543456543210456765432123,0x2345676587654565432101567876543234,0x3456787698765654321012678987654345,0x45678987a9876543210123789a98765456,0x56789a98ba9874321012346789a9876565,0x6789a987a987632101234556789a987654,0x789a987698765210123456456789876543,0x6789876587654101234565345678765432,0x5678765476543012345654234567654321,0x4565432143210345676543345656543212,0x5676543232101456787654456545654323,0x6787654321012567898765565434565434,0x78987654101236789a9876654323456545,0x89a9876501234789aba987543212345656,0x5654321054321456787654456767654323,0x6543210165432567898765567878765434,0x54321012765436789a9876678989876545,0x4321012387654789a98765789a9a987656,0x321012349876589a98765489aba9876567,0x21012345a9876789876543789a98765456,0x1012345698765678765432678987654345,0x123456587654567654321567876543234]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw6_ranks_valid : RankBundleValid 34 rawPatch6.target.edges raw6Ranks := by
  decide +kernel
abbrev raw6FastOracle : Fin 34 → Fin 34 → Option (List (Fin 34)) := rankBundleOracle raw6Ranks
abbrev raw6CompactLengthOracle : Fin 34 → Fin 34 → Option ℕ := packedRanks raw6Ranks.ranks
theorem raw6_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch6.target.vertexCount rawPatch6.target.edges) raw6FastOracle := rankBundle_oracle_valid raw6_ranks_valid
theorem raw6_compact_length_summary : LengthSummaryValid raw6FastOracle raw6CompactLengthOracle :=
  rankBundle_length_summary raw6_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw7Ranks : RankBundle := ⟨0xfdc43f75bfdc6bf6d5fd81ff657fd85bf5d569607f4c0fd44bf4d1fd241d44ffd03bf3cdfce33f342fca03f2c9fca23f2476481bf1c5fc613f143fc408c0c15420142c1,#[0x654365432123456543123456543210,0x543254321234565432234565432101,0x654365432345654321345654321012,0x765456543456765432456543210123,0x876545654567876543565432101234,0x987634565678987654654321012345,0xa98723456789a98765543210123456,0x9876123456789a9876432101234565,0xa9872345656789a987321012345654,0x987634565456789876210123456543,0x876545654345678765101234565432,0x765456543234567654012345654321,0x565476543456543210456765432123,0x456587654565432101567876543234,0x345698765654321012678987654345,0x2345a9876543210123789a98765456,0x1234987654321012346789a9876565,0x2345a987632101234556789a987654,0x345698765210123456456789876543,0x456587654101234565345678765432,0x565476543012345654234567654321,0x432143210345656543345656543212,0x543232101456767654456545654323,0x654321012567878765565434565434,0x765410123678989876654323456545,0x876501234789a9a987543212345656,0x321054321456545654456767654323,0x210165432565434565567878765434,0x101276543654323456678989876545,0x12387654543212345789a9a987656]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw7_ranks_valid : RankBundleValid 30 rawPatch7.target.edges raw7Ranks := by
  decide +kernel
abbrev raw7FastOracle : Fin 30 → Fin 30 → Option (List (Fin 30)) := rankBundleOracle raw7Ranks
abbrev raw7CompactLengthOracle : Fin 30 → Fin 30 → Option ℕ := packedRanks raw7Ranks.ranks
theorem raw7_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch7.target.vertexCount rawPatch7.target.edges) raw7FastOracle := rankBundle_oracle_valid raw7_ranks_valid
theorem raw7_compact_length_summary : LengthSummaryValid raw7FastOracle raw7CompactLengthOracle :=
  rankBundle_length_summary raw7_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw8Ranks : RankBundle := ⟨0x3faddfecabfae9feaa3fa67fe89bf9d3fe40ff963fe48bf8e1fe283f85ffe07bf7d5b1c2ff75bfdc6bf6d9fda63f657fd85bf5d579607f4c09944bf4d1fd243f44ffd03bf3cdfce33f34274a03f2c9fca23f247fc81bf1c5fc613f14394408c0c15420142c1,#[0x345654345676543234565432123456543123456543210,0x456765434565432345654321234565432234565432101,0x567876523456543456765432345654321345654321012,0x678987612345654567876543456765432456543210123,0x789a98723456765678987654567876543565432101234,0x89aba9834567876789a98765678987654654321012345,0x789aba9456789876789a9876789a98765543210123456,0x6789a9856789a9856789a9876789a9876432101234565,0x56789876789a98745678987656789a987321012345654,0x4567876789a9876345678765456789876210123456543,0x345676567898765234567654345678765101234565432,0x234565456787654123456543234567654012345654321,0x678987634567654567876543456543210456765432123,0x789a98745678765678987654565432101567876543234,0x89a987656789876789a98765654321012678987654345,0x9a987656789a98789aba9876543210123789a98765456,0x8987654789aba98789aba9874321012346789a9876565,0x787654389aba9876789a987632101234556789a987654,0x6765432789a9876567898765210123456456789876543,0x565432167898765456787654101234565345678765432,0x456543256787654345676543012345654234567654321,0x567876545654321456543210345676543345676543212,0x678987656765432565432101456787654456787654323,0x789a98767876543654321012567898765567898765434,0x6789a98789876545432101236789a98766789a9876545,0x56789a989a98765432101234789aba98756789a987656,0x45678989aba98763210123456789aba98456789a98765,0x345678789aba98721012345656789a987345678987654,0x2345676789a9876101234565456789876234567876543,0x123456567898765012345654345678765123456765432,0x678987656543210567654321456787654456787654323,0x789a98765432101678765432567898765567898765434,0x89aba98543210127898765436789a98766789a9876545,0x9abfba94321012389a987654789aba987789a98765656,0xabfffba321012349aba9876589aba987689a987654567,0x9abfba92101234589aba9876789a98765789876543456,0x89aba9810123456789a98765678987654678765432345,0x789a98701234565678987654567876543567654321234,0x6543210789a9876567898765212345676456789876543,0x543210189aba9876789a987632345678756789a987654,0x43210129abfba9856789a9874345678986789aba98765,0x3210123abfffba9456789a985456789a956789aba9876,0x21012349abfba98345678987656789a98456789a98765,0x101234589aba98723456787656789a987345678987654,0x123456789a9876123456765456789876234567876543]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw8_ranks_valid : RankBundleValid 45 rawPatch8.target.edges raw8Ranks := by
  decide +kernel
abbrev raw8FastOracle : Fin 45 → Fin 45 → Option (List (Fin 45)) := rankBundleOracle raw8Ranks
abbrev raw8CompactLengthOracle : Fin 45 → Fin 45 → Option ℕ := packedRanks raw8Ranks.ranks
theorem raw8_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch8.target.vertexCount rawPatch8.target.edges) raw8FastOracle := rankBundle_oracle_valid raw8_ranks_valid
theorem raw8_compact_length_summary : LengthSummaryValid raw8FastOracle raw8CompactLengthOracle :=
  rankBundle_length_summary raw8_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw9Ranks : RankBundle := ⟨0xfea2bfae9feaa3fa67fe89bf9e5fe64ff8c3fe48bf8e1fe283f85ffe07bf7d6fdc2ff75bfdc6bf6d9fda63f657fd859e5d5fd607f4c09544bf4d1fd243f44ffd03bf3cdfce33f34274a02b2c9fca23f247fc81bf1c5fc613f14390408c0c15420142c1,#[0x34565434567654234565432123456543123456543210,0x45676543456543345654321234565432234565432101,0x56787652345654456765432345654321345654321012,0x67898761234565567876543456765432456543210123,0x789a9872345676678987654567876543565432101234,0x6789a983456787789a98765678987654654321012345,0x56789a945678986789a9876789a98765543210123456,0x456789856789a956789a9876789a9876432101234565,0x34567876789a9845678987656789a987321012345654,0x2345676789a987345678765456789876210123456543,0x12345656789876234567654345678765101234565432,0x23456545678765123456543234567654012345654321,0x67898763456765567876543456543210456765432123,0x789a9874567876678987654565432101567876543234,0x89a98765678987789a98765654321012678987654345,0x9a987656789a9889aba9876543210123789a98765456,0x8987654789aba9789aba9874321012346789a9876565,0x787654389aba986789a987632101234556789a987654,0x6765432789a987567898765210123456456789876543,0x56543216789876456787654101234565345678765432,0x45654325678765345676543012345654234567654321,0x56787654565432456543210345676543345676543212,0x67898765654321565432101456787654456787654323,0x789a9876765432654321012567898765567898765434,0x89aba9878765435432101236789a98766789a9876545,0x789aba98987654432101234789aba98756789a987656,0x6789a989a987653210123456789aba98456789a98765,0x567898789a987621012345656789a987345678987654,0x4567876789a987101234565456789876234567876543,0x34567656789876012345654345678765123456765432,0x789a9876543210676543212567898765567898765434,0x89aba9854321017876543236789a98766789a9876545,0x9abfba94321012898765434789aba987789a98765656,0xabfffba32101239a987654589aba987689a987654567,0x9abfba9210123489a987656789a98765789876543456,0x89aba981012345789a98765678987654678765432345,0x789a9870123456678987654567876543567654321234,0x6543210789a987567898765212345676456789876543,0x543210189aba986789a987632345678756789a987654,0x43210129abfba9789aba987434567898656789a98765,0x3210123abfffba6789aba985456789a95456789a9876,0x21012349abfba956789a987656789a98434567898765,0x101234589aba9845678987656789a987323456787654,0x123456789a987345678765456789876212345676543]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw9_ranks_valid : RankBundleValid 44 rawPatch9.target.edges raw9Ranks := by
  decide +kernel
abbrev raw9FastOracle : Fin 44 → Fin 44 → Option (List (Fin 44)) := rankBundleOracle raw9Ranks
abbrev raw9CompactLengthOracle : Fin 44 → Fin 44 → Option ℕ := packedRanks raw9Ranks.ranks
theorem raw9_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch9.target.vertexCount rawPatch9.target.edges) raw9FastOracle := rankBundle_oracle_valid raw9_ranks_valid
theorem raw9_compact_length_summary : LengthSummaryValid raw9FastOracle raw9CompactLengthOracle :=
  rankBundle_length_summary raw9_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw10Ranks : RankBundle := ⟨0x3facafecabfae9feaa3fa67fe89bf9e5fe653f8ccfe48bf8e1fe283f85ffe07bf7d6fdc2ff75bfdc6bf6d9fda63f657fd859e5d5fd60654c0fd44bf4d1fd243f44ffd03bf3cdfce32434274a02c2c9fca23f247fc81bf1c5fc613f143fc408c0c15420142c1,#[0x345654324567654234565432123456543123456543210,0x456765433456543345654321234565432234565432101,0x567876542345654456765432345654321345654321012,0x678987653456765567876543456765432456543210123,0x789a98764567876678987654567876543565432101234,0x6789a9875678987789a98765678987654654321012345,0x56789a986789a986789a9876789a98765543210123456,0x45678987789aba956789a9876789a9876432101234565,0x3456787689aba9845678987656789a987321012345654,0x23456765789a987345678765456789876210123456543,0x123456546789876234567654345678765101234565432,0x234565435678765123456543234567654012345654321,0x678987651234565567876543456543210456765432123,0x789a98762345676678987654565432101567876543234,0x89aba9873456787789a98765654321012678987654345,0x9aba9876456789889aba9876543210123789a98765456,0x89a9876556789a9789aba9874321012346789a9876565,0x789876546789a986789a987632101234556789a987654,0x67876543789a987567898765210123456456789876543,0x567654326789876456787654101234565345678765432,0x456543215678765345676543012345654234567654321,0x567876544565432456543210345676543345676543212,0x678987655654321565432101456787654456787654323,0x789a98766765432654321012567898765567898765434,0x89aba98778765435432101236789a98766789a9876545,0x789aba988987654432101234789aba98756789a987656,0x6789a9879a987653210123456789aba98456789a98765,0x5678987689a987621012345656789a987345678987654,0x45678765789a987101234565456789876234567876543,0x345676546789876012345654345678765123456765432,0x789a98766543210676543212567898765567898765434,0x89aba98754321017876543236789a98766789a9876545,0x9abfba984321012898765434789a98765789aba987656,0xabfffba932101239a987654589a98765489aba9876567,0x9abfba98210123489a987656789876543789a98765456,0x89aba9871012345789a98765678765432678987654345,0x789a98760123456678987654567654321567876543234,0x565432106789876456787654123456765345678765432,0x65432101789a987567898765234567876456789876543,0x5432101289aba986789a987634567898756789a987654,0x432101239abfba9789aba987456789a98656789a98765,0x32101234abfffba6789aba9856789aba95456789a9876,0x210123459abfba956789a9876789aba98434567898765,0x1012345689aba9845678987656789a987323456787654,0x1234565789a987345678765456789876212345676543]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw10_ranks_valid : RankBundleValid 45 rawPatch10.target.edges raw10Ranks := by
  decide +kernel
abbrev raw10FastOracle : Fin 45 → Fin 45 → Option (List (Fin 45)) := rankBundleOracle raw10Ranks
abbrev raw10CompactLengthOracle : Fin 45 → Fin 45 → Option ℕ := packedRanks raw10Ranks.ranks
theorem raw10_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch10.target.vertexCount rawPatch10.target.edges) raw10FastOracle := rankBundle_oracle_valid raw10_ranks_valid
theorem raw10_compact_length_summary : LengthSummaryValid raw10FastOracle raw10CompactLengthOracle :=
  rankBundle_length_summary raw10_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw11Ranks : RankBundle := ⟨0xfe02ff85ffe07bf7ddfde73f75bfdc6bf6d3fd81ff657fd85bf5d5fd607f4c06944bf4d1fd243f44ffd03bf3cdfce33f34284a03f2c9fca23f2476481bf1c5fc613f143fc408c0c15420142c1,#[0x2345654365432123456543123456543210,0x3456765454321234565432234565432101,0x4567876565432345654321345654321012,0x5678987656543456765432456543210123,0x6789a98745654567876543565432101234,0x789aba9834565678987654654321012345,0x6789aba923456789a98765543210123456,0x56789a98123456789a9876432101234565,0x456789872345656789a987321012345654,0x3456787634565456789876210123456543,0x2345676545654345678765101234565432,0x1234565456543234567654012345654321,0x5678987676543456543210456765432123,0x6789a98787654565432101567876543234,0x789a987698765654321012678987654345,0x89a98765a9876543210123789a98765456,0x78987654ba9874321012346789a9876565,0x67876543a987632101234556789a987654,0x5676543298765210123456456789876543,0x4565432187654101234565345678765432,0x3456543276543012345654234567654321,0x4567876543210345676543345656543212,0x5678987632101456787654456545654323,0x6789a98721012567898765565434565434,0x789aba98101236789a9876654323456545,0x6789aba901234789aba987543212345656,0x5654321098765212345676456789876543,0x65432101a987632345678756789a987654,0x54321012ba9874345678986789aba98765,0x43210123aba985456789a956789aba9876,0x321012349a987656789a98456789a98765,0x210123458987656789a987345678987654,0x1012345678765456789876234567876543,0x123456567654345678765123456765432]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw11_ranks_valid : RankBundleValid 34 rawPatch11.target.edges raw11Ranks := by
  decide +kernel
abbrev raw11FastOracle : Fin 34 → Fin 34 → Option (List (Fin 34)) := rankBundleOracle raw11Ranks
abbrev raw11CompactLengthOracle : Fin 34 → Fin 34 → Option ℕ := packedRanks raw11Ranks.ranks
theorem raw11_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch11.target.vertexCount rawPatch11.target.edges) raw11FastOracle := rankBundle_oracle_valid raw11_ranks_valid
theorem raw11_compact_length_summary : LengthSummaryValid raw11FastOracle raw11CompactLengthOracle :=
  rankBundle_length_summary raw11_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw12Ranks : RankBundle := ⟨0x3f7cafe07bf7ddfde73f75bfdc6bf6d3fd81ff657fd85bf5d5fd607f4c06944bf4d1fd243f44ffd03bf3cdfce33f342fca0202c9fca23f2476481bf1c5fc613f143fc408c0c15420142c1,#[0x345654365432123456543123456543210,0x456765454321234565432234565432101,0x567876565432345654321345654321012,0x678987656543456765432456543210123,0x789a98745654567876543565432101234,0x6789a9834565678987654654321012345,0x56789a923456789a98765543210123456,0x4567898123456789a9876432101234565,0x34567872345656789a987321012345654,0x234567634565456789876210123456543,0x123456545654345678765101234565432,0x234565456543234567654012345654321,0x678987676543456543210456765432123,0x789a98787654565432101567876543234,0x89a987698765654321012678987654345,0x9a98765a9876543210123789a98765456,0x8987654ba9874321012346789a9876565,0x7876543a987632101234556789a987654,0x676543298765210123456456789876543,0x565432187654101234565345678765432,0x456543276543012345654234567654321,0x567876543210345676543345656543212,0x678987632101456787654456545654323,0x789a98721012567898765565434565434,0x6789a98101236789a9876654323456545,0x56789a901234789aba987543212345656,0x654321098765212345676456789876543,0x5432101a987632345678756789a987654,0x43210129a987434567898656789a98765,0x321012389a985456789a95456789a9876,0x210123478987656789a98434567898765,0x10123456787656789a987323456787654,0x12345656765456789876212345676543]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw12_ranks_valid : RankBundleValid 33 rawPatch12.target.edges raw12Ranks := by
  decide +kernel
abbrev raw12FastOracle : Fin 33 → Fin 33 → Option (List (Fin 33)) := rankBundleOracle raw12Ranks
abbrev raw12CompactLengthOracle : Fin 33 → Fin 33 → Option ℕ := packedRanks raw12Ranks.ranks
theorem raw12_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch12.target.vertexCount rawPatch12.target.edges) raw12FastOracle := rankBundle_oracle_valid raw12_ranks_valid
theorem raw12_compact_length_summary : LengthSummaryValid raw12FastOracle raw12CompactLengthOracle :=
  rankBundle_length_summary raw12_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw13Ranks : RankBundle := ⟨0x3f8cafe48bf8e1fe283f85ffe07bf7d3fdc43f75bfdc6bf6d5fd81ff657fd85bf5d569607f4c07944bf4d1fd241d44ffd03bf3cdfce33f342fca0242c9fca23f2476481bf1c5fc613f143fc408c0c15420142c1,#[0x3456543654365432123456543123456543210,0x4567654543254321234565432234565432101,0x5678765654365432345654321345654321012,0x6789876765456543456765432456543210123,0x789a987876545654567876543565432101234,0x6789a98987634565678987654654321012345,0x56789a9a98723456789a98765543210123456,0x45678989876123456789a9876432101234565,0x3456787a9872345656789a987321012345654,0x2345676987634565456789876210123456543,0x1234565876545654345678765101234565432,0x2345654765456543234567654012345654321,0x6789876565476543456543210456765432123,0x789a987456587654565432101567876543234,0x89a9876345698765654321012678987654345,0x9a987652345a9876543210123789a98765456,0x89876541234987654321012346789a9876565,0x78765432345a987632101234556789a987654,0x6765432345698765210123456456789876543,0x5654321456587654101234565345678765432,0x4565432565476543012345654234567654321,0x5678765432143210345656543345656543212,0x6789876543232101456767654456545654323,0x789a987654321012567878765565434565434,0x6789a98765410123678989876654323456545,0x56789a9876501234789a9a987543212345656,0x6789876321054321456545654456767654323,0x789a987210165432565434565567878765434,0x89a9876101276543654323456678989876545,0x9a98765012387654543212345789a9a987656,0x6543210567698765212345676456789876543,0x54321016787a987632345678756789a987654,0x432101278989a987434567898656789a98765,0x321012389a989a985456789a95456789a9876,0x21012349a9878987656789a98434567898765,0x1012345a9876787656789a987323456787654,0x123456987656765456789876212345676543]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw13_ranks_valid : RankBundleValid 37 rawPatch13.target.edges raw13Ranks := by
  decide +kernel
abbrev raw13FastOracle : Fin 37 → Fin 37 → Option (List (Fin 37)) := rankBundleOracle raw13Ranks
abbrev raw13CompactLengthOracle : Fin 37 → Fin 37 → Option ℕ := packedRanks raw13Ranks.ranks
theorem raw13_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch13.target.vertexCount rawPatch13.target.edges) raw13FastOracle := rankBundle_oracle_valid raw13_ranks_valid
theorem raw13_compact_length_summary : LengthSummaryValid raw13FastOracle raw13CompactLengthOracle :=
  rankBundle_length_summary raw13_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw14Ranks : RankBundle := ⟨0x3fc44ff2c3fc6fff0bbfbedfeeb3fb4dfea2bfae9feaa3fa67fe89bf9e5fe64ff8c3fe48bf8e1fe283f85ffe07bf7d6fdc2ff75bfdc6bf6d9fda63f657fd859e5d5fd607f4c09544bf4d1fd243f44ffd03bf3cdb0e33f34274a02b2c9fca23f247fc81bf1c5fc613214390408c0c15420142c1,#[0x567876534565434567654234565432123456543123456543210,0x456765445676543456543345654321234565432234565432101,0x345654356787652345654456765432345654321345654321012,0x234565467898761234565567876543456765432456543210123,0x1234565789a9872345676678987654567876543565432101234,0x23456766789a983456787789a98765678987654654321012345,0x345678756789a945678986789a9876789a98765543210123456,0x4567898456789856789a956789a9876789a9876432101234565,0x56789a934567876789a9845678987656789a987321012345654,0x6789a982345676789a987345678765456789876210123456543,0x789a98712345656789876234567654345678765101234565432,0x678987623456545678765123456543234567654012345654321,0x456543267898763456765567876543456543210456765432123,0x5654321789a9874567876678987654565432101567876543234,0x676543289a98765678987789a98765654321012678987654345,0x78765439a987656789a9889aba9876543210123789a98765456,0x89876548987654789aba9789aba9874321012346789a9876565,0x9a98765787654389aba986789a987632101234556789a987654,0x89a98766765432789a987567898765210123456456789876543,0x789a98756543216789876456787654101234565345678765432,0x678987645654325678765345676543012345654234567654321,0x567876556787654565432456543210345676543345676543212,0x678987667898765654321565432101456787654456787654323,0x789a987789a9876765432654321012567898765567898765434,0x89aba9889aba9878765435432101236789a98766789a9876545,0x9abfba9789aba98987654432101234789aba98756789a987656,0xabfffba6789a989a987653210123456789aba98456789a98765,0x9abfba9567898789a987621012345656789a987345678987654,0x89aba984567876789a987101234565456789876234567876543,0x789a98734567656789876012345654345678765123456765432,0x789a987789a9876543210676543212567898765567898765434,0x89aba9889aba9854321017876543236789a98766789a9876545,0x789aba99abfba94321012898765434789aba987789a98765656,0x6789a98abfffba32101239a987654589aba987689a987654567,0x56789879abfba9210123489a987656789a98765789876543456,0x456787689aba981012345789a98765678987654678765432345,0x3456765789a9870123456678987654567876543567654321234,0x89aba986543210789a987567898765212345676456789876543,0x9abfba9543210189aba986789a987632345678756789a987654,0xabfffba43210129abfba9789aba987434567898656789a98765,0xbfffffb3210123abfffba6789aba985456789a95456789a9876,0xabfffba21012349abfba956789a987656789a98434567898765,0x9abfba9101234589aba9845678987656789a987323456787654,0x89aba980123456789a987345678765456789876212345676543,0x654321089aba985678987789a98765676543212678987654345,0x54321019abfba96789a9889aba9876787654323789a98765456,0x4321012abfffba789aba99abfba98789876543489a987656567,0x3210123bfffffb6789abaabfffba989a98765459a9876545678,0x2101234abfffba56789a99abfba98789a987656898765434567,0x10123459abfba9456789889aba9876789a98765787654323456,0x12345689aba983456787789a98765678987654676543212345]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_ranks_valid : RankBundleValid 51 rawPatch14.target.edges raw14Ranks := by
  decide +kernel
abbrev raw14FastOracle : Fin 51 → Fin 51 → Option (List (Fin 51)) := rankBundleOracle raw14Ranks
abbrev raw14CompactLengthOracle : Fin 51 → Fin 51 → Option ℕ := packedRanks raw14Ranks.ranks
theorem raw14_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch14.target.vertexCount rawPatch14.target.edges) raw14FastOracle := rankBundle_oracle_valid raw14_ranks_valid
theorem raw14_compact_length_summary : LengthSummaryValid raw14FastOracle raw14CompactLengthOracle :=
  rankBundle_length_summary raw14_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw15Ranks : RankBundle := ⟨0x3f9c4fe89bf9e5fe693f963fe48bf8cdfe02ff85ffe07bf7ddfde73f75bfdc6bf6d3fd81ff657fd85bf5d5fd607f4c06944bf4d1fd243f44ffd03bf3cd88e33f34284a03f2c9fca23f2476481bf1c5fc6128143fc408c0c15420142c1,#[0x56787652345654365432123456543123456543210,0x45676543456765454321234565432234565432101,0x34565434567876565432345654321345654321012,0x23456545678987656543456765432456543210123,0x12345656789a98745654567876543565432101234,0x2345676789aba9834565678987654654321012345,0x34567876789aba923456789a98765543210123456,0x456789856789a98123456789a9876432101234565,0x56789a9456789872345656789a987321012345654,0x6789a983456787634565456789876210123456543,0x789a9872345676545654345678765101234565432,0x67898761234565456543234567654012345654321,0x45654325678987676543456543210456765432123,0x56543216789a98787654565432101567876543234,0x6765432789a987698765654321012678987654345,0x787654389a98765a9876543210123789a98765456,0x898765478987654ba9874321012346789a9876565,0x9a9876567876543a987632101234556789a987654,0x89a98765676543298765210123456456789876543,0x789a9874565432187654101234565345678765432,0x67898763456543276543012345654234567654321,0x56787654567876543210345676543345656543212,0x67898765678987632101456787654456545654323,0x789a9876789a98721012567898765565434565434,0x6789a98789aba98101236789a9876654323456545,0x56789a96789aba901234789aba987543212345656,0x89aba985654321098765212345676456789876543,0x9abfba965432101a987632345678756789a987654,0xabfffba54321012ba9874345678986789aba98765,0xbfffffb43210123aba985456789a956789aba9876,0xabfffba321012349a987656789a98456789a98765,0x9abfba9210123458987656789a987345678987654,0x89aba981012345678765456789876234567876543,0x789a9870123456567654345678765123456765432,0x6543210789aba9898765676543212678987654345,0x543210189abfba9a9876787654323789a98765456,0x43210129abfffba9a98789876543489a987656567,0x3210123abfffffb89a989a98765459a9876545678,0x21012349abfffba7898789a987656898765434567,0x101234589abfba967876789a98765787654323456,0x123456789aba9856765678987654676543212345]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw15_ranks_valid : RankBundleValid 41 rawPatch15.target.edges raw15Ranks := by
  decide +kernel
abbrev raw15FastOracle : Fin 41 → Fin 41 → Option (List (Fin 41)) := rankBundleOracle raw15Ranks
abbrev raw15CompactLengthOracle : Fin 41 → Fin 41 → Option ℕ := packedRanks raw15Ranks.ranks
theorem raw15_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch15.target.vertexCount rawPatch15.target.edges) raw15FastOracle := rankBundle_oracle_valid raw15_ranks_valid
theorem raw15_compact_length_summary : LengthSummaryValid raw15FastOracle raw15CompactLengthOracle :=
  rankBundle_length_summary raw15_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw16Ranks : RankBundle := ⟨0x3f9c3fe89bf9e5fe693f963fe48bf8e1fe237f7cafe07bf7ddfde73f75bfdc6bf6d3fd81ff657fd85bf5d5fd607f4c06944bf4d1fd243f44ffd03bf3cd84e33f342fca0202c9fca23f2476481bf1c5fc613f143a0408c0c15420142c1,#[0x45678765345654365432123456543123456543210,0x34567654456765454321234565432234565432101,0x23456543567876565432345654321345654321012,0x12345654678987656543456765432456543210123,0x23456765789a98745654567876543565432101234,0x345678766789a9834565678987654654321012345,0x4567898756789a923456789a98765543210123456,0x56789a984567898123456789a9876432101234565,0x6789aba934567872345656789a987321012345654,0x789aba98234567634565456789876210123456543,0x6789a987123456545654345678765101234565432,0x56789876234565456543234567654012345654321,0x34565432678987676543456543210456765432123,0x45654321789a98787654565432101567876543234,0x5676543289a987698765654321012678987654345,0x678765439a98765a9876543210123789a98765456,0x789876548987654ba9874321012346789a9876565,0x89a987657876543a987632101234556789a987654,0x789a9876676543298765210123456456789876543,0x6789a987565432187654101234565345678765432,0x56789876456543276543012345654234567654321,0x45678765567876543210345676543345656543212,0x56789876678987632101456787654456545654323,0x6789a987789a98721012567898765565434565434,0x789aba986789a98101236789a9876654323456545,0x6789aba956789a901234789aba987543212345656,0x789aba98654321098765212345676456789876543,0x89abfba95432101a987632345678756789a987654,0x9abfffba43210129a987434567898656789a98765,0xabfffffb321012389a985456789a95456789a9876,0x9abfffba210123478987656789a98434567898765,0x89abfba910123456787656789a987323456787654,0x789aba98012345656765456789876212345676543,0x5654321089aba9898765676543212678987654345,0x654321019abfba9a9876787654323789a98765456,0x54321012abfffbaba98789876543489aba9876567,0x43210123bfffffbaba989a98765459aba98765678,0x32101234abfffba9a98789a98765689a987654567,0x210123459abfba989876789a98765789876543456,0x1012345689aba9878765678987654678765432345,0x1234565789a98767654567876543567654321234]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw16_ranks_valid : RankBundleValid 41 rawPatch16.target.edges raw16Ranks := by
  decide +kernel
abbrev raw16FastOracle : Fin 41 → Fin 41 → Option (List (Fin 41)) := rankBundleOracle raw16Ranks
abbrev raw16CompactLengthOracle : Fin 41 → Fin 41 → Option ℕ := packedRanks raw16Ranks.ranks
theorem raw16_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch16.target.vertexCount rawPatch16.target.edges) raw16FastOracle := rankBundle_oracle_valid raw16_ranks_valid
theorem raw16_compact_length_summary : LengthSummaryValid raw16FastOracle raw16CompactLengthOracle :=
  rankBundle_length_summary raw16_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw17Ranks : RankBundle := ⟨0xfe613f9e5fe693f963fe48bf8e1fe237f7cafe07bf7ddfde73f75bfdc6bf6d3fd81ff657fd85bf5d5fd607f4c06944bf4d1fd243f44ffd03bf3cd84e33f342fca0202c9fca23f2476481bf1c5fc6127143fc408c0c15420142c1,#[0x5678765345654365432123456543123456543210,0x4567654456765454321234565432234565432101,0x3456543567876565432345654321345654321012,0x2345654678987656543456765432456543210123,0x1234565789a98745654567876543565432101234,0x23456766789a9834565678987654654321012345,0x345678756789a923456789a98765543210123456,0x45678984567898123456789a9876432101234565,0x56789a934567872345656789a987321012345654,0x6789a98234567634565456789876210123456543,0x789a987123456545654345678765101234565432,0x6789876234565456543234567654012345654321,0x4565432678987676543456543210456765432123,0x5654321789a98787654565432101567876543234,0x676543289a987698765654321012678987654345,0x78765439a98765a9876543210123789a98765456,0x89876548987654ba9874321012346789a9876565,0x9a987657876543a987632101234556789a987654,0x89a9876676543298765210123456456789876543,0x789a987565432187654101234565345678765432,0x6789876456543276543012345654234567654321,0x5678765567876543210345676543345656543212,0x6789876678987632101456787654456545654323,0x789a987789a98721012567898765565434565434,0x6789a986789a98101236789a9876654323456545,0x56789a956789a901234789aba987543212345656,0x89aba98654321098765212345676456789876543,0x9abfba95432101a987632345678756789a987654,0xabfffba43210129a987434567898656789a98765,0xbfffffb321012389a985456789a95456789a9876,0xabfffba210123478987656789a98434567898765,0x9abfba910123456787656789a987323456787654,0x89aba98012345656765456789876212345676543,0x654321089aba9898765676543212678987654345,0x54321019abfba9a9876787654323789a98765456,0x4321012abfffba9a98789876543489a987656567,0x3210123bfffffb89a989a98765459a9876545678,0x2101234abfffba7898789a987656898765434567,0x10123459abfba967876789a98765787654323456,0x12345689aba9856765678987654676543212345]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw17_ranks_valid : RankBundleValid 40 rawPatch17.target.edges raw17Ranks := by
  decide +kernel
abbrev raw17FastOracle : Fin 40 → Fin 40 → Option (List (Fin 40)) := rankBundleOracle raw17Ranks
abbrev raw17CompactLengthOracle : Fin 40 → Fin 40 → Option ℕ := packedRanks raw17Ranks.ranks
theorem raw17_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch17.target.vertexCount rawPatch17.target.edges) raw17FastOracle := rankBundle_oracle_valid raw17_ranks_valid
theorem raw17_compact_length_summary : LengthSummaryValid raw17FastOracle raw17CompactLengthOracle :=
  rankBundle_length_summary raw17_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw18Ranks : RankBundle := ⟨0xfea13fae9feaa3fa67fe89bf9e5fe637f8cafe48bf8e1fe283f85ffe07bf7d3fdc43f75bfdc6bf6d5fd81ff657fd85bf5d569607f4c07944bf4d1fd241d44ffd03bf3cd94e33f342fca0242c9fca23f2476481bf1c5fc612b143fc408c0c15420142c1,#[0x56787653456543654365432123456543123456543210,0x45676544567654543254321234565432234565432101,0x34565435678765654365432345654321345654321012,0x23456546789876765456543456765432456543210123,0x1234565789a987876545654567876543565432101234,0x23456766789a98987634565678987654654321012345,0x345678756789a9a98723456789a98765543210123456,0x456789845678989876123456789a9876432101234565,0x56789a93456787a9872345656789a987321012345654,0x6789a982345676987634565456789876210123456543,0x789a9871234565876545654345678765101234565432,0x67898762345654765456543234567654012345654321,0x45654326789876565476543456543210456765432123,0x5654321789a987456587654565432101567876543234,0x676543289a9876345698765654321012678987654345,0x78765439a987652345a9876543210123789a98765456,0x898765489876541234987654321012346789a9876565,0x9a9876578765432345a987632101234556789a987654,0x89a98766765432345698765210123456456789876543,0x789a9875654321456587654101234565345678765432,0x67898764565432565476543012345654234567654321,0x56787655678765432143210345656543345656543212,0x67898766789876543232101456767654456545654323,0x789a987789a987654321012567878765565434565434,0x6789a986789a98765410123678989876654323456545,0x56789a956789a9876501234789a9a987543212345656,0x67898766789876321054321456545654456767654323,0x789a987789a987210165432565434565567878765434,0x89a987689a9876101276543654323456678989876545,0x9a987659a98765012387654543212345789a9a987656,0x89aba986543210567698765212345676456789876543,0x9abfba954321016787a987632345678756789a987654,0xabfffba432101278989a987434567898656789a98765,0xbfffffb321012389a989a985456789a95456789a9876,0xabfffba21012349a9878987656789a98434567898765,0x9abfba91012345a9876787656789a987323456787654,0x89aba980123456987656765456789876212345676543,0x654321089aba98567698765676543212678987654345,0x54321019abfba96787a9876787654323789a98765456,0x4321012abfffba78989a98789876543489a987656567,0x3210123bfffffb89a989a989a98765459a9876545678,0x2101234abfffba9a987898789a987656898765434567,0x10123459abfba9a98767876789a98765787654323456,0x12345689aba98987656765678987654676543212345]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_ranks_valid : RankBundleValid 44 rawPatch18.target.edges raw18Ranks := by
  decide +kernel
abbrev raw18FastOracle : Fin 44 → Fin 44 → Option (List (Fin 44)) := rankBundleOracle raw18Ranks
abbrev raw18CompactLengthOracle : Fin 44 → Fin 44 → Option ℕ := packedRanks raw18Ranks.ranks
theorem raw18_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch18.target.vertexCount rawPatch18.target.edges) raw18FastOracle := rankBundle_oracle_valid raw18_ranks_valid
theorem raw18_compact_length_summary : LengthSummaryValid raw18FastOracle raw18CompactLengthOracle :=
  rankBundle_length_summary raw18_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw19Ranks : RankBundle := ⟨0xfee1bfbedfeeb3fb6bfecabfae9fea9ff9c4a689bf9e5fe693f963fe48bf8cdfe02ff85ffe07bf7ddfde73f75bfdc6bf6d3fd81ff657fd85bf5d5fd607f4c06944bf4d1fd243f44ffd03bf3cd88e33f34284a03f2c9fca23f2476481af1c5fc6128143fc408c0c15420142c1,#[0x789a98756787652345654365432123456543123456543210,0x678987645676543456765454321234565432234565432101,0x567876534565434567876565432345654321345654321012,0x456765423456545678987656543456765432456543210123,0x345654312345656789a98745654567876543565432101234,0x23456542345676789aba9834565678987654654321012345,0x123456534567876789aba923456789a98765543210123456,0x2345676456789856789a98123456789a9876432101234565,0x345678756789a9456789872345656789a987321012345654,0x45678986789a983456787634565456789876210123456543,0x56789a9789a9872345676545654345678765101234565432,0x6789a9867898761234565456543234567654012345654321,0x678987645654325678987676543456543210456765432123,0x789a98756543216789a98787654565432101567876543234,0x89aba986765432789a987698765654321012678987654345,0x9abfba9787654389a98765a9876543210123789a98765456,0xabfffba898765478987654ba9874321012346789a9876565,0xbfffffb9a9876567876543a987632101234556789a987654,0xabfffba89a98765676543298765210123456456789876543,0x9abfba9789a9874565432187654101234565345678765432,0x89aba9867898763456543276543012345654234567654321,0x789a98756787654567876543210345676543345656543212,0x6789a9867898765678987632101456787654456545654323,0x56789a9789a9876789a98721012567898765565434565434,0x45678986789a98789aba98101236789a9876654323456545,0x345678756789a96789aba901234789aba987543212345656,0xabfffba89aba985654321098765212345676456789876543,0xbfffffb9abfba965432101a987632345678756789a987654,0xfffffffabfffba54321012ba9874345678986789aba98765,0xbffffffbfffffb43210123aba985456789a956789aba9876,0xabfffffabfffba321012349a987656789a98456789a98765,0x9abfffb9abfba9210123458987656789a987345678987654,0x89abfba89aba981012345678765456789876234567876543,0x789aba9789a9870123456567654345678765123456765432,0x89a98766543210789aba9898765676543212678987654345,0x9a98765543210189abfba9a9876787654323789a98765456,0x898765443210129abfffba9a98789876543489a987656567,0x78765433210123abfffffb89a989a98765459a9876545678,0x676543221012349abfffba7898789a987656898765434567,0x5654321101234589abfba967876789a98765787654323456,0x45654320123456789aba9856765678987654676543212345,0x654321021234569abfffba7898789aba9876898765434567,0x54321013234567abfffffb89a989abfba9879a9876545678,0x43210124345678bfffffff789a9abfffba98a98765656789,0x32101235456789abffffff6789abfffffba998765456789a,0x2101234656789a9abfffff56789abfffba98876543456789,0x101234556789a989abfffb456789abfba987765432345678,0x1234564567898789abfba3456789aba9876654321234567]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_ranks_valid : RankBundleValid 48 rawPatch19.target.edges raw19Ranks := by
  decide +kernel
abbrev raw19FastOracle : Fin 48 → Fin 48 → Option (List (Fin 48)) := rankBundleOracle raw19Ranks
abbrev raw19CompactLengthOracle : Fin 48 → Fin 48 → Option ℕ := packedRanks raw19Ranks.ranks
theorem raw19_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch19.target.vertexCount rawPatch19.target.edges) raw19FastOracle := rankBundle_oracle_valid raw19_ranks_valid
theorem raw19_compact_length_summary : LengthSummaryValid raw19FastOracle raw19CompactLengthOracle :=
  rankBundle_length_summary raw19_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw20Ranks : RankBundle := ⟨0xfee23fbedfeeb3fb6bfecabfae9fea7ff9c3fe89bf9e5fe693f963fe48bf8e1fe237f7caa607bf7ddfde73f75bfdc6bf6d3fd81ff657fd85bf5d5fd607f4c06944bf4d1fd243f44ffd03bf3cd84e33f342fca0202c9fca22f2476481bf1c5fc613f143a0408c0c15420142c1,#[0x567876545678765345654365432123456543123456543210,0x678987634567654456765454321234565432234565432101,0x789a98723456543567876565432345654321345654321012,0x6789a9812345654678987656543456765432456543210123,0x56789a923456765789a98745654567876543565432101234,0x4567898345678766789a9834565678987654654321012345,0x34567874567898756789a923456789a98765543210123456,0x234567656789a984567898123456789a9876432101234565,0x12345656789aba934567872345656789a987321012345654,0x2345654789aba98234567634565456789876210123456543,0x34565436789a987123456545654345678765101234565432,0x456765456789876234565456543234567654012345654321,0x89aba9834565432678987676543456543210456765432123,0x9abfba945654321789a98787654565432101567876543234,0xabfffba5676543289a987698765654321012678987654345,0xbfffffb678765439a98765a9876543210123789a98765456,0xabfffba789876548987654ba9874321012346789a9876565,0x9abfba989a987657876543a987632101234556789a987654,0x89aba98789a9876676543298765210123456456789876543,0x789a9876789a987565432187654101234565345678765432,0x678987656789876456543276543012345654234567654321,0x789a98745678765567876543210345676543345656543212,0x6789a9856789876678987632101456787654456545654323,0x56789a96789a987789a98721012567898765565434565434,0x4567898789aba986789a98101236789a9876654323456545,0x34567876789aba956789a901234789aba987543212345656,0x89a9876789aba98654321098765212345676456789876543,0x9a9876589abfba95432101a987632345678756789a987654,0x89876549abfffba43210129a987434567898656789a98765,0x7876543abfffffb321012389a985456789a95456789a9876,0x67654329abfffba210123478987656789a98434567898765,0x565432189abfba910123456787656789a987323456787654,0x4565432789aba98012345656765456789876212345676543,0xabfffba5654321089aba9898765676543212678987654345,0xbfffffb654321019abfba9a9876787654323789a98765456,0xfffffff54321012abfffbaba98789876543489aba9876567,0xbffffff43210123bfffffbaba989a98765459aba98765678,0xabfffff32101234abfffba9a98789a98765689a987654567,0x9abfffb210123459abfba989876789a98765789876543456,0x89abfba1012345689aba9878765678987654678765432345,0x789aba901234565789a98767654567876543567654321234,0x65432109abfffba2123456789876789aba98434567898765,0x5432101abfffffb323456789a98789abfba95456789a9876,0x4321012bfffffff4345678789a989abfffba65656789a987,0x3210123abffffff54567896789a9abfffffb765456789a98,0x21012349abfffff656789a5678989abfffba654345678987,0x101234589abfffb56789a945678789abfba9543234567876,0x123456789abfba4567898345676789aba98432123456765]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_ranks_valid : RankBundleValid 48 rawPatch20.target.edges raw20Ranks := by
  decide +kernel
abbrev raw20FastOracle : Fin 48 → Fin 48 → Option (List (Fin 48)) := rankBundleOracle raw20Ranks
abbrev raw20CompactLengthOracle : Fin 48 → Fin 48 → Option ℕ := packedRanks raw20Ranks.ranks
theorem raw20_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch20.target.vertexCount rawPatch20.target.edges) raw20FastOracle := rankBundle_oracle_valid raw20_ranks_valid
theorem raw20_compact_length_summary : LengthSummaryValid raw20FastOracle raw20CompactLengthOracle :=
  rankBundle_length_summary raw20_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw21Ranks : RankBundle := ⟨0x3fc57ff2c3fc6fff0bbfbedfeeb3fb5bfea13fae9feaa3fa67fe89bf9e5fe637f8cafe48bf8e1fe283f85ffe07bf7d3fdc43f75bb1c6bf6d5fd81ff657c985bf5d569607f4c07944bf4d1fd241d44ffd03bf3cd94e33f342fca0242c9fca23f2476481bf1c5fc612b143fc408c0c15420142c1,#[0x567876556787653456543654365432123456543123456543210,0x456765445676544567654543254321234565432234565432101,0x567876534565435678765654365432345654321345654321012,0x678987623456546789876765456543456765432456543210123,0x789a9871234565789a987876545654567876543565432101234,0x6789a9823456766789a98987634565678987654654321012345,0x56789a9345678756789a9a98723456789a98765543210123456,0x4567898456789845678989876123456789a9876432101234565,0x56789a956789a93456787a9872345656789a987321012345654,0x6789a986789a982345676987634565456789876210123456543,0x789a987789a9871234565876545654345678765101234565432,0x678987667898762345654765456543234567654012345654321,0x678987645654326789876565476543456543210456765432123,0x789a9875654321789a987456587654565432101567876543234,0x89a9876676543289a9876345698765654321012678987654345,0x9a9876578765439a987652345a9876543210123789a98765456,0x8987654898765489876541234987654321012346789a9876565,0x9a987659a9876578765432345a987632101234556789a987654,0x89a987689a98766765432345698765210123456456789876543,0x789a987789a9875654321456587654101234565345678765432,0x678987667898764565432565476543012345654234567654321,0x345654356787655678765432143210345656543345656543212,0x234565467898766789876543232101456767654456545654323,0x1234565789a987789a987654321012567878765565434565434,0x23456766789a986789a98765410123678989876654323456545,0x345678756789a956789a9876501234789a9a987543212345656,0x456543267898766789876321054321456545654456767654323,0x5654321789a987789a987210165432565434565567878765434,0x676543289a987689a9876101276543654323456678989876545,0x78765439a987659a98765012387654543212345789a9a987656,0x89aba9889aba986543210567698765212345676456789876543,0x9abfba99abfba954321016787a987632345678756789a987654,0xabfffbaabfffba432101278989a987434567898656789a98765,0xbfffffbbfffffb321012389a989a985456789a95456789a9876,0xabfffbaabfffba21012349a9878987656789a98434567898765,0x9abfba99abfba91012345a9876787656789a987323456787654,0x89aba9889aba980123456987656765456789876212345676543,0x89aba98654321089aba98567698765676543212678987654345,0x9abfba954321019abfba96787a9876787654323789a98765456,0xabfffba4321012abfffba78989a98789876543489a987656567,0xbfffffb3210123bfffffb89a989a989a98765459a9876545678,0xabfffba2101234abfffba9a987898789a987656898765434567,0x9abfba910123459abfba9a98767876789a98765787654323456,0x89aba98012345689aba98987656765678987654676543212345,0x654321089aba9889aba98321276543676545676678989876545,0x54321019abfba99abfba9432387654787656787789a9a987656,0x4321012abfffbaabfffba54347656589876789889a989a98767,0x3210123bfffffbbfffffb6545654569a98789a99a98789a9878,0x2101234abfffbaabfffba76565434589a989a98898767898767,0x10123459abfba99abfba9876543234789a9a987787656787656,0x12345689aba9889aba98765432123678989876676545676545]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_ranks_valid : RankBundleValid 51 rawPatch21.target.edges raw21Ranks := by
  decide +kernel
abbrev raw21FastOracle : Fin 51 → Fin 51 → Option (List (Fin 51)) := rankBundleOracle raw21Ranks
abbrev raw21CompactLengthOracle : Fin 51 → Fin 51 → Option ℕ := packedRanks raw21Ranks.ranks
theorem raw21_fast_oracle_valid : OracleValid
    (natEdgeGraph rawPatch21.target.vertexCount rawPatch21.target.edges) raw21FastOracle := rankBundle_oracle_valid raw21_ranks_valid
theorem raw21_compact_length_summary : LengthSummaryValid raw21FastOracle raw21CompactLengthOracle :=
  rankBundle_length_summary raw21_ranks_valid
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def fastClosedChain (adj : ℕ → ℕ → Bool) (first : ℕ) : ℕ → List ℕ → Bool
  | u,[] => adj u first
  | u,v::rest => adj u v && fastClosedChain adj first v rest
theorem fastClosedChain_sound {adj : ℕ → ℕ → Bool} {es : List (ℕ×ℕ)}
    (adjSound : ∀ u v, adj u v=true → Edge es u v) (first : ℕ) :
    ∀ (u : ℕ) (rest : List ℕ), fastClosedChain adj first u rest=true →
      (u::rest).IsChain (Edge es) ∧
        ∀ h : u::rest≠[], Edge es ((u::rest).getLast h) first := by
  intro u rest
  induction rest generalizing u with
  | nil =>
    intro h
    refine ⟨by simp,?_⟩
    intro hn
    exact adjSound u first h
  | cons v rest ih =>
    intro h
    have hh : adj u v=true ∧ fastClosedChain adj first v rest=true := by
      simpa only [fastClosedChain,Bool.and_eq_true] using h
    obtain ⟨htail,hclose⟩ := ih v hh.2
    refine ⟨List.isChain_cons_cons.mpr ⟨adjSound u v hh.1,htail⟩,?_⟩
    intro hn
    simpa only [List.getLast_cons_cons] using hclose (by simp)
theorem cycleValid_of_closed_chain {es : List (ℕ×ℕ)} {n : ℕ} {c : List ℕ}
    (hlen : c.length=n+3) (hnd : c.Nodup) (hpath : c.IsChain (Edge es))
    (hclose : ∀ h : c≠[], Edge es (c.getLast h) (c.head h)) : CycleValid es n c := by
  refine ⟨hlen,hnd,?_⟩
  intro i
  have hi : i.val<c.length := by have := i.isLt; omega
  have hjlt : (i+1 : Fin (n+3)).val<c.length := by have := (i+1).isLt; omega
  have val : (i+1 : Fin (n+3)).val=(i.val+1)%(n+3) := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n+3)]
  change Edge es (c.getD i.val 0) (c.getD (i+1).val 0)
  rw [List.getD_eq_getElem c 0 hi,List.getD_eq_getElem c 0 hjlt]
  by_cases inside : i.val+1<c.length
  · have eq : (i+1 : Fin (n+3)).val=i.val+1 :=
      val.trans (Nat.mod_eq_of_lt (by omega))
    simpa only [eq] using hpath.getElem i.val inside
  · have last : i.val=c.length-1 := by omega
    have start : (i+1 : Fin (n+3)).val=0 := by
      rw [val,show i.val+1=n+3 by omega,Nat.mod_self]
    have h := hclose (List.length_pos_iff.mp (by omega))
    simpa only [last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
end FullTurnCertificate
namespace FullTurnCertificate
def edgeBit (a b : ℕ) : ℕ :=
  if a<64 ∧ b<64 then (1 <<< (64*a+b)) ||| (1 <<< (64*b+a)) else 0
def graphBits : List (ℕ×ℕ) → ℕ
  | [] => 0
  | (a,b)::es => edgeBit a b ||| graphBits es
def bitAdj (bits u v : ℕ) : Bool :=
  decide (u<64 ∧ v<64) && bits.testBit (64*u+v)
theorem shiftOne_bit (p q : ℕ) :
    (1 <<< p : ℕ).testBit q=true ↔ p=q := by
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega
theorem graphBits_sound {es : List (ℕ×ℕ)} {u v : ℕ}
    (_hu : u<64) (hv : v<64) (h : (graphBits es).testBit (64*u+v)=true) : Edge es u v := by
  induction es with
  | nil => simp [graphBits] at h
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [graphBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · by_cases hab : a<64 ∧ b<64
      · simp only [edgeBit,if_pos hab,Nat.testBit_or,Bool.or_eq_true,shiftOne_bit] at h
        rcases h with h | h
        · have ha : a=u := by omega
          have hb : b=v := by omega
          subst a; subst b
          exact Or.inl (List.mem_cons_self)
        · have ha : a=v := by omega
          have hb : b=u := by omega
          subst a; subst b
          exact Or.inr (List.mem_cons_self)
      · simp only [edgeBit,if_neg hab,Nat.zero_testBit,Bool.false_eq_true] at h
    · rcases ih h with he | he
      · exact Or.inl (List.mem_cons_of_mem _ he)
      · exact Or.inr (List.mem_cons_of_mem _ he)
theorem bitAdj_sound {es : List (ℕ×ℕ)} {u v : ℕ}
    (h : bitAdj (graphBits es) u v=true) : Edge es u v := by
  simp only [bitAdj,Bool.and_eq_true,decide_eq_true_eq] at h
  exact graphBits_sound h.1.1 h.1.2 h.2
theorem graphBits_append (a b : List (ℕ×ℕ)) :
    graphBits (a++b)=graphBits a ||| graphBits b := by
  induction a with
  | nil => simp [graphBits]
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    simp only [List.cons_append,graphBits,ih,Nat.or_assoc]
end FullTurnCertificate
namespace FullTurnCertificate
def fastNodupAux (seen : ℕ) : List ℕ → Bool
  | [] => true
  | u::rest => if u<64 then
      if seen.testBit u then false else fastNodupAux (seen ||| (1 <<< u)) rest
    else false
def fastNodup (c : List ℕ) : Bool := fastNodupAux 0 c
theorem fastNodupAux_sound (seen : ℕ) (c : List ℕ) (h : fastNodupAux seen c=true) :
    c.Nodup ∧ ∀ x∈c, seen.testBit x=false := by
  induction c generalizing seen with
  | nil => exact ⟨by simp,by simp⟩
  | cons u rest ih =>
    by_cases hu : u<64
    · cases hs : seen.testBit u with
      | true => simp [fastNodupAux,hu,hs] at h
      | false =>
        have hr : fastNodupAux (seen ||| (1 <<< u)) rest=true := by
          simpa [fastNodupAux,hu,hs] using h
        obtain ⟨hnd,hbits⟩ := ih _ hr
        have hself : (1 <<< u : ℕ).testBit u=true := (shiftOne_bit u u).mpr rfl
        have hnot : u∉rest := by
          intro hmem
          have hh := hbits u hmem
          simp only [Nat.testBit_or,hself,Bool.or_true,Bool.true_eq_false] at hh
        refine ⟨List.nodup_cons.mpr ⟨hnot,hnd⟩,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hs
        · have hh := hbits x hx
          cases hb : seen.testBit x with
          | false => rfl
          | true => simp [Nat.testBit_or,hb] at hh
    · simp [fastNodupAux,hu] at h
theorem fastNodup_sound {c : List ℕ} (h : fastNodup c=true) : c.Nodup :=
  (fastNodupAux_sound 0 c h).1
def fastCycleBits (adj : ℕ → ℕ → Bool) (n : ℕ) (c : List ℕ) : Bool :=
  decide (c.length=n+3) && (fastNodup c &&
    match c with
    | [] => false
    | first::rest => fastClosedChain adj first first rest)
theorem fastCycleBits_sound {adj : ℕ → ℕ → Bool} {es : List (ℕ×ℕ)}
    (adjSound : ∀ u v, adj u v=true → Edge es u v) {n : ℕ} {c : List ℕ}
    (h : fastCycleBits adj n c=true) : CycleValid es n c := by
  cases c with
  | nil => simp [fastCycleBits] at h
  | cons first rest =>
    have hh : (first::rest).length=n+3 ∧ fastNodup (first::rest)=true ∧
        fastClosedChain adj first first rest=true := by
      simpa only [fastCycleBits,Bool.and_eq_true,decide_eq_true_eq] using h
    obtain ⟨hpath,hclose⟩ := fastClosedChain_sound adjSound first first rest hh.2.2
    exact cycleValid_of_closed_chain hh.1 (fastNodup_sound hh.2.1) hpath (by
      intro hn
      simpa only [List.head_cons] using hclose hn)
def fastWitnessValidBits (adj : ℕ → ℕ → Bool) (es : List (ℕ×ℕ)) : RejectionWitness → Bool
  | .degreeFour center neighbors => decide (DegreeFourValid es center neighbors)
  | .shortCycle c => fastCycleBits adj (c.length-3) c && decide (c.length<12)
  | .oddCycle c => fastCycleBits adj (c.length-3) c && decide (Odd c.length)
  | .cycle16 c => fastCycleBits adj 13 c
  | .cycle32 c => fastCycleBits adj 29 c
  | .theta l a b => decide ((l=3 ∨ l=5) ∧ ThetaValid es l a b)
theorem fastWitnessValidBits_sound {adj : ℕ → ℕ → Bool} {es : List (ℕ×ℕ)}
    (adjSound : ∀ u v, adj u v=true → Edge es u v) {w : RejectionWitness}
    (h : fastWitnessValidBits adj es w=true) : WitnessValid es w := by
  cases w with
  | degreeFour center neighbors =>
    simpa only [fastWitnessValidBits,WitnessValid,decide_eq_true_eq] using h
  | shortCycle c =>
    have hh : fastCycleBits adj (c.length-3) c=true ∧ c.length<12 := by
      simpa only [fastWitnessValidBits,Bool.and_eq_true,decide_eq_true_eq] using h
    exact ⟨fastCycleBits_sound adjSound hh.1,hh.2⟩
  | oddCycle c =>
    have hh : fastCycleBits adj (c.length-3) c=true ∧ Odd c.length := by
      simpa only [fastWitnessValidBits,Bool.and_eq_true,decide_eq_true_eq] using h
    exact ⟨fastCycleBits_sound adjSound hh.1,hh.2⟩
  | cycle16 c => exact fastCycleBits_sound adjSound h
  | cycle32 c => exact fastCycleBits_sound adjSound h
  | theta l a b =>
    simpa only [fastWitnessValidBits,WitnessValid,decide_eq_true_eq] using h
end FullTurnCertificate
namespace FullTurnCertificate
theorem CycleValid_mono {es fs : List (ℕ×ℕ)}
    (edges : ∀ u v, Edge es u v → Edge fs u v) {n : ℕ} {c : List ℕ}
    (h : CycleValid es n c) : CycleValid fs n c :=
  ⟨h.1,h.2.1,fun i => edges _ _ (h.2.2 i)⟩
theorem DegreeFourValid_mono {es fs : List (ℕ×ℕ)}
    (edges : ∀ u v, Edge es u v → Edge fs u v) {center : ℕ} {neighbors : List ℕ}
    (h : DegreeFourValid es center neighbors) : DegreeFourValid fs center neighbors :=
  ⟨h.1,h.2.1,fun v hv => edges _ _ (h.2.2 v hv)⟩
theorem ThetaValid_mono {es fs : List (ℕ×ℕ)}
    (edges : ∀ u v, Edge es u v → Edge fs u v) {l : ℕ} {a b : List ℕ}
    (h : ThetaValid es l a b) : ThetaValid fs l a b :=
  ⟨CycleValid_mono edges h.1,CycleValid_mono edges h.2.1,h.2.2⟩
theorem WitnessValid_mono {es fs : List (ℕ×ℕ)}
    (edges : ∀ u v, Edge es u v → Edge fs u v) {w : RejectionWitness}
    (h : WitnessValid es w) : WitnessValid fs w := by
  cases w with
  | degreeFour center neighbors => exact DegreeFourValid_mono edges h
  | shortCycle c => exact ⟨CycleValid_mono edges h.1,h.2⟩
  | oddCycle c => exact ⟨CycleValid_mono edges h.1,h.2⟩
  | cycle16 c => exact CycleValid_mono edges h
  | cycle32 c => exact CycleValid_mono edges h
  | theta l a b => exact ⟨h.1,ThetaValid_mono edges h.2⟩
def requiredCycleTail (first : ℕ) : ℕ → List ℕ → List (ℕ×ℕ)
  | u,[] => [(u,first)]
  | u,v::rest => (u,v)::requiredCycleTail first v rest
def requiredCycleEdges : List ℕ → List (ℕ×ℕ)
  | [] => []
  | first::rest => requiredCycleTail first first rest
def requiredEdges : RejectionWitness → List (ℕ×ℕ)
  | .degreeFour center neighbors => neighbors.map (fun v => (center,v))
  | .shortCycle c => requiredCycleEdges c
  | .oddCycle c => requiredCycleEdges c
  | .cycle16 c => requiredCycleEdges c
  | .cycle32 c => requiredCycleEdges c
  | .theta _ a b => requiredCycleEdges a ++ requiredCycleEdges b
theorem edge_preservation_of_pairwise {es fs : List (ℕ×ℕ)}
    (edges : ∀ e∈es, Edge fs e.1 e.2) : ∀ u v, Edge es u v → Edge fs u v := by
  intro u v h
  rcases h with h | h
  · exact edges (u,v) h
  · exact edge_symm (edges (v,u) h)
theorem WitnessValid_of_requiredEdges {es : List (ℕ×ℕ)} {w : RejectionWitness}
    (cached : WitnessValid (requiredEdges w) w)
    (edges : ∀ e∈requiredEdges w, Edge es e.1 e.2) : WitnessValid es w :=
  WitnessValid_mono (edge_preservation_of_pairwise edges) cached
def CachedWitnessSound (w : RejectionWitness) : Prop := WitnessValid (requiredEdges w) w
instance (w : RejectionWitness) : Decidable (CachedWitnessSound w) := by
  unfold CachedWitnessSound
  infer_instance
theorem leafEvidence_of_cachedWitness {es : List (ℕ×ℕ)} {targets : List NextTarget}
    {w : RejectionWitness} (cached : CachedWitnessSound w)
    (edges : ∀ e∈requiredEdges w, Edge es e.1 e.2) : LeafEvidence es targets :=
  Or.inl ⟨w,WitnessValid_of_requiredEdges cached edges⟩
end FullTurnCertificate
namespace FullTurnCertificate
def fastCompatibleAtBool {U : Type*} [DecidableEq U]
    (S : Finset U) (m : Fin 12 → Option U) (T : Finset U)
    (a : Fin 12 → Option U) (i : Fin 12) : Bool :=
  match m i,a i with
  | some u,some v => decide (u=v)
  | some u,none => decide (u∉T)
  | none,some v => decide (v∉S)
  | none,none => true
theorem fastCompatibleAtBool_iff {U : Type*} [DecidableEq U]
    (S : Finset U) (m : Fin 12 → Option U) (T : Finset U)
    (a : Fin 12 → Option U) (i : Fin 12) :
    fastCompatibleAtBool S m T a i=true ↔ CompatibleAt S m T a i := by
  cases hm : m i with
  | none => cases ha : a i <;> simp [fastCompatibleAtBool,CompatibleAt,hm,ha]
  | some u =>
    cases ha : a i with
    | none => simp [fastCompatibleAtBool,CompatibleAt,hm,ha]
    | some v =>
      by_cases huv : u=v
      · subst v
        simp [fastCompatibleAtBool,CompatibleAt,hm,ha]
      · simp [fastCompatibleAtBool,CompatibleAt,hm,ha,huv]
def fastCompatibleBool {U : Type*} [DecidableEq U]
    (S : Finset U) (m : Fin 12 → Option U) (T : Finset U)
    (a : Fin 12 → Option U) : Bool :=
  (List.finRange 12).all (fastCompatibleAtBool S m T a)
theorem fastCompatibleBool_iff {U : Type*} [DecidableEq U]
    (S : Finset U) (m : Fin 12 → Option U) (T : Finset U)
    (a : Fin 12 → Option U) : fastCompatibleBool S m T a=true ↔ Compatible S m T a := by
  constructor
  · intro h i
    exact (fastCompatibleAtBool_iff S m T a i).mp
      (List.all_eq_true.mp h i (by simp))
  · intro h
    apply List.all_eq_true.mpr
    intro i _
    exact (fastCompatibleAtBool_iff S m T a i).mpr (h i)
def foldFastCompatible {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → α → Option α
  | [],input => if prune (S,m) then leaf (S,m) input else some input
  | A::rest,input => (candidatePatterns A m).foldlM (fun tail p =>
      let a := patternAssignment A p
      if fastCompatibleBool S m (cycleSupport A) a then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m a
        if prune (nextS,nextM) then
          foldFastCompatible leaf prune nextS nextM rest tail else some tail
      else some tail) input
theorem foldFastCompatible_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldFastCompatible leaf prune S m faces input=foldEnumeration leaf prune S m faces input := by
  induction faces generalizing S m input with
  | nil => rfl
  | cons A rest ih =>
    simp only [foldFastCompatible,foldEnumeration]
    congr 1
    funext tail p
    by_cases hc : Compatible S m (cycleSupport A) (patternAssignment A p)
    · have hb := (fastCompatibleBool_iff S m (cycleSupport A) (patternAssignment A p)).mpr hc
      simp only [if_pos hc,hb,↓reduceIte]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _
    · have hb : fastCompatibleBool S m (cycleSupport A) (patternAssignment A p)=false := by
        cases h : fastCompatibleBool S m (cycleSupport A) (patternAssignment A p) with
        | false => rfl
        | true => exact False.elim (hc ((fastCompatibleBool_iff _ _ _ _).mp h))
      simp only [if_neg hc,hb,Bool.false_eq_true,↓reduceIte]
end FullTurnCertificate
namespace FullTurnCertificate
def packedReject (word : ℕ) : Option RejectionWitness :=
  let tag := word%64
  let n := (word.shiftRight 6)%64
  if tag=13 then
    if word.shiftRight 36=63 then
      some (.degreeFour n (unpackIds 4 6 (word.shiftRight 12))) else none
  else if tag=28 ∨ tag=24 ∨ tag=12 then
    if word.shiftRight (6*(n+2))=63 then
      let c := unpackIds n 6 (word.shiftRight 12)
      if tag=28 then some (.shortCycle c)
      else if tag=24 then some (.oddCycle c)
      else if n=16 then some (.cycle16 c)
      else if n=32 then some (.cycle32 c) else none
    else none
  else if tag=29 then
    if word.shiftRight 156=63 then
      some (.theta n (unpackIds 12 6 (word.shiftRight 12))
        (unpackIds 12 6 (word.shiftRight 84))) else none
  else none
def packedLeaf (valid : RejectionWitness → Bool) (pool : List (List ℕ))
    (targets : List NextTarget) (es : List (ℕ×ℕ)) : List ℕ → Option (List ℕ)
  | [] => none
  | index::ids =>
    match sixWord pool index with
    | none => none
    | some word =>
      if word%64=23 then
        let next := (word.shiftRight 6)%64
        match targets[next]? with
        | none => none
        | some target =>
          let codes := unpackIds target.vertexCount 6 (word.shiftRight 12)
          if word.shiftRight (6*(target.vertexCount+2))=63 ∧
              NextMapValid es target.vertexCount target.edges codes then some ids else none
      else
        match packedReject word with
        | none => none
        | some w => if valid w=true then some ids else none
theorem packedLeaf_sound {valid : RejectionWitness → Bool} {pool : List (List ℕ)}
    {targets : List NextTarget} {es : List (ℕ×ℕ)} {input rest : List ℕ}
    (hs : ∀w,valid w=true → WitnessValid es w)
    (h : packedLeaf valid pool targets es input=some rest) : LeafEvidence es targets := by
  cases input with
  | nil => simp [packedLeaf] at h
  | cons index ids =>
    cases hw : sixWord pool index with
    | none => simp [packedLeaf,hw] at h
    | some word =>
      by_cases hn : word%64=23
      · cases ht : targets[(word.shiftRight 6)%64]? with
        | none =>
          simp only [packedLeaf,hw,if_pos hn,ht] at h
          cases h
        | some target =>
          by_cases hv : word.shiftRight (6*(target.vertexCount+2))=63 ∧
              NextMapValid es target.vertexCount target.edges (unpackIds target.vertexCount 6 (word.shiftRight 12))
          · exact Or.inr ⟨(word.shiftRight 6)%64,target,_,ht,hv.2⟩
          · simp only [packedLeaf,hw,if_pos hn,ht,if_neg hv] at h
            cases h
      · cases hp : packedReject word with
        | none => simp [packedLeaf,hw,hn,hp] at h
        | some w =>
          by_cases hv : valid w=true
          · exact Or.inl ⟨w,hs w hv⟩
          · simp [packedLeaf,hw,hn,hp,hv] at h
end FullTurnCertificate
namespace FullTurnCertificate
theorem packedLeaf_sound_of_lookup {valid : RejectionWitness → Bool} {pool : List (List ℕ)}
    {targets : List NextTarget} {es : List (ℕ×ℕ)} {input rest : List ℕ}
    (hs : ∀index word w,sixWord pool index=some word → packedReject word=some w →
      valid w=true → WitnessValid es w)
    (h : packedLeaf valid pool targets es input=some rest) : LeafEvidence es targets := by
  cases input with
  | nil => simp [packedLeaf] at h
  | cons index ids =>
    cases hw : sixWord pool index with
    | none => simp [packedLeaf,hw] at h
    | some word =>
      by_cases hn : word%64=23
      · cases ht : targets[(word.shiftRight 6)%64]? with
        | none =>
          simp only [packedLeaf,hw,if_pos hn,ht] at h
          cases h
        | some target =>
          by_cases hv : word.shiftRight (6*(target.vertexCount+2))=63 ∧
              NextMapValid es target.vertexCount target.edges (unpackIds target.vertexCount 6 (word.shiftRight 12))
          · exact Or.inr ⟨(word.shiftRight 6)%64,target,_,ht,hv.2⟩
          · simp only [packedLeaf,hw,if_pos hn,ht,if_neg hv] at h
            cases h
      · cases hp : packedReject word with
        | none => simp [packedLeaf,hw,hn,hp] at h
        | some w =>
          by_cases hv : valid w=true
          · exact Or.inl ⟨w,hs index word w hw hp hv⟩
          · simp [packedLeaf,hw,hn,hp,hv] at h
end FullTurnCertificate
namespace FullTurnCertificate
theorem graphBits_contains {es : List (ℕ×ℕ)} {a b : ℕ}
    (hab : a<64 ∧ b<64) (he : (a,b)∈es) :
    (graphBits es).testBit (64*a+b)=true ∧ (graphBits es).testBit (64*b+a)=true := by
  induction es with
  | nil => simp at he
  | cons e es ih =>
    rcases List.mem_cons.mp he with h | h
    · subst e
      simp [graphBits,edgeBit,hab]
    · obtain ⟨h1,h2⟩ := ih h
      rcases e with ⟨u,v⟩
      simp only [graphBits,Nat.testBit_or,h1,h2,Bool.or_true,and_self]
theorem graphBits_complete {es : List (ℕ×ℕ)} {u v : ℕ}
    (hu : u<64) (hv : v<64) (h : Edge es u v) :
    (graphBits es).testBit (64*u+v)=true := by
  rcases h with h | h
  · exact (graphBits_contains ⟨hu,hv⟩ h).1
  · exact (graphBits_contains ⟨hv,hu⟩ h).2
def bitsSubset (small big : ℕ) : Bool := decide (small &&& big=small)
theorem bitsSubset_sound {small big i : ℕ} (hs : bitsSubset small big=true)
    (hi : small.testBit i=true) : big.testBit i=true := by
  have he : small &&& big=small := of_decide_eq_true hs
  have hh := congrArg (fun word : ℕ => word.testBit i) he
  simpa only [Nat.testBit_and,hi,Bool.true_and] using hh
theorem edge_of_bitsSubset {required actual : List (ℕ×ℕ)}
    (hb : ∀e∈required,e.1<64 ∧ e.2<64)
    (hs : bitsSubset (graphBits required) (graphBits actual)=true)
    {u v : ℕ} (he : Edge required u v) : Edge actual u v := by
  have hbound : u<64 ∧ v<64 := by
    rcases he with h | h
    · exact hb _ h
    · exact (hb _ h).symm
  exact graphBits_sound hbound.1 hbound.2
    (bitsSubset_sound hs (graphBits_complete hbound.1 hbound.2 he))
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def checkCachedWord (word : ℕ) : Bool :=
  if word%64=23 then true else
    match packedReject word with
    | none => false
    | some w =>
      let es := requiredEdges w
      decide (∀e∈es,e.1<64 ∧ e.2<64) &&
        fastWitnessValidBits (bitAdj (graphBits es)) es w
def checkCachedPool (pool : List (List ℕ)) : Bool :=
  pool.all (fun block => block.all checkCachedWord)
theorem packedReject_not_next {word : ℕ} {w : RejectionWitness}
    (h : packedReject word=some w) : word%64≠23 := by
  intro hn
  simp [packedReject,hn] at h
theorem cachedWord_sound {word : ℕ} {w : RejectionWitness}
    (hp : packedReject word=some w) (h : checkCachedWord word=true) :
    (∀e∈requiredEdges w,e.1<64 ∧ e.2<64) ∧ CachedWitnessSound w := by
  have hn := packedReject_not_next hp
  have hh : (∀e∈requiredEdges w,e.1<64 ∧ e.2<64) ∧
      fastWitnessValidBits (bitAdj (graphBits (requiredEdges w))) (requiredEdges w) w=true := by
    simpa only [checkCachedWord,if_neg hn,hp,Bool.and_eq_true,decide_eq_true_eq] using h
  exact ⟨hh.1,fastWitnessValidBits_sound (fun _ _ he => bitAdj_sound he) hh.2⟩
theorem cachedPool_word {pool : List (List ℕ)} {index word : ℕ}
    (hp : checkCachedPool pool=true) (hw : sixWord pool index=some word) :
    checkCachedWord word=true := by
  cases hb : pool[index/16]? with
  | none => simp [sixWord,hb] at hw
  | some block =>
    have hi : block[index%16]?=some word := by simpa [sixWord,hb] using hw
    have hblock := List.mem_of_getElem? hb
    have hword := List.mem_of_getElem? hi
    exact List.all_eq_true.mp ((List.all_eq_true.mp hp) block hblock) word hword
def cachedFoldLeaf {n : ℕ} (pool : List (List ℕ)) (targets : List NextTarget)
    (edges : List (ℕ×ℕ)) (state : PartialState (Fin n)) : List ℕ → Option (List ℕ) :=
  let es := extensionEdges edges (cycleLabel state.2)
  packedLeaf (fun w => bitsSubset (graphBits (requiredEdges w)) (graphBits es)) pool targets es
theorem cachedFoldLeaf_sound {n : ℕ} {pool : List (List ℕ)} {targets : List NextTarget}
    {edges : List (ℕ×ℕ)} {state : PartialState (Fin n)} {input rest : List ℕ}
    (hp : checkCachedPool pool=true)
    (h : cachedFoldLeaf pool targets edges state input=some rest) :
    LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets := by
  apply packedLeaf_sound_of_lookup (h:=h)
  intro index word w hw hparse hbits
  obtain ⟨hb,hcached⟩ := cachedWord_sound hparse (cachedPool_word hp hw)
  exact WitnessValid_mono (fun _ _ he => edge_of_bitsSubset hb hbits he) hcached
theorem rawPatch_transition_of_cachedWord {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths)
    (targets : List NextTarget) (pool : List (List ℕ)) (ids : List ℕ)
    (hpool : checkCachedPool pool=true)
    (checked : foldEnumeration (cachedFoldLeaf pool targets p.target.edges)
      (literalArcPrune lengths) (assignmentSupport (patchRootAssignment p hp))
      (patchRootAssignment p hp) (patchFaceFunctions p hp) ids=some [])
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_literalArcFolded avoid cover p hp oracle lengths ho hl
    targets (cachedFoldLeaf pool targets p.target.edges)
    (fun _ _ _ h => cachedFoldLeaf_sound hpool h) ids [] checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
theorem rawPatch_transition_of_fastCached {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths)
    (targets : List NextTarget) (pool : List (List ℕ)) (ids : List ℕ)
    (hpool : checkCachedPool pool=true)
    (checked : foldFastCompatible (cachedFoldLeaf pool targets p.target.edges)
      (literalArcPrune lengths) (assignmentSupport (patchRootAssignment p hp))
      (patchRootAssignment p hp) (patchFaceFunctions p hp) ids=some [])
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  apply rawPatch_transition_of_cachedWord avoid cover p hp oracle lengths ho hl
    targets pool ids hpool (f:=f)
  simpa only [foldFastCompatible_eq] using checked
end FullTurnCertificate
namespace FullTurnCertificate
def raw0PooledWords : List (List ℕ) := [[0x3fc5d2802cd,0x3f30d38f411493aab8a39250c240c,0x3f9648e2bf074b28920718510340c,0x3f30d38f411493aabb239250c240c,0x3f9648e2bf028b00108310518720928b00108315d,0x3f30d38fbafc0a2481c61440c240c,0x3f30d38f411493aabb061440c240c,0x3f9648eebf074b28920718510340c,0x3f9648e286ebf028920718510340c,0x3f79f821bafc1d71b69961759540c,0x3f529aabb238a181f79559761969b71d2ca2481c61440c204080c,0x3f529aabb061c824a2dd71b69961759579f8218a39250c204080c,0x3f513aabb2dbafc0a2dd71b69961759579f8218a39250c204080c,0x3f529aabb2dbafc0a2dd71b69961759579f8218a39250c204080c,0x3f2dd71b699b2baa951349140f38d3020e59238a181f79504080c,0x3f2ddc2fbadb2baa951349140f38d3020e59238a181f79504080c],[0xff0beeb6caea9648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040017,0x3f529aab8a39250c20402ca2481c61440c20400dd,0x3f5565d866caea4d400108c34e3d04524d40010dd,0x3f30d38fbafc1d2c00420c41461c824a2c00420dd]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw0_pool_checked : checkCachedPool raw0PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw1PooledWords : List (List ℕ) := [[0x3fc1d2802cd,0x3f30d38f411493a6a8628e40c240c,0x3f9238a1baf74b28920718510340c,0x3fbee8607de59761969b71d2ca40c,0x3f30d38f411493a6aae28e40c240c,0x3f528a6a8628e40c20402ca2481c61440c20400dd,0x3f30d38fb6ebca2481c61440c240c,0x3f30d38f411493a6aac61440c240c,0x3f9238adbaf74b28920718510340c,0x3f9238a182dbaf28920718510340c,0x3f2ca2481c6aeaa6851349140f38d3020e48e28607de59504080c,0x3f2dd71b699aeaa6851349140f38d3020e48e28607de59504080c,0x3f2cabeeb6caeaa6851349140f38d3020e48e28607de59504080c,0x3f2ddbeeb6caeaa6851349140f38d3020e48e28607de59504080c,0x3f30d38f411493a6aaecb6ebdd71b69961759e7e08628e40c280c,0x3fbeeb6caeaa648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040057],[0x3f5565d866baa94d400108c34e3d04524d40010dd,0x3f30d38fb6ebdd2c00420c41461c824a2c00420dd]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw1_pool_checked : checkCachedPool raw1PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw2PooledWords : List (List ℕ) := [[0x3fc5d2802cd,0x3f3259238afc0a2481c61440c240c,0x3f9648e2aeaa544d24503ce34c40c,0x3f325923bafc0a2481c61440c240c,0x3f79f8218afc1d71b69961759540c,0x3f30d38fbafc0a2481c61440c240c,0x3f30d38f411493aabb061440c240c,0x3f9648ecaeaa544d24503ce34c40c,0x3f9648e286caea4d24503ce34c40c,0x3f79f821bafc1d71b69961759540c,0x3f529aabb061c824a2dd71b69961759579f8218a392530204080c,0x3f513aabb2dbafc0a2dd71b69961759579f8218a392530204080c,0x3f529aabb2dbafc0a2dd71b69961759579f8218a392530204080c,0x3f513aabb1969b71d2ca2481c61440c23259238a181f79504080c,0x3f529aabb1969b71d2ca2481c61440c23259238a181f79504080c,0x3f51349140fbafc1d2ca2481c61440c23259238a181f79504080c],[0x3f513aabb2dbafc1d2ca2481c61440c23259238a181f79504080c,0x3f529aabb2dbafc1d2ca2481c61440c23259238a181f79504080c,0x3f51349140f38d3020c41461c824a2ddc2fba38a181f79504080c,0x3f55e7e086ebf028b00108310518720928b0010dd]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw2_pool_checked : checkCachedPool raw2PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw3PooledWords : List (List ℕ) := [[0x3fc1d2802cd,0x3f3248e286ebca2481c61440c240c,0x3f3248e2b6ebca2481c61440c240c,0x3fbeeb607de59761969b71d2ca40c,0x3f9238a1aa9a144d24503ce34c40c,0x3f30d38fb6ebca2481c61440c240c,0x3f30d38f411493a6aac61440c240c,0x3f9238abaa9a144d24503ce34c40c,0x3f9238a182baa94d24503ce34c40c,0x3f79f8218adbaf75c6da6585d640c,0x3f528a6aae08628e43020c41461c824a2dd71b69961759504080c,0x3f513a6aad969b71d2ca2481c61440c23248e28607de59504080c,0x3f528a6aad969b71d2ca2481c61440c23248e28607de59504080c,0x3f51349140fb6ebdd2ca2481c61440c23248e28607de59504080c,0x3f513a6aaecb6ebdd2ca2481c61440c23248e28607de59504080c,0x3f528a6aaecb6ebdd2ca2481c61440c23248e28607de59504080c],[0x3f30d38f411493a6a8607de59761969b71d2ca2481c61440c280c,0x3fbeeb6caeaa5349140f38d3248e28607de59761969b71d2ca80c,0xfefbadb2baa9a248e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040097,0x3f3248e286ebdd2c00420c41461c824a2c00420dd,0x3f30d38f4114935000420c4146aeaa685000420dd]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw3_pool_checked : checkCachedPool raw3PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw4PooledWords : List (List ℕ) := [[0x3fb5d2802cd,0x3f30d38f4114939a7a061440c240c,0x3f8607de5565d86689e64d245040c,0x3f5259a7a061c824a2dd71b69961759579f82140f38d30204080c,0x3f5139a7a29aabb0a2dd71b69961759579f82140f38d30204080c,0x3f5259a7a29aabb0a2dd71b69961759579f82140f38d30204080c,0x3f5259a7a1969b71d2ca2481c61440c230d38f42181f79504080c,0x3f5139a7a29aabb1d2ca2481c61440c230d38f42181f79504080c,0x3f5259a7a29aabb1d2ca2481c61440c230d38f42181f79504080c]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw4_pool_checked : checkCachedPool raw4PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw5PooledWords : List (List ℕ) := [[0x3f30d38f8a390a2481c61440c240c,0x3f2ca9238a181f79d51349140f38d3020c41461d961759504080c,0x3f2e59238a181f79d51349140f38d3020c41461d961759504080c,0x3f9648e28607de6585d65544d24503ce34c2ca2481c61440c20400d7,0xfe48e28607de6585d65544d24503ce34c2ca2481c61440c2040117,0x3f30d38f8a39252c00420c41461c824a2c00420dd]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw5_pool_checked : checkCachedPool raw5PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw6PooledWords : List (List ℕ) := [[0x3f96134230d,0x3f513491aabb041461c824a2c040c,0x3fb2ba9d71b6955976191c614440c,0x3f2ca2481d961759569b71d79f82130d9a7a29aabb040c204080c,0x3f2ca2481d961759569b71d79f82130d38f411aabb2d0c204080c,0x3f2ca2481d961759569b71d79f82130d9a7a29aabb2d0c204080c,0x3f51349140f38d3219a7a29aabb040c20555976191c824a2c080c,0x3f51349140f38d32181f79daabb2d0c20555976191c824a2c080c,0x3f51349140f38d3219a7a29aabb2d0c20555976191c824a2c080c]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw6_pool_checked : checkCachedPool raw6PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw7PooledWords : List (List ℕ) := [[0x3f2caa279a59238a151349141d71b6955976191c61440c204080c,0x3f2e9a279a59238a151349141d71b6955976191c61440c204080c,0x3f5138a39259a7a292ca2481d961759569b71d40f38d30204080c,0xfe89e69648e275c6da6585d65544d24503ce34c2ca2481c61440c2040157]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw7_pool_checked : checkCachedPool raw7PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw8PooledWords : List (List ℕ) := [[0x3fe251020cd,0x3f2ddb2baa9a27d76dc40c204040c,0x3f5139a7a29aabd76dc40c204040c,0x3f2ddb2baa9a27d76de50c204040c,0x3f5139a7a29aabd76de50c204040c,0x3f2ddb2baa9a27cf2c4d30204040c,0x3f5139a7a29aabcf2c4d30204040c,0x3f2ddb2baa9a27cf2c7030204040c,0x3f5139a7a29aabcf2c7030204040c,0x3f5139a7a36dc41461c824a2c040c,0x3f51349140f38dc7269b71d2c040c,0x3f977daaaec74b28920718510340c,0xfebaa9db794308100b76c358,0x3f51349140f38dc72aabb1d2c040c,0x3f30d38f4114939a7a36de50c240c,0x3f977d9a6dc74b28920718510340c],[0x3fdf6d69aabb1d2ca2481c614440c,0x3f2ddb2baa9a34d76dc40c204040c,0x3f5139a7a29ab4d76dc40c204040c,0x3f2ddb2baa9a218a39250c204040c,0x3f5139a7a29aa18a39250c204040c,0x3f2ddb2baa9a34d76de50c204040c,0x3f5139a7a29ab4d76de50c204040c,0x3f2ddb2baa9a34cf2c4d30204040c,0x3f5139a7a29ab4cf2c4d30204040c,0x3f2ddb2baa9a34cf2c7030204040c,0x3f5139a7a29ab4cf2c7030204040c,0x3f51349140f38dc72cdb71d2c040c,0x3f2ca2481c6144df669b71db2baa9a2799349140f38d30204080c,0xfe7a35db79430810144e6358,0xfd35000420c4df6a689e6358,0xfebaa9db710308100b76c358],[0xfebab5db794308100b76c358,0x3f513491d76dc41461c824a2c040c,0x3f51349140f38dc72cc824a2c040c,0x3f977db56dc74b28920718510340c,0x3fdf6d5969b71d2ca2481c614440c,0x3fc31caaa689e64d24503ce34c40c,0x3fc31cb3a689e64d24503ce34c40c,0x3f79f8218a3925df6d5961759540c,0x3f51349140f38d330c72cdb69961759579f8218a39250c204080c,0x3f2ca2481c6144df6d5b71db2baa9a2799349140f38d30204080c,0x3f5139a7a29aabb1d2ca2481c61440e5df6d5140f38d30204080c,0x3f2dd71b69961759579f8218a39250c4df6aa9a32c4d30204080c,0x3f5139a7a29aabb1d2ca2481c61440e59238a1cf2c4d30204080c,0x3f2dd71b69961759579f8218a39250c4df6aa9cf2c4d30204080c,0x3f2dd71b69961759579f8218a39250c4df6d74cf2c4d30204080c,0x3f5139a7a29aabb1d2ca2481c61440e5df6d74cf2c4d30204080c],[0x3f2dd71b69961759579f8218a39250c4df6aa9a32c7030204080c,0x3f2dd71b69961759579f8218a39250c41461c8cf2c7030204080c,0x3f5139a7a29aabb1d2ca2481c61440e59238a1cf2c7030204080c,0x3f2dd71b69961759579f8218a39250c4df6d74cf2c7030204080c,0x3f5139a7a29aabb1d2ca2481c61440e5df6d74cf2c7030204080c,0x3f51349140f38d330c72a29d76de50c205559761969b71d2c080c,0xfe7a35db71030810144e6358,0xfd35000420c4df6d689e6358,0xfebab5db710308100b76c358,0xfdd2c00420c4df6d6aaec358,0x3f2ddb2baa9a2799350004230dc72a2799350015d]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw8_pool_checked : checkCachedPool raw8PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw9PooledWords : List (List ℕ) := [[0x3fde41020cd,0x3f2caaeaa689e6d35d840c204040c,0x3f5139669e8a6ad35d840c204040c,0x3f2caaeaa689e6d35da40c204040c,0x3f5139669e8a6ad35da40c204040c,0x3f2caaeaa689e6cb1c0d30204040c,0x3f5139669e8a6acb1c0d30204040c,0x3f2caaeaa689e6cb1c2f30204040c,0x3f5139669e8a6acb1c2f30204040c,0x3f5139669f5d841461c824a2c040c,0x3f51349140f38dc3169b71d2c040c,0xfeaa68d7690308100b2ab358,0x3f51349140f38dc31a6aaca2c040c,0x3f32fc31a6aaca2481c61440c240c,0x3f936d5a6dc74b28920718510340c,0x3f9238a181f7965d865ad7610340c],[0x3f2dd71b69961759e7e08628e4db5a6aaca2481c61440c204080c,0x3f2caaeaa689d96b5d840c204040c,0x3f2caaeaa689f3d35d840c204040c,0x3f5139669e8a73d35d840c204040c,0x3f2caaeaa689e08628e40c204040c,0x3f5139669e8a608628e40c204040c,0x3f2caaeaa689d96b5da40c204040c,0x3f2caaeaa689f3d35da40c204040c,0x3f5139669e8a73d35da40c204040c,0x3f2caaeaa689d96b1c0d30204040c,0x3f2caaeaa689f3cb1c0d30204040c,0x3f5139669e8a73cb1c0d30204040c,0x3f2caaeaa689d96b1c2f30204040c,0x3f2caaeaa689f3cb1c2f30204040c,0x3f5139669e8a73cb1c2f30204040c,0x3f51349140f38dc31c9b71d2c040c],[0x3f30d38f4114939669f5da40c240c,0x3f936d74a29aab28920718510340c,0x3fbf0c72a279a54d24503ce34c40c,0x3f51349140f38d3020c4db5d28a6aaca2dd71b69961759504080c,0xfe69f4d769030810144e5358,0xfeaa68d7610308100b2ab358,0xfeaa74d7690308100b2ab358,0xfca2c00420c4db5a29aab358,0x3f513491d35d841461c824a2c040c,0x3f51349140f38dc31c8824a2c040c,0x3f936d746dc74b28920718510340c,0x3f9238a181f7965d8674d7610340c,0x3f2dd71bd35d841461c824aaeaa689e695349140f38d30204080c,0x3f5139669e8cb1c0d3020c41461c824a2dd71b69961759504080c,0x3f5139669e8a6aaca2dd71b6b1c2f3020e4db5d1961759504080c,0x3f51349140f38d32fc31c881c61440c205559761969b71d2c080c],[0x3f51349140f38d32fc319e8a75d840c205559761969b71d2c080c,0x3f51349140f38d32fc31cb3d35d840c205559761969b71d2c080c,0x3f51349140f38d32fc31ca08628e40c205559761969b71d2c080c,0x3f51349140f38d32fc31cb3d35da40c205559761969b71d2c080c,0x3f51349140f38dc31cb3d35da48e28607de59761969b71d2c080c,0x3f55679f832c7034e3d04524e59a7a29aab28920718510308180c,0x3f55679f8218a3936d744524e59a7a29aab28920718510308180c,0xff6d74cf2c70aeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040017,0xfe69f4d761030810144e5358,0xfd35000420c4db5d279a5358,0xfeaa74d7610308100b2ab358,0xfca2c00420c4db5d29aab358,0x3f5139669e8a6aaca2c00420c4db5a6aaca2c015d]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw9_pool_checked : checkCachedPool raw9PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw10PooledWords : List (List ℕ) := [[0x3fe2c2c928d,0x3f2dd731cb37e08628e430204040c,0x3f2ddc31cb37e08628e430204040c,0x3f2ca277db57e08628e430204040c,0x3f2cab37db57e08628e430204040c,0x3f2dd731cb38e28607de59504040c,0x3f2ddc31cb38e28607de59504040c,0x3f2ca277db58e28607de59504040c,0x3f2cab37db58e28607de59504040c,0x3f55679f836dc920718510308140c,0x3f5565d865a6dcc723ce34c08140c,0x3f3248e2db7b0a2481c61440c240c,0xff68628e43020402ca277358,0xff68628e43020402cab37358,0x3f5565d865a6dcc728a390c08140c,0x3f30d38fdb7b0a2481c61440c240c],[0x3f3248e2875db72481c61440c240c,0x3fb37da07de59761969b71d2ca40c,0x3f2cab2baa9a208628e430204040c,0x3f2dd731cb3d208628e430204040c,0x3f2ddc31cb3d208628e430204040c,0x3f2ca277db5d208628e430204040c,0x3f2cab37db5d208628e430204040c,0x3f2cab2baa9a228607de59504040c,0x3f2dd731cb3d228607de59504040c,0x3f2ddc31cb3d228607de59504040c,0x3f2ca277db5d228607de59504040c,0x3f2cab37db5d228607de59504040c,0x3f5565d865a6dcc72cce34c08140c,0x3f2dd71b69961759e7e08628e430d38fdb72481c61440c204080c,0xff28628e43020402dd731358,0xff28628e43020402ddc31358],[0xff6d628e43020402ca277358,0xff6d628e43020402cab37358,0x3f5565d8d76dc920718510308140c,0x3f5565d865a6dcc72cc510308140c,0x3f30d3b5db7b0a2481c61440c240c,0x3f30d38f435db72481c61440c240c,0x3fd76decaeaa689e69544d245040c,0x3f79f8218b2c7075c6da6585d640c,0x3f79f821cf2c7075c6da6585d640c,0x3f2ddc31cb338f4114935259a7a29aabb0a2481c61440c204080c,0x3f2dd71b69961759e7e08628e430d3b5db72481c61440c204080c,0x3f2ddc31cb31461c824ab2baa9a279a551349140f38d30204080c,0x3f2dd731ca0862db724ab2baa9a279a551349140f38d30204080c,0x3f2ddc31ca0862db724ab2baa9a279a551349140f38d30204080c,0x3f2dd731cb3862db724ab2baa9a279a551349140f38d30204080c,0x3f2dd731cb3d35db724ab2baa9a279a551349140f38d30204080c],[0x3f2ddc31cb3d35db724ab2baa9a279a551349140f38d30204080c,0x3f5259a7a33cb171d2ca2481c61440c23248e28607de59504080c,0x3f5259a7a33cb1c1d2ca2481c61440c23248e28607de59504080c,0x3f2dd71b699635db7b0a2481c61440c23248e28607de59504080c,0x3f2dd731cb3d35db7b0a2481c61440c23248e28607de59504080c,0x3f2ddc31cb3d35db7b0a2481c61440c23248e28607de59504080c,0x3f51349140f38d30205559761969b71dc31ca0875db7b0a2c080c,0x3f08c9238a181f79654100b75cc7281f79654115d]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw10_pool_checked : checkCachedPool raw10PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw11PooledWords : List (List ℕ) := [[0x3f2e181f79d71baabb040c204040c,0x3f51369b71d79faabb040c204040c,0x3f2e181f79d71baabb2d0c204040c,0x3f51369b71d79faabb2d0c204040c,0x3f2e181f79d71ba2798d30204040c,0x3f51369b71d79fa2798d30204040c,0x3f2e181f79d71ba279a530204040c,0x3f51369b71d79fa279a530204040c,0x3f51369b72bb041461c824a2c040c,0x3fb6cade7e084b28920718510340c,0xfdf79daec10308100b860358,0x3f51349140f38d9a779f8212c040c,0x3f30d38f41149369b72bb2d0c240c,0x3fb2ba9d79f8212ca2481c614440c,0x3f2e181f79d729aabb040c204040c,0x3f51369b71d7a9aabb040c204040c],[0x3f2e181f79d729aabb2d0c204040c,0x3f51369b71d7a9aabb2d0c204040c,0x3f2e181f79d729a2798d30204040c,0x3f51369b71d7a9a2798d30204040c,0x3f2e181f79d729a279a530204040c,0x3f51369b71d7a9a279a530204040c,0x3f51349140f38d3020edb2ba9d79f8212ca2481d961759504080c,0xfdb72aaec1030810144da358,0xfda4d4001083b6cadd71b358,0xfdf7aaaec10308100b860358,0xfdf79daecb4308100b860358,0x3f513491aabb041461c824a2c040c,0x3f9669de75c6da4d24503ce34c40c,0x3f9669e875c6da4d24503ce34c40c,0x3f51369b71d79f8212ca2481c61440edb2ba9140f38d30204080c,0x3f51369b71d79f8212ca2481c61440edb2baa9a2798d30204080c],[0x3f51369b71d79f8212ca2481c61440edb2baa9a279a530204080c,0x3f51369b71da2798d3020c4b2b79f8212ca2481d961759504080c,0x3f51349140f38d3259a771d7abb040c20555976191c824a2c080c,0x3f51349140f38d3259a7a29aabb040c20555976191c824a2c080c,0xfecaeaa689e68607de75c6da6585d65544d24503ce34c2ca2481c61440c2040057,0xfdb72aaecb430810144da358,0xfda4d4001083b6caea71b358,0xfe084b001083b6caea79f358,0xfdf7aaaecb4308100b860358,0x3fb2b79f8212c00420c41461c824a2c00420c415d]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw11_pool_checked : checkCachedPool raw11PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw12PooledWords : List (List ℕ) := [[0x3f2ca81f79d71ba6aac40c204040c,0x3f51369b71d79fa6aac40c204040c,0x3f2ca81f79d71ba6aaec0c204040c,0x3f51369b71d79fa6aaec0c204040c,0x3f2ca81f79d71b9e694d30204040c,0x3f51369b71d79f9e694d30204040c,0x3f2ca81f79d71b9e696430204040c,0x3f51369b71d79f9e696430204040c,0x3f51369b72aac41461c824a2c040c,0xfd350004230d96675c6da358,0x3f51349140f38d96679f80a2c040c,0x3f32496679f80a2481c61440c240c,0x3f2ca81f79d728a6aac40c204040c,0x3f51369b71d7a8a6aac40c204040c,0x3f2ca81f79d728a6aaec0c204040c,0x3f51369b71d7a8a6aaec0c204040c],[0x3f2ca81f79d7289e694d30204040c,0x3f51369b71d7a89e694d30204040c,0x3f2ca81f79d7289e696430204040c,0x3f51369b71d7a89e696430204040c,0x3f30d38f41149369b72aaec0c240c,0x3fb2baa975e7e028920718510340c,0x3f9259a775c6da4d24503ce34c40c,0xfd350004230d9669dc6da358,0xfdf79daab10308100b2a0358,0xfdf79daabb0308100b2a0358,0xfca2c004230d9669de7e0358,0x3f5565d864720928b00108312ba9e7e028b0010dd,0x3f513491a6aac41461c824a2c040c,0x3f51349140f38d32496671d7aaac40c20555976191c824a2c080c,0x3f51349140f38d32496671da6aac40c20555976191c824a2c080c,0x3f51349140f38d3249669e8a6aac40c20555976191c824a2c080c],[0x3f51349140f38d32496671d7aaaec0c20555976191c824a2c080c,0x3f51349140f38d3249669e8a6aaec0c20555976191c824a2c080c,0x3f51369b71d9e694d3020555976191c61440ecaea79f80a2c080c,0xfecaeaa689e69607de75c6da6585d65544d24503ce34c2ca2481c61440c2040097,0x3faeaa689e69607de75c6da6585d65544d24503ce34c2ca2481c61440c20400d7,0xfdb729aab1030810144da358,0xfdb729aabb030810144da358,0xfdf7a9aab10308100b2a0358,0xfdf7a9aabb0308100b2a0358,0x3f513491a6aaec0c20402ca2481c61440c20400dd,0x3f2ca81f79d71b69350004230d96671b69350015d,0x3fb2ba9e7e028b00108310518720928b00108315d]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw12_pool_checked : checkCachedPool raw12PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw13PooledWords : List (List ℕ) := [[0x3f2ca9238a181fb6ebc40c204040c,0x3f51379f8218a3b6ebc40c204040c,0x3f2ca9238a181fb6ebf00c204040c,0x3f51379f8218a3b6ebf00c204040c,0x3f2ca9238a181faeaa4d30204040c,0x3f51379f8218a3aeaa4d30204040c,0x3f2ca9238a181faeaa6830204040c,0x3f51379f8218a3aeaa6830204040c,0x3f51379f82ebc41461c824a2c040c,0xfe38a1baf10308100b2a4358,0x3f51349140f38da6a8a390a2c040c,0x3f328a6a8a390a2481c61440c240c,0x3f2ca9238a182aa6830d38f41d71b6955976191c61440c204080c,0x3f2ca9238a182cb6ebc40c204040c,0x3f51379f8218acb6ebc40c204040c,0x3f2ca9238a182cb6ebf00c204040c],[0x3f51379f8218acb6ebf00c204040c,0x3f2ca9238a182caeaa4d30204040c,0x3f51379f8218acaeaa4d30204040c,0x3f2ca9238a182caeaa6830204040c,0x3f51379f8218acaeaa6830204040c,0x3f30d38f41149379f82ebf00c240c,0x3fc2fbad8628e428920718510340c,0x3fa29aab8607de4d24503ce34c40c,0x3f51379f8218aebf00c41461d961759569b71d40f38d30204080c,0x3f51379f8218aebc40c230d38f41d71b6955976191c824a2c080c,0xfdf82dbaf1030810144de358,0xfde4d4001083c2fba181f358,0xfe38adbaf10308100b2a4358,0xfe38a1bafc0308100b2a4358,0x3f2ca2481d961759569b71d40f38d328a6aaecb6ebc40c204080c,0x3f2ca2481d961759569b71d40f38d328a6aaecb6ebf00c204080c],[0x3f51349141d71b6955976191c61440f0beeb6caeaa4d30204080c,0x3f51379f821b6ebc40c230d38f41d71b6955976191c824a2c080c,0x3fbeeb6caeaa648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040117,0xfdf82dbafc030810144de358,0xfde4d4001083c2fbad81f358,0xfe428b001083c2fbad8a3358,0xfe38adbafc0308100b2a4358]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw13_pool_checked : checkCachedPool raw13PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw14PooledWords : List (List ℕ) := [[0x3ffb214310d,0xfeaa68f7210308100b2ab358,0xfeaa68de390308100b2ab358,0xfeaa68df690308100b2ab358,0x3f2caaeaa689d96bd1440c204040c,0x3f2caaeaa689e6f3d1440c204040c,0x3f2dd71b69963bf3d1440c204040c,0x3f2caaeaa689fbf3d1440c204040c,0x3f5139669e8a7bf3d1440c204040c,0x3f2caaeaa689d96bdc840c204040c,0x3f2caaeaa689e6f3dc840c204040c,0x3f5139669e8a6af3dc840c204040c,0x3f2dd71b69963bf3dc840c204040c,0x3f2caaeaa689fbf3dc840c204040c,0x3f5139669e8a7bf3dc840c204040c,0xfeaa7cf7210308100b2ab358],[0x3f2dd71b699639e378e40c204040c,0x3f2dd71b699639e37da40c204040c,0x3f2dd71b6b78e28607de59504040c,0x3f2dd71be378e28607de59504040c,0xfdb6bcf7210308100b75c358,0x3f5139669e86196bd1440c204040c,0x3f5139669e8e996bd1440c204040c,0x3f2dd71b6996289fd1440c204040c,0x3f5139669e8619f3d1440c204040c,0x3f5139669e8ebbf3d1440c204040c,0x3f2dd71b69963b9e8c840c204040c,0x3f2dd71b69963ba68c840c204040c,0x3f5139669e8bafc31c840c204040c,0x3f5139669e86196bdc840c204040c,0x3f5139669e8e996bdc840c204040c,0x3f2dd71b6996289fdc840c204040c],[0x3f2dd71b699628a7dc840c204040c,0x3f5139669e8619f3dc840c204040c,0x3f5139669e8ebbf3dc840c204040c,0x3f2caaeaa689e6e378e40c204040c,0x3f5139669e8a79e378e40c204040c,0x3f2caaeaa689e6e37da40c204040c,0x3f5139669e8a79e37da40c204040c,0x3f2caaeaa689e6badb0d30204040c,0x3f5139669e8a6abadb0d30204040c,0x3f2ca2481c617d69961759504040c,0x3f2ca2481c617df1961759504040c,0x3f5139669e88e28607de59504040c,0x3f5139669f78e28607de59504040c,0x3f513491e378e28607de59504040c,0x3f5139669e8c841461c824a2c040c,0xfe69fcf721030810144e5358],[0xfeaefcf7210308100b2ab358,0xfeaa78de390308100b2ab358,0x3f5139669e87e08628e40c204040c,0x3f5139669e8a6ae378e40c204040c,0x3f2caaeaa689f9e378e40c204040c,0x3f5139669e8eb9e378e40c204040c,0x3f5139669e8a6ae37da40c204040c,0x3f2caaeaa689f9e37da40c204040c,0x3f5139669e8eb9e37da40c204040c,0x3f2caaeaa778e28607de59504040c,0x3f2dd739e378e28607de59504040c,0x3f5139669fdc841461c824a2c040c,0x3f513491f3dc841461c824a2c040c,0x3f5565d865a6dce78df690308140c,0x3f30d38f4114939669fd1440c240c,0x3f30d38f4114939669e8da40c240c],[0x3f936df86dc74b28920718510340c,0x3fcb1c2fbadb0d38f411f3d14440c,0x3f51349140f38db2dbafc31cbdf1b71d2ca2481c61440c204080c,0x3f2dd71b69961759e7e08628e4db7a6aaca2481c61440c204080c,0x3f2caaeaa689e695349140f38d3020c417df1b69961759504080c,0xfdb6bcf4510308100b75c358,0xfdb6b8de390308100b75c358,0xfeaa78df690308100b2ab358,0x3f5139669f96196bd1440c204040c,0x3f2caaeaa796196bd1440c204040c,0x3f5139669f9e996bd1440c204040c,0x3f2caaeaa79e996bd1440c204040c,0x3f5139669f9e9b6bd1440c204040c,0x3f2dd71b699ea69fd1440c204040c,0x3f2dd71b699ea89fd1440c204040c,0x3f2dd71b699411f3d1440c204040c],[0x3f5139669f9619f3d1440c204040c,0x3f2caaeaa79619f3d1440c204040c,0x3f5139669f9699f3d1440c204040c,0x3f5139669d969bf3d1440c204040c,0x3f5139669f969bf3d1440c204040c,0x3f2dd71b6999e6f3d1440c204040c,0x3f2dd71b6999e8f3d1440c204040c,0x3f5139669d96bbf3d1440c204040c,0x3f2dd71b699ebbf3d1440c204040c,0x3f5139669f9ebbf3d1440c204040c,0x3f2caaeaa79ebbf3d1440c204040c,0x3f2dd71b699ea69e8c840c204040c,0x3f2dd71b699ebb9e8c840c204040c,0x3f2dd71b699ebba68c840c204040c,0x3f2dd71b699bafc31c840c204040c,0x3f5139669f9bafc31c840c204040c],[0x3f2caaeaa79bafc31c840c204040c,0x3f5139669f96196bdc840c204040c,0x3f2caaeaa796196bdc840c204040c,0x3f5139669f9e996bdc840c204040c,0x3f2caaeaa79e996bdc840c204040c,0x3f5139669f9e9b6bdc840c204040c,0x3f2dd71b699ea69fdc840c204040c,0x3f2dd71b699ea89fdc840c204040c,0x3f2dd71b6999e8a7dc840c204040c,0x3f2dd71b699ea8a7dc840c204040c,0x3f2dd71b699411f3dc840c204040c,0x3f5139669f9619f3dc840c204040c,0x3f2caaeaa79619f3dc840c204040c,0x3f5139669f9699f3dc840c204040c,0x3f5139669d969bf3dc840c204040c,0x3f5139669f969bf3dc840c204040c],[0x3f2dd71b6999e6f3dc840c204040c,0x3f2dd71b6999e8f3dc840c204040c,0x3f5139669d96bbf3dc840c204040c,0x3f2dd71b699ebbf3dc840c204040c,0x3f5139669f9ebbf3dc840c204040c,0x3f2caaeaa79ebbf3dc840c204040c,0x3f2dd71b699ea69e88e40c204040c,0x3f2dd71b699ea69f78e40c204040c,0x3f2dd71b699411e378e40c204040c,0x3f2dd71b699eb9e378e40c204040c,0x3f2dd71b699ea69e8da40c204040c,0x3f2dd71b699ea69f7da40c204040c,0x3f2dd71b699411e37da40c204040c,0x3f2dd71b699eb9e37da40c204040c,0x3f5134b9e378e28607de59504040c,0x3f513979e378e28607de59504040c],[0x3f513966ebbf3d1461c824a2c040c,0x3f5565d865a6dcefcf4510308140c,0x3f5565d865a6dcefcf7210308140c,0x3f9238a181f7965d867cf7210340c,0x3fcbdf3b69b71d2ca2481c614440c,0x3f79f8218a3936df8e5a6585d640c,0x3f2dd71b6bbf3d1461c824aaeaa689e695349140f38d30204080c,0xfc20402dd71b6b8de3903358,0xfd6541083105f7c699617358,0xfdb6b8df690308100b75c358,0xfe69fcf451030810144e5358,0xfe6efcf721030810144e5358,0xfe69f8de39030810144e5358,0xfeb289207185f7c9e8a6a358,0xfeb289207185f7cee8a6a358,0x3f5139669fb7e08628e40c204040c],[0x3f2caaeaa7b7e08628e40c204040c,0x3f5139669fbe9b6b78e40c204040c,0x3f5139669fb699e378e40c204040c,0x3f5139669d969be378e40c204040c,0x3f5139669fb69be378e40c204040c,0x3f5139669d96b9e378e40c204040c,0x3f5139669fbeb9e378e40c204040c,0x3f2caaeaa7beb9e378e40c204040c,0x3f5139669fbe9b6b7da40c204040c,0x3f5139669fb699e37da40c204040c,0x3f5139669d969be37da40c204040c,0x3f5139669fb69be37da40c204040c,0x3f5139669d96b9e37da40c204040c,0x3f5139669fbeb9e37da40c204040c,0x3f2caaeaa7beb9e37da40c204040c,0x3f2ca279e378e28607de59504040c],[0x3f2caaf9e378e28607de59504040c,0x3f2ca2481c617df3b7de59504040c,0x3f5134bbf3dc841461c824a2c040c,0x3f51397bf3dc841461c824a2c040c,0x3f51349143bf3d1461c824a2c040c,0x3f51349140f38db2db9b71d2c040c,0x3f5565d865a6faefcf4510308140c,0x3f5565d865a6faefcf7210308140c,0x3f5565d865a6fae78de390308140c,0x3f5565d865a6fae78df690308140c,0x3f30d38f41149397bf3d1440c240c,0x3f30d38f4114939669f7da40c240c,0x3f923df8e7aaab28920718510340c,0x3f936df8e7aaab28920718510340c,0x3f2dd71b69961759e7e08628e4db7e39aca2481c61440c204080c,0x3f5134bbf3d1461c824a2dd71b69961759e7e08628e40c204080c],[0x3f51349140f38d3020c41461c8279e37da48e28607de59504080c,0x3f51349140f38d3020c4cb1c2fbb9e37da48e28607de59504080c,0x3f51349140f38d3020c417df3beb9e37da48e28607de59504080c,0x3f51349140f38d3020c4cbdf3beb9e37da48e28607de59504080c,0x3f2caaeaa689e695349140f38db2dbb9e378e28607de59504080c,0x3f5139669e8a6aaca2481c617df3beb9e378e28607de59504080c,0x3f51349140f38db2dbafc31cbdf3beb9e378e28607de59504080c,0x3f2caaeaa689e695349140f38db2dbafc31cbdf3b7de59504080c,0x3f513491e37da40c4cbdf3b40f38d30205559761969b71d2c080c,0xfc20402dd71b6bcf45103358,0xfc20402dd71b6bcf72103358,0xfd4001083105f7cee6953358,0xfd6541083105f7ced9617358,0xfdbefcf7210308100b75c358,0xfcb001083105f7cedb71d358,0xfe6efcf451030810144e5358],[0xfe69f8df69030810144e5358,0xfeb289207185f7cefaa6a358,0xfeaaca2481c617df3bea7a293d8]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_pool_checked : checkCachedPool raw14PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw15PooledWords : List (List ℕ) := [[0x3f4936b011c,0x3f2e181f79d71bcc61440c204040c,0x3f2e181f79d71bcf41440c204040c,0x3f51369b71d79fcf41440c204040c,0xfdf79dd0510308100b860358,0x3f2e181f79d732cc61440c204040c,0x3f51369b71d7b2cc61440c204040c,0x3f51369b71dc72cc61440c204040c,0x3f2e181f79d732cf41440c204040c,0x3f51369b71d7b2cf41440c204040c,0x3f51369b71dc72cf41440c204040c,0xfdf79d9e810308100b860358,0xfdf79db2810308100b860358,0xfdf7b3d0510308100b860358,0x3f51369b730c72cc61440c204040c,0x3f2e181f7b0c72cc61440c204040c],[0x3f51369b730c72cf41440c204040c,0x3f2e181f7b0c72cf41440c204040c,0x3f2e181f79d71bb67a040c204040c,0x3f2e181f79d71bb6ca040c204040c,0xfdb72d9e81030810144da358,0xfdbbadb281030810144da358,0xfdf7ad9e810308100b860358,0xfdf7adb2810308100b860358,0x3fc124da6ef19c,0x3fc124da6f119c,0x3f5134aeb679a592388d30204040c,0x3f5136aeb679a592388d30204040c,0x3f51369b7341461d961759504040c,0x3f2e181f7b41461d961759504040c,0x3f5134b2cf41461d961759504040c,0xfdb7331851030810144da358],[0xfdbcb31851030810144da358,0xfdb733d051030810144da358,0xfdbcb3d051030810144da358,0x3f51349140fc72cc61440c204040c,0x3f51349140fc5f79d1440c204040c,0x3f51349140fc7279d1440c204040c,0x3f51349140fc5f7b41440c204040c,0x3f51349140fc72cf41440c204040c,0x3f51349140fbee79da040c204040c,0x3f2e181f7a39259a7a040c204040c,0x3f2e181f79d72eb67a040c204040c,0x3f51349140fbeeb67a040c204040c,0x3f2e181f7b0beeb67a040c204040c,0x3f2e181f79d72eb6ca040c204040c,0x3f51349140fbeeb6ca040c204040c,0x3f2e181f7b0beeb6ca040c204040c],[0x3f2ca2481c6cd140f38d30204040c,0x3f2ca2481c6cf240f38d30204040c,0x3f51369b7279a592388d30204040c,0x3f2e181f7a79a592388d30204040c,0x3f513491b679a592388d30204040c,0x3f51369b71d1461d961759504040c,0x3f5136b2cf41461d961759504040c,0x3f2e181f79d7061d961759504040c,0x3f51369b71dcc61d961759504040c,0x3f51369b71da041461c824a2c040c,0x3f51369b71dcf41461c824a2c040c,0xfd1cb31851030810144d2358,0xfd1cb3d051030810144d2358,0xfd1bad9e81030810144d2358,0xfd1badb281030810144d2358,0xfdbbad9e81030810144da358],[0xfefbad9e81030810144da358,0xfdb72db281030810144da358,0xff1cb3d0510308100b860358,0xfdfbadb2810308100b860358,0xfde76eb6ca040c20402e181f3d8,0x3f2e181fbcf411cc61440c204040c,0x3f2e181fbf0411cc61440c204040c,0x3f2e181fbcf432cc61440c204040c,0x3f51369bbf0c72cc61440c204040c,0x3f2e181fbf0c72cc61440c204040c,0x3f2e181fbcf411cf41440c204040c,0x3f2e181fbf0411cf41440c204040c,0x3f2e181fbcf432cf41440c204040c,0x3f51369bbf0c72cf41440c204040c,0x3f2e181fbf0c72cf41440c204040c,0x3f51369b7239259a7a040c204040c],[0x3f51369bc639259a7a040c204040c,0x3f51369b71d79fb67a040c204040c,0x3f51369b71d7aeb67a040c204040c,0x3f51369b730beeb67a040c204040c,0x3f51369bc70beeb67a040c204040c,0x3f51369b71d79fb6ca040c204040c,0x3f51369b71d7aeb6ca040c204040c,0x3f51369b730beeb6ca040c204040c,0x3f51369bc70beeb6ca040c204040c,0x3f2e182eb679a592388d30204040c,0x3f513491cf41461d961759504040c,0x3f2e1832cf41461d961759504040c,0x3f513491c72cc61d961759504040c,0x3f51369bc72cc61d961759504040c,0x3f2e181fc72cc61d961759504040c,0x3f51369b72ca041461c824a2c040c],[0x3f5134aeb6ca041461c824a2c040c,0xfc928b8607dec72cc61c8358,0xff1cb31851030810144da358,0xff1cb3d051030810144da358,0xfdfcb3d0510308100b860358,0xfc20402e181f7b1cb3d051033d8,0xfc20402e181f7afbad9e81033d8,0x3f513491430c72cc61440c204040c,0x3f513491430c5f79d1440c204040c,0x3f513491430c7279d1440c204040c,0x3f513491430c5f7b41440c204040c,0x3f513491430c72cf41440c204040c,0x3f513491430bee79da040c204040c,0x3f2e181fc639259a7a040c204040c,0x3f513491430beeb67a040c204040c,0x3f2e181fc70beeb67a040c204040c],[0x3f513491430beeb6ca040c204040c,0x3f2e181fc70beeb6ca040c204040c,0x3f513491b6ca041461c824a2c040c,0x3f5136aeb6ca041461c824a2c040c,0x3f513491432cf41461c824a2c040c,0x3f513491c72cf41461c824a2c040c,0x3f51369bc72cf41461c824a2c040c,0x3f30d38f4114936b2cc61440c240c,0x3f51349140f38d8a39259a7a2c79f8212ca2481c61440c204080c,0xfc20c4146cdc6da4d4001358,0xfc20c4174cdc6da4d4001358,0xfdfbad9e810308100b860358,0xfefbad9e810308100b860358,0xfefbadb2810308100b860358,0xfde772cc61440c20402e181f3d8,0xfde772cf41440c20402e181f3d8],[0xfde76eb67a040c20402e181f3d8,0xfdebeeb6ca040c20402e181f3d8,0x3fbf049369b72e21c,0x3fc7049369b73221c,0x3f2e1beeb679a592388d30204040c,0x3f2ca2481c671dc6388d30204040c,0x3f2e181f79d732c6388d30204040c,0x3f51369b71d7b2c6388d30204040c,0x3f2ca2481c6cf2c6388d30204040c,0x3f2e1c72cf41461d961759504040c,0x3f5134b0c72cc61d961759504040c,0x3f5136b0c72cc61d961759504040c,0x3f2e1830c72cc61d961759504040c,0x3fa27b5d79f8212ca2481c614440c,0x3fa2cb5d79f8212ca2481c614440c,0x3fcf2c70bdd79f8212ca2481c640c],[0x3f8a39259a7a2cb6ebd140f38d40c,0x3f51349140f38d8a39259a7a2cb6e8212ca2481c61440c204080c,0x3f51369b71d79f8212ca2481c6174cf2c639259a7a040c204080c,0x3f51369b71d79f8212ca2481c6174cf2c70beeb67a040c204080c,0x3f51369b71d79f8212ca2481c6174cf2c70beeb6ca040c204080c,0x3f51369b71d79f8212ca2481c6144a27b6ebd140f38d30204080c,0x3f51349140f38d8a39259a7a2cb6ebf0c72cc61d961759504080c,0x3f30d8a39259a7b6e41149369b71d79f8212ca2481c61440c280c,0x3fcf2c70beeb689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040017,0xfc20c417475c6da4d4001358,0xfc928b8607de75ccc61c8358,0xfc928b8607de772cc61c8358,0x3f30d38f4114935000420c4146cf249350004215d]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw15_pool_checked : checkCachedPool raw15PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw16PooledWords : List (List ℕ) := [[0x3f51349140fcc81c61440c204040c,0x3f51369b71d79f9669e80c204040c,0x3f2ca274ce28e49669e80c204040c,0x3fc2134e11c,0x3f513491432cc81c61440c204040c,0x3f2ca248ce28e49669e80c204040c,0x3f2ca81fb628e49669e80c204040c,0x3f2ca82cb628e49669e80c204040c,0xfca2c004230d8628f3209358,0x3f2ca81fb6e8e49669e80c204040c,0x3f2ca82cb6e8e49669e80c204040c,0x3f2ca248cf28e49669e80c204040c,0x3f2ca274cf28e49669e80c204040c,0xfca2c004230d8628e4b20358,0xfca2c004230d8628edb20358,0xfca2c004230d8628e4d09358],[0xfca2c004230d8628f3d09358,0x3f2ca248cf2c709669e80c204040c,0x3f2ca274cf2c709669e80c204040c,0x3f51369b71d79f8e284d30204040c,0xfca2c004230d862cb3209358,0xfca2c004230d8628e47e0358,0xfca2c004230d862badb20358,0xfc928b00108c3618a3925cf43d8,0x3f2ca81fb6ebf09669e80c204040c,0x3f2ca82cb6ebf09669e80c204040c,0x3f51369b71d79fb6e9e80c204040c,0x3f51369b71d79fb6e38d30204040c,0x3f51369b71d79fb6e84d30204040c,0x3f51349140f38d8628f424a2c040c,0x3f51349140f38d86eb6c80a2c040c,0x3f5565d8647209d259a7a0308140c],[0xfca2c004230d862cb3d09358,0xfca2c004230d8628ed7e0358,0xfca2c004230d862bad7e0358,0xfc928b00108c3618a3932cc83d8,0xfe028b00108c3618a3925b6c3d8,0xfe028b00108c3618a392eb6c3d8,0x3fc6284d3b019c,0x3f513491c72cc81c61440c204040c,0x3f2ca248cf2c649669e80c204040c,0x3f2ca274cf2c649669e80c204040c,0x3f2ca264972c5140f38d30204040c,0x3f2ca274cf2c5140f38d30204040c,0x3f51369b71d79fb4f38d30204040c,0x3f51349140f38d8628c824a2c040c,0x3f51349140f38d872cc824a2c040c,0x3f51349140f38d8628e424a2c040c],[0x3f51349140f38d872cf424a2c040c,0x3f51349140f38d8628e480a2c040c,0x3f51349140f38d8628ec80a2c040c,0x3f5565d86472339259a7a0308140c,0x3f5565d8647209d33c8e34c08140c,0x3f30d8628e4cf42481c61440c240c,0xfe07edb8f38d3020402ca358,0xfe0b2db8f38d3020402ca358,0xfe028b00108c3618a3925b5f3d8,0xfc928b00108c3618a3932cf43d8,0x3fbe284d3b019c,0x3f2ca81f79d71b9669e80c204040c,0x3f2ca81fb6ebe49669e80c204040c,0x3f2ca82cb6ebe49669e80c204040c,0x3f51369b71d79fb669e80c204040c,0x3f2ca82cb669648e284d30204040c],[0x3f2ca274ce69648e284d30204040c,0x3f2ca81fb6e9648e284d30204040c,0x3f2ca82cb6e9648e284d30204040c,0x3f2ca248cf29648e284d30204040c,0x3f2ca274cf29648e284d30204040c,0x3f2ca81fb6ebf08e284d30204040c,0x3f2ca82cb6ebf08e284d30204040c,0x3f2ca248cf2c708e284d30204040c,0x3f2ca274cf2c708e284d30204040c,0x3f2ca81fb6ebf0c6284d30204040c,0x3f2ca82cb6ebf0c6284d30204040c,0x3f5565d8647233cb19a7a0308140c,0x3f5565d8647209d33ca7a0308140c,0x3f5565d8647233cb13ce34c08140c,0xfc928b00108c3618a3c72cc83d8,0xfec80a2c004230d8628e4966bad458],[0xff424a2c004230d8628e4966cb3458,0x3f87038d11c,0x3f51369bc628e49669e80c204040c,0x3f513491430c729669e80c204040c,0x3f2ca274ccf411be69e80c204040c,0x3f2ca274cf2411be69e80c204040c,0x3f2ca274ccf430be69e80c204040c,0x3f2ca248cf2c70be69e80c204040c,0x3f2ca274cf2c70be69e80c204040c,0x3f2ca81fb4f411c669e80c204040c,0x3f2ca82cb4f411c669e80c204040c,0x3f2ca81fb6e411c669e80c204040c,0x3f2ca82cb6e411c669e80c204040c,0x3f2ca81f79d71bc669e80c204040c,0x3f2ca81fb4f430c669e80c204040c,0x3f2ca82cb4f430c669e80c204040c],[0x3f2ca81fb6ebf0c669e80c204040c,0x3f2ca82cb6ebf0c669e80c204040c,0x3f51369b71d79fb6ebe80c204040c,0x3f2ca82496ebd140f38d30204040c,0x3f2ca81fb6ebd140f38d30204040c,0x3f2ca82cb6ebd140f38d30204040c,0x3f2ca248cf2c7040f38d30204040c,0x3f2ca274cf2c7040f38d30204040c,0x3f2ca81f79d71b8e284d30204040c,0x3f2ca248cf2c70be284d30204040c,0x3f2ca274cf2c70be284d30204040c,0x3f5565d8647233cb18a134c08140c,0x3f30d3aeb6c80a2481c61440c240c,0x3f30d38f432cf42481c61440c240c,0x3f30d38fc72cf42481c61440c240c,0x3f30d862c72cf42481c61440c240c],[0x3f2ca2481c61440e89e696c81f79d71b69349140f38d30204080c,0xfe89e6964d09207185103358,0xfe89e6973d09207185103358,0xfc9233c8f38d3020402ca358,0xfc9d33c8f38d3020402ca358,0xfe07edbaf38d3020402ca358,0xfe0b2dbaf38d3020402ca358,0xfcd8628f3d0928b00108c358,0xfe028b00108c3618a392eb5f3d8,0xfe028b00108c3618a3beeb5f3d8,0xfe79a591f80a2481c61440e83d8,0xfc928b00108c3618a3c72cf43d8,0x3f3b084d11c,0x3f8afc0e36119c,0x3fba38a134ec2f21c,0x3fca38a134ec3121c],[0x3f51369bc628c81c61440c204040c,0x3f51369b9648c81c61440c204040c,0x3f51369bc648c81c61440c204040c,0x3f51369b8e2cc81c61440c204040c,0x3f51369b8e4cc81c61440c204040c,0x3f51369b964cc81c61440c204040c,0x3f51369bc72cc81c61440c204040c,0x3f51369bc728e49669e80c204040c,0x3f513491430bee9669e80c204040c,0x3f2ca81fb6ebf040f38d30204040c,0x3f2ca82cb6ebf040f38d30204040c,0x3f51369bc729648e284d30204040c,0x3f51349140f3b0c72cc824a2c040c,0x3f51349140f3b0c72cf424a2c040c,0x3f51349140f3b0beeb5f80a2c040c,0x3f51349140f3b0beeb6c80a2c040c],[0x3f5565d8647233cb1c27a0308140c,0x3f5565d8647209d33cb1a0308140c,0x3fa279a592d7e028920718510340c,0x3fa279a592db2028920718510340c,0x3fa279a592fc31cb320718510340c,0x3fbeeb6c81f79d71b69349140f40c,0x3f2ca2481c61440e89eeb6c81f79d71b69349140f38d30204080c,0x3f51349140fbeeb5f80a2481c61440e89e69648e284d30204080c,0x3f2ca81f79d71bc72cf42481c61440e89e69648e284d30204080c,0x3f2ca81fb6ebf0c72cf42481c61440e89e69648e284d30204080c,0x3f2ca82cb6ebf0c72cf42481c61440e89e69648e284d30204080c,0x3f51369b71d79fb6e40f38d8628e49669e80c41461c824a2c080c,0x3f5565d8647233cb1c2fbadb207de75c6da4d24503ce34c08180c,0x3fcf2c70beeb689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040057,0xfe89e6cb3d09207185103358,0xfe89f1cb3d09207185103358],[0xfca2c004230d871cb3209358,0xfcd862cb3d0928b00108c358,0xfcd871cb3d0928b00108c358,0xfd350004230d8628e46da358,0xfd350004230d8628f16da358,0xfe79a5b5f80a2481c61440e83d8,0xfe79aeb5f80a2481c61440e83d8,0xfe79a5932cf42481c61440e83d8,0xfe79a5c72cf42481c61440e83d8,0xfdf80a2c004230d8628e4966bad458,0xfdf80a2c004230d8628e496fbad458,0xfc824a2c004230d8628e4971cb3458,0xff424a2c004230d8628e4971cb3458,0x3f38d862c7019c,0x3f2ca248cf238d30204051349140f38d30204015d]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw16_pool_checked : checkCachedPool raw16PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw17PooledWords : List (List ℕ) := [[0x3f4936af11c,0x3f2ca81f79d71bc861440c204040c,0x3f2ca81f79d71bcb31440c204040c,0x3f2ca81f79d731c861440c204040c,0x3f51369b71dc31c861440c204040c,0x3f2ca81f79d731cb31440c204040c,0x3f51369b71d7b1cb31440c204040c,0x3f51369b71dc31cb31440c204040c,0xfde76b9c40c20402ca81f358,0xfdb69350004230d8628e496675c458,0xfdb69350004230d8628e4966b1c458,0x3f51369b72fc31c861440c204040c,0x3f2ca81f7afc31c861440c204040c,0x3f51369b72fc31cb31440c204040c,0x3f2ca81f7afc31cb31440c204040c,0x3f2ca81f79d71bb269c40c204040c],[0x3f2ca81f79d71bb2b9c40c204040c,0x3fbd24da6ee19c,0x3f5134adb269648e284d30204040c,0x3f5136adb269648e284d30204040c,0x3f51369b7331461d961759504040c,0x3f5134b1cb31461d961759504040c,0xfdccb31440c204051369b358,0xfdcb2b9c40c204051369b358,0xfdeb2b9c40c20402ca81f358,0xfdf80a2c004230d8628e4966b1e458,0xfdb69350004230d8628e4966b2d458,0x3f51349140fc31c861440c204040c,0x3f51349140fc31cb31440c204040c,0x3f51349140fbad79d9c40c204040c,0x3f2ca81f79d72db269c40c204040c,0x3f51349140fbadb269c40c204040c],[0x3f2ca81f79d72db2b9c40c204040c,0x3f51349140fbadb2b9c40c204040c,0x3f2ca2481c6c9140f38d30204040c,0x3f2ca2481c6cb140f38d30204040c,0x3f51369b7269648e284d30204040c,0x3f513491b269648e284d30204040c,0x3f5136b1cb31461d961759504040c,0x3f51369b71d9c41461c824a2c040c,0x3f51369b71dcb31461c824a2c040c,0x3fcb149369b71d79f80a2481c640c,0xff1c861440c204051369b358,0xff1cb31440c204051369b358,0xfecb5140f38d8628e4966358,0x3f2ca81fb8f411c861440c204040c,0x3f2ca81fbaf411c861440c204040c,0x3f2ca81fb8f431c861440c204040c],[0x3f51369bbafc31c861440c204040c,0x3f2ca81fbafc31c861440c204040c,0x3f2ca81fb8f411cb31440c204040c,0x3f2ca81fbaf411cb31440c204040c,0x3f2ca81fb8f431cb31440c204040c,0x3f51369bbafc31cb31440c204040c,0x3f2ca81fbafc31cb31440c204040c,0x3f2ca81f7a69648e284d30204040c,0x3f513491cb31461d961759504040c,0x3f513491c31c861d961759504040c,0x3f51369bc31c861d961759504040c,0x3f51369b72b9c41461c824a2c040c,0x3f5134adb2b9c41461c824a2c040c,0xff2c5140f38d3020c4146358,0xfedb2b9c40c204051369b358,0xfedb2b9c40c20405136ae358],[0xff2c5140f38d3020c4173358,0xfee69350004230d8628e4966b2d458,0xfdc6da4d400108c3618a39259acb5d4d8,0x3f1b2c70be028920729c,0x3f51349142fc31c861440c204040c,0x3f51349142fc31cb31440c204040c,0x3f51349142fbad79d9c40c204040c,0x3f2ca81f7a28e49669c40c204040c,0x3f51349142fbadb269c40c204040c,0x3f2ca81f7afbadb269c40c204040c,0x3f51349142fbadb2b9c40c204040c,0x3f2ca81f7afbadb2b9c40c204040c,0x3f513491b2b9c41461c824a2c040c,0x3f5136adb2b9c41461c824a2c040c,0x3f513491431cb31461c824a2c040c,0x3f513491c31cb31461c824a2c040c],[0x3f51369bc31cb31461c824a2c040c,0x3f30d38f4114936b1c861440c240c,0xfc72092a07dec31cb3146358,0xfecb6e40f38d8628e4966358,0xfecb5140f38d3020c49eb358,0xff1c861440c20405136b0358,0xff1cb31440c20405136b0358,0xfddb6cae710308100b2a07de3d8,0xfdf80a2c004230d8628e4966b2d458,0x3fbd24da6f019c,0x3fbaf49369b72d21c,0x3f51369b7228e49669c40c204040c,0x3f51369bc228e49669c40c204040c,0x3f51369b71d79fb269c40c204040c,0x3f51369b71d7adb269c40c204040c,0x3f51369b72fbadb269c40c204040c],[0x3f51369bc2fbadb269c40c204040c,0x3f51369b71d79fb2b9c40c204040c,0x3f51369b71d7adb2b9c40c204040c,0x3f51369b72fbadb2b9c40c204040c,0x3f51369bc2fbadb2b9c40c204040c,0x3f2ca82db269648e284d30204040c,0x3f2ca2481c6cb1c2284d30204040c,0x3f5134afc31c861d961759504040c,0x3f5136afc31c861d961759504040c,0x3fcf2c70bee75e7e028920718540c,0x3f51349140f38d8628e49669ebb1d79f80a2481c61440c204080c,0x3f51369b71dbafc31c861c824a81f7ab9e69648e284d30204080c,0x3f51369b71d79f80a2481c6cb1c2fbadb269648e284d30204080c,0x3f51349140f38d8628e4966b1d79fc31cb31461d961759504080c,0x3f51349140f38d3020c49ebb2d81fc31cb31461d961759504080c,0x3f2ca81f79d71b69349140f38d862c31cb31461d961759504080c],[0x3f51349140f38d3020c49eb79f82fc31cb31461d961759504080c,0x3f51349140f38d8628e4966b2dbafc31cb31461d961759504080c,0x3f51349140f38d3020c49ebb2dbafc31cb31461d961759504080c,0x3f51349140f38d8628e49669ebb2dbafc31c861d961759504080c,0xff2c7040f38d3020c4146358,0xfc72092a07de75ccb3146358,0xfc72092a07de771cb3146358,0xfd350004230d86275c6da358,0xfedb2b9c40c20402ca81f358,0xff2c7040f38d3020c4173358,0xfddc72cc510308100b2a07de3d8,0xfde7e028b00108c3618a39259acb6e4d8,0xfdc6da4d400108c3618a39259acb6e4d8,0x3f24a82fc31c861c829c]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw17_pool_checked : checkCachedPool raw17PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw18PooledWords : List (List ℕ) := [[0x3f2ca9238a181fa6aac40c204040c,0x3f51379f8218a3a6aac40c204040c,0x3f2ca9238a1828a6aac40c204040c,0x3f51379f8218a8a6aac40c204040c,0x3f51379f8219e8a6aac40c204040c,0x3f51379f8269e8a6aac40c204040c,0x3f2ca9238a69e8a6aac40c204040c,0x3f2ca9238a181f9e694d30204040c,0x3f51379f8218a39e694d30204040c,0x3f51379f821a689e694d30204040c,0x3f51379f82aa689e694d30204040c,0x3f2ca9238aaa689e694d30204040c,0xfdf829aab1030810144de358,0xfe38a9aab10308100b2a4358,0x3f51379f8339e8a6aac40c204040c,0x3f2ca9238b39e8a6aac40c204040c],[0x3f2ca9238a1833a6aac40c204040c,0x3f51379f8218b3a6aac40c204040c,0xfe09e694d30204051379f358,0xfe29e694d3020402ca923358,0xff1a29aab10308155a6f0358,0xff1a29aab10308155abf0358,0xff5a29aab1030815565f6358,0xff5a29aab103081556df6358,0x3f2ca9238a181fd35d9759504040c,0x3f51379f8218a3d35d9759504040c,0x3f2ca9238a181fd35db759504040c,0x3f51379f8218a3d35db759504040c,0x3f2ca9238a181fcb1c1b69504040c,0x3f51379f8218a3cb1c1b69504040c,0x3f2ca9238a181fcb1c2f69504040c,0x3f51379f8218a3cb1c2f69504040c],[0x3f51379f835d976191c824a2c040c,0x3f55a6f0c729a7a29aab10308140c,0x3f55abf0c729a7a29aab10308140c,0x3f5565f6d749a7a29aab10308140c,0x3f556df6d749a7a29aab10308140c,0x3f55a6f0c72aa9a279a534c08140c,0x3f55abf0c72aa9a279a534c08140c,0x3f5565f6d74aa9a279a534c08140c,0x3f556df6d74aa9a279a534c08140c,0x3f30d9669f5d976191c61440c240c,0xfe1d765d654100b2a48e2358,0xfe1d76dd654100b2a48e2358,0xfe1c706da54100b2a48e2358,0xfe1c70bda54100b2a48e2358,0x3f51349141d71bc318a390a2c040c,0x3f30d38f41d71bc31a6aac40c240c],[0x3faeaa71c2f6955976191c614440c,0x3f6585d6df6d608628e428920740c,0x3f6585d6df6d748628e428920740c,0x3f51379f8218b5d9759569b71d40f38d9669e8a6aac40c204080c,0x3f51379f8218b5db759569b71d40f38d9669e8a6aac40c204080c,0x3f51379f8218a390a2481d961759569bc319e8a6aac40c204080c,0x3f51379f8218a390a2481d96175956afc319e8a6aac40c204080c,0x3f2ca9238a1833d35d9759504040c,0x3f51379f8218b3d35d9759504040c,0x3f2ca9238a1833d35db759504040c,0x3f51379f8218b3d35db759504040c,0x3f2ca9238a1833cb1c1b69504040c,0x3f51379f8218b3cb1c1b69504040c,0x3f2ca9238a1833cb1c2f69504040c,0x3f51379f8218b3cb1c2f69504040c,0x3f55a6f0c72ce7a29aab10308140c],[0x3f55abf0c72ce7a29aab10308140c,0x3f5565f6d74ce7a29aab10308140c,0x3f556df6d74ce7a29aab10308140c,0x3f55a6f0c72ce9a279a534c08140c,0x3f55abf0c72ce9a279a534c08140c,0x3f5565f6d74ce9a279a534c08140c,0x3f556df6d74ce9a279a534c08140c,0x3faeaa689f5db75976191c614440c,0x3faeaa68d35db75976191c614440c,0x3f9669e8cb1c2f69b71d40f38d40c,0x3f75c6dabf0c728607de4d245040c,0x3f51379f821d35d9759569b71d40f38d9669e8a6aac40c204080c,0x3f51379f8218a390a2481d961759569bc31ca8a6aac40c204080c,0xff1ca9aab10308155a6f0358,0xff1ca9aab10308155abf0358,0x3f6585d655abf0c628e428920740c],[0x3f2ca2481c61440c230d38f41d71b6afc31cb3d35d9759504080c,0x3f2ca2481c61440c230d38f41d71b6afc31cb3d35db759504080c,0x3f51349140f38d3020c41461d96175b7db5d33cb1c1b69504080c,0xff6d74cf2c70aeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040097]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_pool_checked : checkCachedPool raw18PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw19PooledWords : List (List ℕ) := [[0xfdb72f1851030810144da358,0x3f2e181f79d7191c61440c204040c,0x3f2e181f79d71bbc61440c204040c,0x3f51369b71d7aebc61440c204040c,0x3f51369b71d7b3bc61440c204040c,0x3f2e181f79d72ebc61440c204040c,0x3f2e181f79d733bc61440c204040c,0xfdbcef1851030810144da358,0x3f51369b71de991c61440c204040c,0x3f2ca248ea39259a7a040c204040c,0xfdbbaf1851030810144da358,0xffa64718510308c3628f9358,0x3f51349140fe881c61440c204040c,0x3f51349140fe991c61440c204040c,0xffa20718510308c3628f9358,0x3f51369b71dd2ebc61440c204040c],[0x3f51369b71dd33bc61440c204040c,0xfc928b8607ded33bc61c8358,0x3f51369b7239259a7a040c204040c,0xfde76ebc61440c20402e181f3d8,0xfde773bc61440c20402e181f3d8,0x3f2e181f79d7259a7a040c204040c,0xfde92388d3020402e181f358,0x3fde234e11c,0x3f2e181f7b9e991c61440c204040c,0x3f2ca248eb99259a7a040c204040c,0xfdb9669e81030810144da358,0x3f2e181f7a39259a7a040c204040c,0xfde76388d3020402e181f358,0x3f51369b739e881c61440c204040c,0x3f51369b739e991c61440c204040c,0x3f5136aeb6caeaa67a040c204040c],[0xff4baf1851030810144da358,0xff4cef18510308c3628f5358,0xfde7659a7a040c20402e181f3d8,0x3f513491439e881c61440c204040c,0x3f513491439e991c61440c204040c,0x3f2ca2481d9e9140f38d30204040c,0x3f2ca2481d9eb992388d30204040c,0xffa64718510308c34e3d0358,0x3f51369bda39259a7a040c204040c,0x3f51369b71dbc61d961759504040c,0xff4cef1851030810144da358,0x3f4936b711c,0x3f51369b71d9259a7a040c204040c,0x3f2e181f79d71b92388d30204040c,0xff69669e81030810144da358,0xffa20718510308c362e39358],[0xffa64718510308c362e39358,0x3f4b569311c,0x3f51369b923e881c61440c204040c,0x3f513491e39e881c61440c204040c,0x3f51369be39e881c61440c204040c,0x3f51369b923e991c61440c204040c,0x3f513491e39e991c61440c204040c,0x3f51369be39e991c61440c204040c,0xff4baf18510308c3628f5358,0x3f51349140fd2ebc61440c204040c,0x3f51349140fd33bc61440c204040c,0x3f51369b71d7a59a7a040c204040c,0x3f2ca248eb9e259a7a040c204040c,0x3f2ca2481c6bd140f38d30204040c,0xfc31051afb9140f38d302358,0xfd1cef1851030810144d2358],[0xfde77788d3020402e181f358,0xfded2ebc61440c20402e181f3d8,0x3f5136a5923e881c61440c204040c,0x3f5136b7923e881c61440c204040c,0x3f5136a5939e881c61440c204040c,0x3f5134b7e39e881c61440c204040c,0x3f5136b7e39e881c61440c204040c,0x3f5136a5923e991c61440c204040c,0x3f5136b7923e991c61440c204040c,0x3f5136a5939e991c61440c204040c,0x3f5134b7e39e991c61440c204040c,0x3f5136b7e39e991c61440c204040c,0x3f51369b735d2ebc61440c204040c,0x3f51369b735d33bc61440c204040c,0x3f2ca2481c6beed2388d30204040c,0x3f2ca2481c6bf3d2388d30204040c],[0x3f51369bd2ebc61d961759504040c,0x3f2e181fd2ebc61d961759504040c,0x3f51369bd33bc61d961759504040c,0x3f2e181fd33bc61d961759504040c,0x3f2e181fe0f4191c61440c204040c,0x3f2e181f923e991c61440c204040c,0x3f2e181fe39e991c61440c204040c,0x3f2e181f7b5d2ebc61440c204040c,0x3f2e181f7b5d33bc61440c204040c,0x3f51369b7359259a7a040c204040c,0x3f2e181f7b59259a7a040c204040c,0x3f51369b7379259a7a040c204040c,0x3f2ca2481c6bee40f38d30204040c,0x3f2ca2481c6bf340f38d30204040c,0x3f2ca2481d9eb9e2388d30204040c,0x3f5565d867a8e49669e810308140c],[0xff4baf1851030810144d2358,0xfdc92388d30204051369b358,0xfdf9669e810308100b860358,0xfdcd2ebc61440c204051369b3d8,0x3fdb788d38f19c,0x3f513491435d2ebc61440c204040c,0x3f513491435d33bc61440c204040c,0x3f5134aeb6caeaa67a040c204040c,0x3f2ca2481d9eb9e0f38d30204040c,0x3f51369b71d79f92388d30204040c,0xfc928b8607de773bc61c8358,0xfc204051369bde48e234c358,0xfc20402ca248eb98e234c358,0xff4baf18510308c34e3d0358,0xff4cef18510308c34e3d0358,0xff4cef1851030810144d2358],[0xfdce991c61440c204051369b3d8,0xff5d2ebc61440c204051369b3d8,0xfdcd33bc61440c204051369b3d8,0x3fe3788d38f19c,0x3f2e1837e0f4191c61440c204040c,0x3f2e1825923e991c61440c204040c,0x3f2e1837923e991c61440c204040c,0x3f2e1825939e991c61440c204040c,0x3f2e1837e39e991c61440c204040c,0x3f2e181fda39259a7a040c204040c,0x3f2ca2481c6bdd7b538d30204040c,0x3f2ca2481c6beed3538d30204040c,0x3f2ca2481c6bf3d3538d30204040c,0x3f513491d2ebc61d961759504040c,0x3f513491d33bc61d961759504040c,0x3f2e181f79d71be9961759504040c],[0x3f51349140f38d8b9e8824a2c040c,0x3fa279a592388d38f4191c614440c,0x3fd1a5124cd,0xfd5597619e9c6da4d4001358,0xfce3628dd71b69349140f358,0xfce3628f571b69349140f358,0xfcf38d8a375c6da4d2450358,0xfdeda388d3020402e181f358,0xffa20718510308c34e3f9358,0xffa64718510308c34e3f9358,0xffa20718510308c34ee39358,0xffa64718510308c34ee39358,0xff9e991c61440c204051369b3d8,0x3f4b669311c,0x3f4b769311c,0x3f4936b611c],[0x3f476d5a4d219c,0x3fdd24da6f619c,0x3f4524dadf619c,0x3f49369bbc61d941129c,0x3f693491bc61d971b29c,0x3f5002ca248eb9e3729c,0x3f8e496084b28923a29c,0x3fe6496084b28923a29c,0x3f8e4de084b28923a29c,0x3f51369bdb79259a7a040c204040c,0x3f2ca248eb9e3740f38d30204040c,0x3f5136b3bc61d9ea388d30204040c,0x3f2ca2481c6bdd73588d30204040c,0x3f2ca2481c6bdd7b588d30204040c,0x3f2ca2481c6beed3588d30204040c,0x3f2ca2481c6bf3d3588d30204040c],[0x3f30d38f4114936b3bc61440c240c,0xfc100b8607dedb738d302358,0xfc100b8607deda388d302358,0xfc4146bf375ed8e34c083358,0xfd504051369be7a6585d6358,0xfd35002ca248ea39256da358,0xff792388d30204051369b358,0xfdc64718510308c3628dd358,0xfdf8212ca248ea392575e358,0xfddbaf18510308c34ed9e358,0xff7e0f38d3020402e181f358,0xfdedb738d3020402e181f358,0xff792388d3020402e181f358,0xff4baf18510308c34e3f5358,0xff4cef18510308c34e3f5358,0xfde76f18510308c34edb5358],[0xff4baf18510308c34edb5358,0xff4cef18510308c34edb5358,0xff4baf18510308c362db5358,0xfc928b0144da6f5d33bc61c83d8,0xff5d2ebc61440c20405134913d8,0xff5d33bc61440c20405134913d8,0xff5d2ebc61440c20402e181f3d8,0xff5d33bc61440c20402e181f3d8,0xfdeda59a7a040c20402e181f3d8,0xff9e991c61440c20405136b83d8,0x3f8b738d11c,0x3f3b788d11c,0x3fd524da6f619c,0x3f4524dadf819c,0x3f5134aaaecb6ebc61440c204040c,0x3f5134b7db5d2ebc61440c204040c],[0x3f5134b7db5d33bc61440c204040c,0x3f2e181f7b79259a7a040c204040c,0x3f51369b735da59a7a040c204040c,0x3f2e181f7b5da59a7a040c204040c,0x3f535d2eb6caeaa67a040c204040c,0x3f51369b71d79fd8f38d30204040c,0x3f51369b71d7b5d8f38d30204040c,0x3f51369b71d7b7e0f38d30204040c,0x3f2ca2481d9e9b71d88d30204040c,0x3f2ca248eb9e3792388d30204040c,0x3f2e181f79d735da388d30204040c,0x3f51369b71d7b5da388d30204040c,0x3f5134b5d2ebc61d961759504040c,0x3f5134b5d33bc61d961759504040c,0x3f51349140f3b9e9961759504040c,0x3f5565d867ae789669e810308140c],[0x3f5565d864723ae788e234c08140c,0x3fa279a592388d3b9e881c614440c,0x3fe1a5124cd,0xfca2c051369bdf8e7a209358,0xfce362d9d71b69349140f358,0xfce3628e471b69349140f358,0xfce362db571b69349140f358,0xfcf38d8b675c6da4d2450358,0xfda6eebc61c824a2c0513358,0xfd65d867ae51493500055358,0xfd35002ca248ea391c6da358,0xfd35002ca248ea3925d9a358,0xfddbaf18510308c3628dc358,0xfddcef18510308c3628dc358,0xfddbaf18510308c362d9c358,0xfddcef18510308c362d9c358],[0xfdebaf18510308c3628dd358,0xfdccef18510308c3628dd358,0xfdecef18510308c3628dd358,0xfdebaf18510308c362d9d358,0xfdccef18510308c362d9d358,0xfdecef18510308c362d9d358,0xfddbaf18510308c3628de358,0xfddcef18510308c3628de358,0xfdf8212ca248eb98a391e358,0xfddbaf18510308c362d9e358,0xfdf8212ca248ea3925d9e358,0xfdedb788d3020402e181f358,0xfde76ebc61c824a2e181f358,0xfe7a04146bdb71dda4966358,0xfe7a04146bdb6b5da4966358,0xfe7a04146bdb735da4966358],[0xfe81051afb9c75e9259a7358,0xfe81051afb9c6f69259a7358,0xfe81051afb9c7769259a7358,0xfdc76f18510308c3628f5358,0xfde76f18510308c3628f5358,0xfdc76f18510308c362db5358,0xfde76f18510308c362db5358,0xff9e991c61440c20405134913d8,0xfd65410144da6f7e39e996173d8,0xff5d2ebc61440c20405136b63d8,0xfdde7a64718510308100b8607de458,0xff8e7a64718510308100b8607de458,0xfddd74baf18510308100b8607de458,0xfddd74cef18510308100b8607de458,0x3f6b649311c,0x3f477d9a4d219c],[0x3f4b7d9b69319c,0x3f4b7e1b69319c,0x3fd924da6f519c,0x3fdd24da6f819c,0x3f435db788d38f21c,0x3f437db569349121c,0x3fdb749369b73521c,0x3fe1149369bdb721c,0x3f84b28923ae7821c,0x3f8212ca248eb9e3729c,0x3f5136aaaecb6ebc61440c204040c,0x3f51369b923d2ebc61440c204040c,0x3f5136a5923d2ebc61440c204040c,0x3f5136b7923d2ebc61440c204040c,0x3f5136a5935d2ebc61440c204040c,0x3f513491db5d2ebc61440c204040c],[0x3f51369bdb5d2ebc61440c204040c,0x3f5136b7db5d2ebc61440c204040c,0x3f51369b923d33bc61440c204040c,0x3f5136a5923d33bc61440c204040c,0x3f5136b7923d33bc61440c204040c,0x3f5136a5935d33bc61440c204040c,0x3f513491db5d33bc61440c204040c,0x3f51369bdb5d33bc61440c204040c,0x3f5136b7db5d33bc61440c204040c,0x3f2e181fdb79259a7a040c204040c,0x3f5134b5db79259a7a040c204040c,0x3f2e181f79d72aa67a040c204040c,0x3f51349140fe2aa67a040c204040c,0x3f2ca248eb9e2aa67a040c204040c,0x3f2e181fdb7e1140f38d30204040c,0x3f51369b735db7e0f38d30204040c],[0x3f2e181f7b5db7e0f38d30204040c,0x3f51369b71d79fdb738d30204040c,0x3f2e181f79d735db738d30204040c,0x3f51369b71d7b5db738d30204040c,0x3f51369b735db792388d30204040c,0x3f2e181f7b5db792388d30204040c,0x3f2e181f79d71bdb788d30204040c,0x3f51369b71d79fdb788d30204040c,0x3f2e181f79d735db788d30204040c,0x3f51369b71d7b5db788d30204040c,0x3f5136b5d2ebc61d961759504040c,0x3f5136b5d33bc61d961759504040c,0x3f513491437e39e9961759504040c,0x3f51369b737e39e9961759504040c,0x3f513491db7e39e9961759504040c,0x3f51369bdb7e39e9961759504040c],[0x3f5565d8650478aa99e810308140c,0x3f5565d867ae78aa99e810308140c,0x3f5565d867ae524503ce34c08140c,0x3f30d38fe37db5d2ebc61440c240c,0x3f30d38fe37db5d33bc61440c240c,0x3f67ae5a6dc75e7e084b28920740c,0x3fdb5d33beeb6caeaa679a592340c,0x3f51369b71d79f8212ca2481d9eb98a3935d2ebc61440c204080c,0x3f51369b71d79f8212ca2481d9eb98a3db5d2ebc61440c204080c,0x3f51369b71d79f8212ca2481d9eb9e37db5d2ebc61440c204080c,0x3f51369b71d79f8212ca2481d9eb98a3935d33bc61440c204080c,0x3f51369b71d79f8212ca2481d9eb9e37db5d33bc61440c204080c,0x3f2e181f79d71b693537e39e991c6beeb6caeaa67a040c204080c,0x3f5134b3beeb6caeaa67a041461c8eb9e37d9140f38d30204080c,0x3f2ca248eb9e37db5d33beeb6caeaa67a041461d961759504080c,0x3f51369b71d79f8212ca248eb9e37db5d2ebc61d961759504080c],[0xfc100b8607dedb788d302358,0xfc4146bf375eda234c083358,0xfe89e696471be991c6144358,0xfc928b8607dee39e991c8358,0xfc928b8607dedb78a3e88358,0xfc928b8607deda5923e88358,0xfc928b8607dedb7923e88358,0xfc928b8607deda38b9e88358,0xfc928b8607deda28f9e88358,0xfc928b8607deda48f9e88358,0xfc928b8607deda5939e88358,0xfc928b8607dedb7e39e88358,0xfc923ae7871b6935002ca358,0xfc204051369be248e234c358,0xfd24da6dc75edb7e0f411358,0xfd1aa99e81030810144d2358],[0xfda6dcbc61c8e8f411493358,0xfda6dcbc61c824a2c0513358,0xfd504051349143a6585d6358,0xfdbaa99e81030810144da358,0xfd35002ca248eb99256da358,0xfd35002ca248ea39376da358,0xfdc64718510308c362e1d358,0xfdf8212ca248eb98a375e358,0xfdf8212ca248eb992375e358,0xfdf8212ca248eb992575e358,0xfdf8212ca248ea38b775e358,0xfdf8212ca248ea393775e358,0xfc4146bf375eda49669e8358,0xfde76aa67a040c20402e181f3d8,0xff5d33bc61440c20405136b63d8,0xff6d74baf18510308100b8607de458],[0xff6d74cef18510308100b8607de458,0x3f478dda4d219c,0x3f4b6ddb69319c,0x3f6f7d924da19c,0x3f4524dadb719c,0x3f23ae7884b28921c,0x3f478df66da4d221c,0x3f476df86da4d221c,0x3fdd149369bd7621c,0x3fdb549369b73721c,0x3fd9149369be3721c,0x3f20928b878e7a21c,0x3f23ae78de084b28929c,0x3fdf84524da6dcd7629c,0x3f20928b860df8e7a29c]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_pool_checked : checkCachedPool raw19PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw20PooledWords : List (List ℕ) := [[0x3f0e89e69648d91c824a2c004240c,0xfca2c004230d8628ef209358,0x3f0e89e69648e2bc824a2c004240c,0x3f30d8628e496ebc824a2c004240c,0x3f30d8628e4973bc824a2c004240c,0x3f0e89e69648eebc824a2c004240c,0x3f0e89e69648f3bc824a2c004240c,0x3f30d8628e4e991c824a2c004240c,0xfca2c004230d862cef209358,0xfd350004230d8628e46da358,0xfd350004230d8628dc6da358,0x3f0c4146e9b71d79f80a2c004240c,0x3f30d38f411e861c824a2c004240c,0x3f30d38f411e991c824a2c004240c,0xfc928b00108c3618a3933bc83d8,0xfd759504230d8628fa658358],[0xfca2c004230d862baf209358,0x3f30d8628e4d2ebc824a2c004240c,0x3f30d8628e4d33bc824a2c004240c,0x3f30d8628db71d79f80a2c004240c,0xfc928b00108c3618a392ebc83d8,0xfda4d400108c3618a392571b3d8,0x3f0e89e69648dd79f80a2c004240c,0x3f0e89e6979e991c824a2c004240c,0x3f0c4146eb971d79f80a2c004240c,0x3f0e89e695b71d79f80a2c004240c,0xfca2c004230d874baf209358,0xfca2c004230d874cef209358,0xfd867a40f38d302055597358,0xfc928b00108c3618a3d2ebc83d8,0xfc928b00108c3618a3d33bc83d8,0x3f30d8628f9e861c824a2c004240c],[0x3f30d8628f9e991c824a2c004240c,0x3f30d86eb6caeaa5f80a2c004240c,0x3f30d38f439e861c824a2c004240c,0x3f30d38f439e991c824a2c004240c,0x3f0c41461d9e8f41149350004240c,0x3f0c41461d9eb971b69350004240c,0x3f30d862d9b71d79f80a2c004240c,0x3f30d8628e4bc81d961759504240c,0xfd759504230d862e7a658358,0xfd350004230d8628f66da358,0x3fde134e11c,0x3f4b769311c,0x3f4936b711c,0x3f30d8628e471d79f80a2c004240c,0x3f0e89e69648e271b69350004240c,0xfd350004230d862d9c6da358],[0xfd350004230d8628e4d9a358,0xfd350004230d8628e4dda358,0xfda4d400108c3618a393671b3d8,0x3fd6134e11c,0x3fda134e11c,0x3f30d86271be861c824a2c004240c,0x3f30d38fe39e861c824a2c004240c,0x3f30d862e39e861c824a2c004240c,0x3f30d86271be991c824a2c004240c,0x3f30d38fe39e991c824a2c004240c,0x3f30d862e39e991c824a2c004240c,0x3f30d38f411d2ebc824a2c004240c,0x3f30d38f411d33bc824a2c004240c,0x3f30d8628e495d79f80a2c004240c,0x3f0c4146eb9e1d79f80a2c004240c,0x3f0c41461c8bcf41149350004240c],[0xfd759504230d878e7a658358,0xfd350004230d86275c6da358,0xfd350004230d8628f56da358,0xfd350004230d8628e4d5a358,0xfd85d654108c3618a3939e993d8,0x3f30d85d71be861c824a2c004240c,0x3f30d87771be861c824a2c004240c,0x3f30d85d739e861c824a2c004240c,0x3f30d3b7e39e861c824a2c004240c,0x3f30d877e39e861c824a2c004240c,0x3f30d85d71be991c824a2c004240c,0x3f30d87771be991c824a2c004240c,0x3f30d85d739e991c824a2c004240c,0x3f30d3b7e39e991c824a2c004240c,0x3f30d877e39e991c824a2c004240c,0x3f30d8628f5d2ebc824a2c004240c],[0x3f30d8628f5d33bc824a2c004240c,0x3f0c41461c8beed1b69350004240c,0x3f0c41461c8bf3d1b69350004240c,0x3f30d862d2ebc81d961759504240c,0x3f0e89e6d2ebc81d961759504240c,0x3f30d862d33bc81d961759504240c,0x3f0e89e6d33bc81d961759504240c,0xfd350004230d862ddc6da358,0xff749140f38d8628e4976358,0x3f5565d867a6dc75e7e028b00140c,0x3f0e89e6e114191c824a2c004240c,0x3f0e89e671be991c824a2c004240c,0x3f0e89e6e39e991c824a2c004240c,0x3f0e89e6975d2ebc824a2c004240c,0x3f0e89e6975d33bc824a2c004240c,0x3f30d8628f571d79f80a2c004240c],[0x3f0e89e697571d79f80a2c004240c,0x3f30d8628f771d79f80a2c004240c,0x3f0c41461c8bee41149350004240c,0x3f0c41461c8bf341149350004240c,0x3f0c41461d9eb9e1b69350004240c,0xffae5140f38d3020c4146358,0xfc922fb8f38d3020402ca358,0xfc922fccf38d3020402ca358,0xfd867ae4f38d302055597358,0xfd350004230d87675c6da358,0xfd350004230d862d5c6da358,0xfd350004230d8628f6dda358,0xfc61440c230d8628f8e7a358,0xfdb69350004230d8628e4966d9c458,0x3f4524dadf619c,0x3fda284d3b719c],[0x3f30d38f435d2ebc824a2c004240c,0x3f30d38f435d33bc824a2c004240c,0x3f30d3aeb6caeaa5f80a2c004240c,0x3f0c41461d9eb9e1149350004240c,0x3f30d8628e496671b69350004240c,0xfc8beed103ce34c08100b2893d8,0xfc8bf3d103ce34c08100b2893d8,0xfc824a2c004230d8628e4974baf458,0xfc824a2c004230d8628e4974cef458,0x3f0e89f7e114191c824a2c004240c,0x3f0e89dd71be991c824a2c004240c,0x3f0e89f771be991c824a2c004240c,0x3f0e89dd739e991c824a2c004240c,0x3f0e89f7e39e991c824a2c004240c,0x3f0e89e6d9b71d79f80a2c004240c,0x3f0c41461c8be497549350004240c],[0x3f0c41461c8beed3549350004240c,0x3f0c41461c8bf3d3549350004240c,0x3f30d38fd2ebc81d961759504240c,0x3f30d38fd33bc81d961759504240c,0x3f0e89e69648e2e9961759504240c,0x3f30d38f4114936b9e861440c240c,0x3f81f79d71b6934914191c824a40c,0x3fd2138c34d,0xfd44da6e48d9617595040358,0xffae7840f38d3020c4146358,0xfc922fbb438d3020402ca358,0xfc922fcf438d3020402ca358,0xfd867ae7838d302055597358,0xfd350004230d876ddc6da358,0xfd350004230d862d766da358,0xfd350004230d8628f5d9a358],[0xff9e861440c204051369b358,0xffa6585d65410144da6f9358,0xfc61440c230d86275c6fa358,0xfc61440c230d8628dc6fa358,0xfc61440c230d86271be7a358,0xfc61440c230d86275ce7a358,0xfc61440c230d862df8e7a358,0xfd85d654108c3618a3e39e993d8,0xfd85d654108c3618b7e39e993d8,0xfda4d400108c3618a391d71b3d8,0xfda4d400108c3618a3d9d71b3d8,0xfda4d400108c3618a3d7671b3d8,0xfda4d400108c3618a3925d5b3d8,0xfda4d400108c3618a3925d9b3d8,0x3f3b784d11c,0x3fdb584d38f19c],[0x3fe3784d38f19c,0x3feb9e280c414621c,0x3f3618af2076503ce29c,0x3f34e3ef2076638a129c,0x3f6dc767a031051ba29c,0x3fe5c767a031051ba29c,0x3f6dcde7a031051ba29c,0x3fe78de7a031051ba29c,0x3f51349140f38d873bc824a2c040c,0x3f30d862db771d79f80a2c004240c,0x3f0c4146eb9e3741149350004240c,0x3f30d873bc81d9e9b69350004240c,0x3f0c41461c8be48f569350004240c,0x3f0c41461c8be497569350004240c,0x3f0c41461c8beed3569350004240c,0x3f0c41461c8bf3d3569350004240c],[0xff6dd140f38d8628e4966358,0xff7e1140f38d8628e4966358,0xfc81d940f38d8628e4cef358,0xff649140f38d8628e4975358,0xfc61440c230d87675c6fa358,0xfc61440c230d862ddc6fa358,0xfc61440c230d87671be7a358,0xfc61440c230d87675ce7a358,0xfc61440c230d876df8e7a358,0xfda4d400108c3618a393771b3d8,0xfda4d400108c3618a3db771b3d8,0x3fdf684d38f19c,0x3fda284d3b519c,0x3f38d862e3719c,0x3fdf68a134e3f821c,0x3f5565d867ae7875e7e028b00140c],[0x3f5565d86471bae786da4d400140c,0x3f30d3aaaecb6ebc824a2c004240c,0x3f30d3b7db5d2ebc824a2c004240c,0x3f30d3b7db5d33bc824a2c004240c,0x3f0e89e697771d79f80a2c004240c,0x3f30d8628f5d9d79f80a2c004240c,0x3f0e89e6975d9d79f80a2c004240c,0x3f335d2eb6caeaa5f80a2c004240c,0x3f30d8628e4966d9149350004240c,0x3f30d8628e4975d9149350004240c,0x3f30d8628e4977e1149350004240c,0x3f0c4146eb9e3771b69350004240c,0x3f0e89e69648f5d9b69350004240c,0x3f30d8628e4975d9b69350004240c,0x3f0c41461d9ea28e469350004240c,0x3f30d3b5d2ebc81d961759504240c],[0x3f30d3b5d33bc81d961759504240c,0x3f30d38f4114b9e9961759504240c,0x3f81f79d71b6934b9e861c824a40c,0x3fe2138c34d,0xfd44dae248d9617595040358,0xfc31051bae5140f38d302358,0xffae78dcf38d3020c4146358,0xfd65d867ae51493500055358,0xfd350004230d875d9c6da358,0xfd350004230d862d76dda358,0xfdf80a2481d98e495c75e358,0xfdf80a2481d98e2e1c75e358,0xfdf80a2481d98e4e1c75e358,0xff749140f38d8628e4d76358,0xff9e861440c20405136b8358,0xffa6585d65410144dae39358],[0xfc61440c230d876ddc6fa358,0xfc928b00108c3618b5d2ebc83d8,0xfc928b00108c3618b5d33bc83d8,0xfc8beed353ce34c08100b2893d8,0xfc8bf3d353ce34c08100b2893d8,0xfd9eb94503ce34c0815565d83d8,0xfd9eb9e103ce34c0815565d83d8,0xffa18510308c3618a391d71b3d8,0xffa18510308c3618a3d9d71b3d8,0xff8e7a1851030810144da6dc3d8,0xfda4d400108c3618a3925d763d8,0xfda4d400108c3618a3925db73d8,0xffa18510308c3618a391a6f93d8,0xffa18510308c3618a3d9a6f93d8,0xffa18510308c3618a391c6f93d8,0xffa18510308c3618a3d9c6f93d8],[0xffa18510308c3618a391d7393d8,0xffa18510308c3618a3d9d7393d8,0xffa18510308c3618a36dae393d8,0xffa18510308c3618a36dce393d8,0xffa18510308c3618a3937e393d8,0xffa18510308c3618a3db7e393d8,0xff9e124503ce34c0831051ba3d8,0xfdb69350004230d8628e4975d9c458,0xfd961759504230d8628e469be7a458,0xfd961759504230d8628e471be7a458,0xfd961759504230d8628e4978e7a458,0xfd961759504230d8628e4df8e7a458,0x3f3f6de134e19c,0x3fdb784d38f19c,0x3f478dda4d219c,0x3fd6284d3b619c],[0x3fde284d3b619c,0x3f4524dadf819c,0x3fdf6d6134e3d021c,0x3f4114936b7db521c,0x3fd638a134edf621c,0x3f3ce3618b8df621c,0x3f1bae78dcc08310529c,0x3fe78dcc0831051ba29c,0x3f513491e37db5d2ebc824a2c040c,0x3f513491e37db5d33bc824a2c040c,0x3f5565d86503f8aa97e028b00140c,0x3f5565d867ae78aa97e028b00140c,0x3f5565d867ae4e3d04524d400140c,0x3f30d86aaecb6ebc824a2c004240c,0x3f30d85d71bd2ebc824a2c004240c,0x3f30d86271bd2ebc824a2c004240c],[0x3f30d87771bd2ebc824a2c004240c,0x3f30d85d735d2ebc824a2c004240c,0x3f30d38fdb5d2ebc824a2c004240c,0x3f30d862db5d2ebc824a2c004240c,0x3f30d877db5d2ebc824a2c004240c,0x3f30d85d71bd33bc824a2c004240c,0x3f30d86271bd33bc824a2c004240c,0x3f30d87771bd33bc824a2c004240c,0x3f30d85d735d33bc824a2c004240c,0x3f30d38fdb5d33bc824a2c004240c,0x3f30d862db5d33bc824a2c004240c,0x3f30d877db5d33bc824a2c004240c,0x3f0e89e6db771d79f80a2c004240c,0x3f30d3b5db771d79f80a2c004240c,0x3f0e89e69648eaa5f80a2c004240c,0x3f30d38f411e2aa5f80a2c004240c],[0x3f0c4146eb9e2aa5f80a2c004240c,0x3f0e89e6db7e0f41149350004240c,0x3f30d8628f5db7e1149350004240c,0x3f0e89e6975db7e1149350004240c,0x3f30d8628e4966db749350004240c,0x3f0e89e69648f5db749350004240c,0x3f30d8628e4975db749350004240c,0x3f30d8628f5db771b69350004240c,0x3f0e89e6975db771b69350004240c,0x3f0e89e69648e2db769350004240c,0x3f30d8628e4966db769350004240c,0x3f0e89e69648f5db769350004240c,0x3f30d8628e4975db769350004240c,0x3f30d875d2ebc81d961759504240c,0x3f30d875d33bc81d961759504240c,0x3f30d38f437e39e9961759504240c],[0x3f30d8628f7e39e9961759504240c,0x3f30d38fdb7e39e9961759504240c,0x3f30d862db7e39e9961759504240c,0x3f67ae618a39259a7a0310518740c,0x3fdb5d33beeb6caeaa5f79d71b40c,0x3f30d8628e49669e80c41461d9eb969b735d2ebc824a2c004280c,0x3f30d8628e49669e80c41461d9eb969bdb5d2ebc824a2c004280c,0x3f30d8628e49669e80c41461d9eb9e37db5d2ebc824a2c004280c,0x3f30d8628e49669e80c41461d9eb969b735d33bc824a2c004280c,0x3f30d8628e49669e80c41461d9eb9e37db5d33bc824a2c004280c,0x3f0e89e69648e284d337e39e991c8beeb6caeaa5f80a2c004280c,0x3f30d3b3beeb6caeaa5f80a2481c6eb9e37d8f41149350004280c,0x3f0c4146eb9e37db5d33beeb6caeaa5f80a2481d961759504280c,0x3f30d8628e49669e80c4146eb9e37db5d2ebc81d961759504280c,0xfe07e9a8f38d3020402ca358,0xfd504051349143a6585d6358],[0xfca2c004230d862aa97e0358,0xff4d5b6935002ca248bee358,0xff4d5b6935002ca248bf3358,0xff6dd140f38d8628e4975358,0xff7e1140f38d8628e4976358,0xffa18510308c3618a393771b3d8,0xffa18510308c3618a3db771b3d8,0xfefbb4d5140f38d3020402ca248458,0xfefcf4d5140f38d3020402ca248458,0xfc824a2c004230d8628e4d74baf458,0xfc824a2c004230d8628e4d74cef458,0x3fdd24da11c,0x3f3b7e2284d19c,0x3fe114936b719c,0x3fde38a134ed7621c,0x3fdb58a134e3f721c],[0x3fdb58e284d38fe3729c]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_pool_checked : checkCachedPool raw20PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def raw21PooledWords : List (List ℕ) := [[0xfdf83df851030810144de358,0xfc108312baa181f793500358,0xfe38a1dab10308100b2a4358,0x3f2ca9238a181ff7e1440c204040c,0x3f2ca9238a181ff461440c204040c,0x3f51379f83e1461d961759504040c,0xfedbafaab10308155a6ec358,0xfedbafdab10308155a6ec358,0xfedbbdf8510308155a6ec358,0x3f2ca9238a183cf7e1440c204040c,0x3f51379f8218bcf7e1440c204040c,0x3f2ca9238a183cf461440c204040c,0xfdff3df851030810144de358,0xfdff3d1851030810144de358,0x3f51379f82aa689e694d30204040c,0xfdf837aab1030810144de358],[0x3f2ca9238aaa689e694d30204040c,0xfdf837dab1030810144de358,0xfe38b7aab10308100b2a4358,0xfe38b7dab10308100b2a4358,0xfedbb7aab10308155a6ec358,0xff1c37aab1030815565f2358,0xfedf3d18510308155a6ec358,0xfedf3df8510308155a6ec358,0x3f51379f821efcf7e1440c204040c,0x3f51379f821efcf461440c204040c,0xfedbb7dab10308155a6ec358,0x3f2ca2481c617ebadb1b69504040c,0xfc7185fbdf2fc31c97619358,0xff1c37dab1030815565f2358,0x3f5137bcf7e1461d961759504040c,0x3f2ca2481c6f5d40f38d30204040c],[0x3f2ca2481c6f5140f38d30204040c,0xfe287cf7e1440c20402ca9233d8,0x3f513491f7e1461d961759504040c,0x3f2ca2481c617ef5d71b69504040c,0x3f51349141d73cf7e1440c204040c,0x3f51349141d73cf461440c204040c,0x3f2ca9238a181fdeaac40c204040c,0x3f2ca9238a181fdf6ac40c204040c,0x3f2ca9238a181fc31c9759504040c,0x3f2ca9238a181fbadb1b69504040c,0x3f7934ba11c,0x3f2ca2481c617ef6db1b69504040c,0x3f51379f836ac41461c824a2c040c,0xfc7185fbdbafc31c97619358,0x3f51379f821bafc31c9759504040c,0x3f2ca2481c6f7cbadb1b69504040c],[0xffbf3d1851030810144de358,0xfe2878df6ac40c20402ca9233d8,0xfeebfcf7e1440c205569bb2d3d8,0xffbf3df851030810144de358,0xfdfe37dab1030810144de358,0xfede37dab10308155a6ec358,0xfeebf8deaac40c205569bb2d3d8,0x3f2ca9238a1838deaac40c204040c,0x3f2ca9238a1838df6ac40c204040c,0x3f5137b8deaa689e694d30204040c,0x3f51379f8218a3c31c9759504040c,0x3f51379f8218a3badb1b69504040c,0x3f51379f821c2fbadb1b69504040c,0x3f51379f821f7e1461c824a2c040c,0x3f51379f821ac41461c824a2c040c,0x3f5134bcf7e1461d961759504040c],[0xfdfe37aab1030810144de358,0xfe3e37dab10308100b2a4358,0xffbf3d18510308155a6ec358,0x3fb3a71b11c,0x3f51379f83aefcf7e1440c204040c,0x3f2ca9238baefcf7e1440c204040c,0x3f51379f83aefcf461440c204040c,0x3f2ca9238baefcf461440c204040c,0x3f51379f8218a3deaac40c204040c,0x3f51379f8218a3df6ac40c204040c,0x3f51379f821e6fc31c9759504040c,0x3f2ca2481c6f7ceedb1b69504040c,0xfede37aab10308155a6ec358,0x3f51379fefcf461d961759504040c,0x3f5565f2c70beef3df8510308140c,0x3f55a6ecb6ebf0f3df8510308140c],[0x3f5565f2c70beeb7d18510308140c,0xffbf3df8510308155a6ec358,0xff1e37dab1030815565f2358,0xfc6144af6df8bf0c725d86473d8,0x3f2ca9238a182dbbe1440c204040c,0x3f51379f8218adbbe1440c204040c,0x3f51379f821b2dbbe1440c204040c,0x3f51379f821eedbbe1440c204040c,0x3f2ca9238a182fbbe1440c204040c,0x3f51379f8218afbbe1440c204040c,0x3f51379f821c2fbbe1440c204040c,0x3f51379f821eefbbe1440c204040c,0x3f51379f821b2df7e1440c204040c,0x3f51379f821badf7e1440c204040c,0x3f51379f821baff7e1440c204040c,0x3f51379f821c2ff7e1440c204040c],[0x3f51379f821b2df461440c204040c,0x3f51379f821badf461440c204040c,0x3f513491deaa689e694d30204040c,0x3f2ca2481c617ef7cb1b69504040c,0x3f55a6ecb6ebfbf3df8510308140c,0x3f55a6ecb6ebfbf3d18510308140c,0xfe3e37aab10308100b2a4358,0xff1e37aab1030815565f2358,0xfe2878deaac40c20402ca9233d8,0x3f51379f8218b8deaac40c204040c,0x3f51379f8218b8df6ac40c204040c,0x3f2ca938deaa689e694d30204040c,0x3f2ca9238a182fc31c9759504040c,0x3f51379f8218afc31c9759504040c,0x3f51379f82dbafc31c9759504040c,0x3f2ca9238adbafc31c9759504040c],[0x3f51379f838bafc31c9759504040c,0x3f2ca9238b8bafc31c9759504040c,0xfc6144af6df0c725d8647358,0x3fb1b73a11c,0x3f51379f83ab2dbbe1440c204040c,0x3f2ca9238bab2dbbe1440c204040c,0x3f51379f83aeedbbe1440c204040c,0x3f2ca9238baeedbbe1440c204040c,0x3f51379f83ac2fbbe1440c204040c,0x3f2ca9238bac2fbbe1440c204040c,0x3f51379f83aeefbbe1440c204040c,0x3f2ca9238baeefbbe1440c204040c,0x3f2ca9238ba71df7e1440c204040c,0x3f51379f83ab2df7e1440c204040c,0x3f2ca9238bab2df7e1440c204040c,0x3f51379f82fbadf7e1440c204040c],[0x3f2ca9238afbadf7e1440c204040c,0x3f51379f83abadf7e1440c204040c,0x3f2ca9238babadf7e1440c204040c,0x3f51379f82dbaff7e1440c204040c,0x3f2ca9238adbaff7e1440c204040c,0x3f51379f83abaff7e1440c204040c,0x3f2ca9238babaff7e1440c204040c,0x3f51379f831c2ff7e1440c204040c,0x3f2ca9238b1c2ff7e1440c204040c,0x3f51379f83ac2ff7e1440c204040c,0x3f2ca9238bac2ff7e1440c204040c,0x3f51379f82db3cf7e1440c204040c,0x3f2ca9238adb3cf7e1440c204040c,0x3f51379f82dbbcf7e1440c204040c,0x3f2ca9238adbbcf7e1440c204040c,0x3f51379f82fbbcf7e1440c204040c],[0x3f2ca9238afbbcf7e1440c204040c,0x3f51379f82fc3cf7e1440c204040c,0x3f2ca9238afc3cf7e1440c204040c,0x3f51379f831c3cf7e1440c204040c,0x3f2ca9238b1c3cf7e1440c204040c,0x3f2ca9238ba71df461440c204040c,0x3f51379f83ab2df461440c204040c,0x3f2ca9238bab2df461440c204040c,0x3f51379f82fbadf461440c204040c,0x3f2ca9238afbadf461440c204040c,0x3f51379f83abadf461440c204040c,0x3f2ca9238babadf461440c204040c,0x3f51379f82db3cf461440c204040c,0x3f2ca9238adb3cf461440c204040c,0x3f51379f82dbbcf461440c204040c,0x3f2ca9238adbbcf461440c204040c],[0x3f51379f82fbbcf461440c204040c,0x3f2ca9238afbbcf461440c204040c,0x3f2ca9238a181fbafac40c204040c,0x3f2ca9238a181fc2fac40c204040c,0x3f51379fe6dbafc31c9759504040c,0x3f2ca9238a181fe71c9759504040c,0x3f51379f821e7abadb1b69504040c,0x3f55a6ecb6eebbf3df8510308140c,0x3f5565f2c70ebbf3df8510308140c,0x3f55a6ecb6eebbf3d18510308140c,0x3f5565f2c70ebbf3d18510308140c,0xfd1f3d1851030810144d2358,0x3f7de4d2eb919c,0x3f51349141defcf7e1440c204040c,0x3f51349141defcf461440c204040c,0x3f51349141d738deaac40c204040c],[0x3f51349141d738df6ac40c204040c,0x3f5137afbaaa689e694d30204040c,0x3f5137afc2aa689e694d30204040c,0x3f5134b8deaa689e694d30204040c,0x3f51379f838e6fc31c9759504040c,0x3f2ca9238b8e6fc31c9759504040c,0x3f2ca9238a1838c31c9759504040c,0x3f51379f8218b8c31c9759504040c,0x3f51379f831c2fbadb1b69504040c,0x3f2ca9238b1c2fbadb1b69504040c,0x3f30d38f41d71bb2dbafac40c240c,0xfc108312baa182db1b695358,0xfdf82ebeb1030810144de358,0xfdf830beb1030810144de358,0xfe38aebeb10308100b2a4358,0xfe38b0beb10308100b2a4358],[0xfedba086b10308155a6ec358,0xfedba286b10308155a6ec358,0xff1c2086b1030815565f2358,0xff1c2286b1030815565f2358,0x3f51349140fefcf7e1440c204040c,0x3f51349140fefcf461440c204040c,0x3f51349141d7388a1ac40c204040c,0x3f51349140fe788a1ac40c204040c,0x3f2ca9238a182dbaaac40c204040c,0x3f2ca9238a182fbaaac40c204040c,0x3f2ca9238a182fc2aac40c204040c,0x3f2ca9238a1831c2aac40c204040c,0x3f51349140fe71c2aac40c204040c,0x3f51349140fe78deaac40c204040c,0x3f2ca9238a182dbafac40c204040c,0x3f2ca9238a1838bafac40c204040c],[0x3f2ca9238a1831c2fac40c204040c,0x3f51349140fe71c2fac40c204040c,0x3f2ca9238a1838c2fac40c204040c,0x3f51349140fe78c2fac40c204040c,0x3f2ca9238a182dbb6ac40c204040c,0x3f2ca9238a182fbb6ac40c204040c,0x3f2ca9238a182fc36ac40c204040c,0x3f2ca9238a1831c36ac40c204040c,0x3f51349140fe71c36ac40c204040c,0x3f51349140fe78df6ac40c204040c,0x3f5137afbbe1461d961759504040c,0x3f513491efcf461d961759504040c,0x3f51379f821e7ac31c9759504040c,0x3f2ca9238a1838e6db1b69504040c,0x3f51379f8218b8e6db1b69504040c,0x3f2ca2481c6f7cefab1b69504040c],[0x3f51349141d71bb2dbaf90a2c040c,0x3f55a6ecb6eaa9a279a534c08140c,0x3f5565f2c70aa9a279a534c08140c,0x3f30d38f4114937bcf461440c240c,0x3f30d38f41d71bb3cf461440c240c,0x3ffbdbeeb6c6da5565d864718540c,0xfc312bab7e1140f38d302358,0xfd1f3df851030810144d2358,0xfc10144deeafc31c97595358,0xfda541083105fbdbadb1b358,0xfdfbeef851030810144de358,0xfe4289207185fbd8218a3358,0xfe4289207185fbdf218a3358,0xfed860f8510308155a6ec358,0xff25d8647185fbdf2fc31358,0xfc824a9238babf0c725d86473d8],[0x3fb6c6dceb919c,0x3fca181ff461d961729c,0x3fcba81ff461d961729c,0x3fca183cf461d961729c,0x3ff461c824a92fbad29c,0x3ff461c824a93abad29c,0x3ff461c824a92fbbc29c,0x3ff461d9617cbaefc29c,0x3f51379fe7ab2dbbe1440c204040c,0x3f2ca923e7ab2dbbe1440c204040c,0x3f51379fe7aeedbbe1440c204040c,0x3f2ca923e7aeedbbe1440c204040c,0x3f51379fe7ac2fbbe1440c204040c,0x3f2ca923e7ac2fbbe1440c204040c,0x3f51379fe7aeefbbe1440c204040c,0x3f2ca923e7aeefbbe1440c204040c],[0x3f2ca923e4f411f7e1440c204040c,0x3f2ca923e5d411f7e1440c204040c,0x3f2ca923e4f41df7e1440c204040c,0x3f2ca923e7a71df7e1440c204040c,0x3f51379fe7ab2df7e1440c204040c,0x3f2ca923e7ab2df7e1440c204040c,0x3f51379fe6fbadf7e1440c204040c,0x3f2ca923e6fbadf7e1440c204040c,0x3f51379fe7abadf7e1440c204040c,0x3f2ca923e7abadf7e1440c204040c,0x3f51379fe6dbaff7e1440c204040c,0x3f2ca923e6dbaff7e1440c204040c,0x3f51379fe7abaff7e1440c204040c,0x3f2ca923e7abaff7e1440c204040c,0x3f51379fe71c2ff7e1440c204040c,0x3f2ca923e71c2ff7e1440c204040c],[0x3f51379fe7ac2ff7e1440c204040c,0x3f2ca923e7ac2ff7e1440c204040c,0x3f51379fbadb3cf7e1440c204040c,0x3f2ca923badb3cf7e1440c204040c,0x3f51379fe6db3cf7e1440c204040c,0x3f2ca923e6db3cf7e1440c204040c,0x3f51379fe6dbbcf7e1440c204040c,0x3f2ca923e6dbbcf7e1440c204040c,0x3f51379fc2fbbcf7e1440c204040c,0x3f2ca923c2fbbcf7e1440c204040c,0x3f51379fe6fbbcf7e1440c204040c,0x3f2ca923e6fbbcf7e1440c204040c,0x3f51379fbafc3cf7e1440c204040c,0x3f2ca923bafc3cf7e1440c204040c,0x3f51379fe6fc3cf7e1440c204040c,0x3f2ca923e6fc3cf7e1440c204040c],[0x3f51379fe71c3cf7e1440c204040c,0x3f2ca923e71c3cf7e1440c204040c,0x3f51379fbadefcf7e1440c204040c,0x3f2ca923badefcf7e1440c204040c,0x3f51379fbafefcf7e1440c204040c,0x3f2ca923bafefcf7e1440c204040c,0x3f51379fc2fefcf7e1440c204040c,0x3f2ca923c2fefcf7e1440c204040c,0x3f51379fc31efcf7e1440c204040c,0x3f2ca923c31efcf7e1440c204040c,0x3f51379fe7aefcf7e1440c204040c,0x3f2ca923e7aefcf7e1440c204040c,0x3f2ca923e4f411f461440c204040c,0x3f2ca923e5d411f461440c204040c,0x3f2ca923e4f41df461440c204040c,0x3f2ca923e7a71df461440c204040c],[0x3f51379fe7ab2df461440c204040c,0x3f2ca923e7ab2df461440c204040c,0x3f51379fe6fbadf461440c204040c,0x3f2ca923e6fbadf461440c204040c,0x3f51379fe7abadf461440c204040c,0x3f2ca923e7abadf461440c204040c,0x3f51379fbadb3cf461440c204040c,0x3f2ca923badb3cf461440c204040c,0x3f51379fe6db3cf461440c204040c,0x3f2ca923e6db3cf461440c204040c,0x3f51379fe6dbbcf461440c204040c,0x3f2ca923e6dbbcf461440c204040c,0x3f51379fc2fbbcf461440c204040c,0x3f2ca923c2fbbcf461440c204040c,0x3f51379fe6fbbcf461440c204040c,0x3f2ca923e6fbbcf461440c204040c],[0x3f51379fbadefcf461440c204040c,0x3f2ca923badefcf461440c204040c,0x3f51379fbafefcf461440c204040c,0x3f2ca923bafefcf461440c204040c,0x3f51379fc2fefcf461440c204040c,0x3f2ca923c2fefcf461440c204040c,0x3f51379fe7aefcf461440c204040c,0x3f2ca923e7aefcf461440c204040c,0x3f51379fbadf461d961759504040c,0x3f2ca923e6dbafc31c9759504040c,0x3f51379feedbafc31c9759504040c,0x3f2ca923eedbafc31c9759504040c,0x3f51379f8218a3e71c9759504040c,0x3f513491e71c2fbadb1b69504040c,0x3f51379f838e7abadb1b69504040c,0x3f2ca9238b8e7abadb1b69504040c],[0x3f513491df6ac41461c824a2c040c,0x3f55a6ecb79ebbf3df8510308140c,0x3f5565f2c79ebbf3df8510308140c,0x3f55a6ecb79ebbf3d18510308140c,0x3f5565f2c79ebbf3d18510308140c,0x3f30d38f41d71bb2dbb6ac40c240c,0xfc92a48e2baff7e1461c8358,0xfc81c617ef6fc228e4289358,0xfc81c617ebafee28e4289358,0xfd1e37dab1030810144d2358,0xfd4001083105fbdf1f793358,0xfc108312baa1839b1b695358,0xfdfbeeaab1030810144de358,0xff9beeaab1030810144de358,0xfdfbafaab1030810144de358,0xff9bafaab1030810144de358],[0xfdfc2faab1030810144de358,0xff9c2faab1030810144de358,0xfdfbf0aab1030810144de358,0xff9bf0aab1030810144de358,0xff9e37aab1030810144de358,0xfdfe2ebeb1030810144de358,0xff9e2ebeb1030810144de358,0xfdfe30beb1030810144de358,0xff9e30beb1030810144de358,0xfdfbeedab1030810144de358,0xff9beedab1030810144de358,0xfdfbafdab1030810144de358,0xff9bafdab1030810144de358,0xfdfc2fdab1030810144de358,0xff9c2fdab1030810144de358,0xfdfbf0dab1030810144de358],[0xff9bf0dab1030810144de358,0xff9e37dab1030810144de358,0xfe4289207185fbdf3b8a3358,0xffb860f8510308155a6ec358,0xfede2086b10308155a6ec358,0xff9e2086b10308155a6ec358,0xfede2286b10308155a6ec358,0xff9e2286b10308155a6ec358,0xfed860aab10308155a6ec358,0xff9860aab10308155a6ec358,0xfed862aab10308155a6ec358,0xff9862aab10308155a6ec358,0xff9e37aab10308155a6ec358,0xfed860dab10308155a6ec358,0xff9860dab10308155a6ec358,0xfed862dab10308155a6ec358],[0xff9862dab10308155a6ec358,0xff25d8647185fbdf3bc31358,0xfc051379f82ebf0c725d65413d8,0xfc051379f83bbf0c725d65413d8,0xfc9207185fbdbf08218a390a3d8,0xfe286dbaaac40c20402ca9233d8,0xfe286fbaaac40c20402ca9233d8,0xfe286fc2aac40c20402ca9233d8,0xfe2871c2aac40c20402ca9233d8,0xfe286dbafac40c20402ca9233d8,0xfe2878bafac40c20402ca9233d8,0xfe2871c2fac40c20402ca9233d8,0xfe2878c2fac40c20402ca9233d8,0xfe286dbb6ac40c20402ca9233d8,0xfe286fbb6ac40c20402ca9233d8,0xfe286fc36ac40c20402ca9233d8],[0xfe2871c36ac40c20402ca9233d8,0xfe2e78df6ac40c20402ca9233d8,0xfeebdf821ac40c205569bb2d3d8,0xfeebf8821ac40c205569bb2d3d8,0xfeebe38a1ac40c205569bb2d3d8,0xfeebf88a1ac40c205569bb2d3d8,0xfeebdf82aac40c205569bb2d3d8,0xfeebe182aac40c205569bb2d3d8,0xfeebe18aaac40c205569bb2d3d8,0xfeebe38aaac40c205569bb2d3d8,0xfeebdf836ac40c205569bb2d3d8,0xfeebe1836ac40c205569bb2d3d8,0xfeebe18b6ac40c205569bb2d3d8,0xfeebe38b6ac40c205569bb2d3d8,0xfeee78df6ac40c205569bb2d3d8,0x3f1bdf3bea428920729c],[0x3f1872092a4ebbf3d29c,0x3f51349141de788a1ac40c204040c,0x3f2ca9238a69e8a6aac40c204040c,0x3f2ca9238bab2dbaaac40c204040c,0x3f2ca9238bae6dbaaac40c204040c,0x3f2ca9238bac2fbaaac40c204040c,0x3f2ca9238bae6fbaaac40c204040c,0x3f2ca9238babafc2aac40c204040c,0x3f2ca9238bae6fc2aac40c204040c,0x3f2ca9238bacb1c2aac40c204040c,0x3f2ca9238bae71c2aac40c204040c,0x3f2ca9238ba71ddeaac40c204040c,0x3f2ca9238bab2ddeaac40c204040c,0x3f2ca9238afbaddeaac40c204040c,0x3f2ca9238babaddeaac40c204040c,0x3f2ca9238adbafdeaac40c204040c],[0x3f2ca9238babafdeaac40c204040c,0x3f2ca9238b1c2fdeaac40c204040c,0x3f2ca9238bac2fdeaac40c204040c,0x3f2ca9238afc31deaac40c204040c,0x3f2ca9238bac31deaac40c204040c,0x3f2ca9238bacb1deaac40c204040c,0x3f2ca9238adb38deaac40c204040c,0x3f2ca9238adbb8deaac40c204040c,0x3f2ca9238afbb8deaac40c204040c,0x3f2ca9238afc38deaac40c204040c,0x3f2ca9238b1c38deaac40c204040c,0x3f2ca9238b1cb8deaac40c204040c,0x3f51349141de78deaac40c204040c,0x3f2ca9238bae78deaac40c204040c,0x3f2ca9238bae6dbafac40c204040c,0x3f2ca9238bae78bafac40c204040c],[0x3f2ca9238bae71c2fac40c204040c,0x3f2ca9238bae78c2fac40c204040c,0x3f2ca9238bab2dbb6ac40c204040c,0x3f2ca9238bae6dbb6ac40c204040c,0x3f2ca9238bac2fbb6ac40c204040c,0x3f2ca9238bae6fbb6ac40c204040c,0x3f2ca9238babafc36ac40c204040c,0x3f2ca9238bae6fc36ac40c204040c,0x3f2ca9238bacb1c36ac40c204040c,0x3f2ca9238bae71c36ac40c204040c,0x3f2ca9238ba71ddf6ac40c204040c,0x3f2ca9238bab2ddf6ac40c204040c,0x3f2ca9238afbaddf6ac40c204040c,0x3f2ca9238babaddf6ac40c204040c,0x3f2ca9238adbafdf6ac40c204040c,0x3f2ca9238babafdf6ac40c204040c],[0x3f2ca9238b1c2fdf6ac40c204040c,0x3f2ca9238bac2fdf6ac40c204040c,0x3f2ca9238afc31df6ac40c204040c,0x3f2ca9238bac31df6ac40c204040c,0x3f2ca9238bacb1df6ac40c204040c,0x3f2ca9238adb38df6ac40c204040c,0x3f2ca9238adbb8df6ac40c204040c,0x3f2ca9238afbb8df6ac40c204040c,0x3f2ca9238afc38df6ac40c204040c,0x3f2ca9238b1c38df6ac40c204040c,0x3f2ca9238b1cb8df6ac40c204040c,0x3f51349141de78df6ac40c204040c,0x3f2ca9238bae78df6ac40c204040c,0x3f51379fe78bafc31c9759504040c,0x3f51379f838e7ac31c9759504040c,0x3f2ca9238b8e7ac31c9759504040c],[0x3f2ca9238a1838e71c9759504040c,0x3f51379f8218b8e71c9759504040c,0x3f2ca2481c6f7cefa71b69504040c,0x3f51379fe78c2fbadb1b69504040c,0x3f513491efcf7e1461c824a2c040c,0x3f51379fefcf7e1461c824a2c040c,0x3f5137b8bafac41461c824a2c040c,0x3f5134b8c2fac41461c824a2c040c,0x3f5137b8c2fac41461c824a2c040c,0x3f5137afbb6ac41461c824a2c040c,0x3f5137afc36ac41461c824a2c040c,0x3f5134b8df6ac41461c824a2c040c,0x3f5137b8df6ac41461c824a2c040c,0x3f51379f821c976191c824a2c040c,0x3f51349141d71bb218a390a2c040c,0x3f55a6dc750452f3d18510308140c],[0x3f5565f2c70beee37aab10308140c,0x3f5565f2c70beee37dab10308140c,0x3f55a6dc777aa9a279a534c08140c,0x3ffbdf3bb6c6da5565d864718540c,0x3f2ca9238a181f79349141d71bb2dbafc31efcf7e1440c204080c,0x3f51349141d71bb2dbafc31c976191c824a9238b6ac40c204080c,0xfc051379feb0c725d6541358,0xfc4af6862e5c6da541083358,0xfc824a9238b0c725d8647358,0xfc92a48fabaff7e1461c8358,0xfc81c617ef6fc3a8e4289358,0xfc81c617ebafefa8e4289358,0xfca9238b8e5c6da54100b358,0xfca9238b9e9c6da54100b358,0xfce34c083105fbdf1140f358,0xfce34c083105fbdf1d40f358],[0xfd40015565f2ea181f793358,0xfd4001083105fbdf3b793358,0xfc10144deeefc31c97595358,0xfc718512baa1831c97619358,0xfc71bd7deeafc31c97619358,0xfc71bd7e0eafc31c97619358,0xfc71bdf3beafc31c97619358,0xfda541083105fbdf2db1b358,0xfda541083105fbdf3bb1b358,0xfdde37dab10308155a6dc358,0xffbbeef851030810144de358,0xfe4289207185fbdf3bea3358,0xfe3beeaab10308100b2a4358,0xfe3bafaab10308100b2a4358,0xfe3c2faab10308100b2a4358,0xfe3bf0aab10308100b2a4358],[0xfe3e2ebeb10308100b2a4358,0xfe3e30beb10308100b2a4358,0xfe3beedab10308100b2a4358,0xfe3bafdab10308100b2a4358,0xfe3c2fdab10308100b2a4358,0xfe3bf0dab10308100b2a4358,0xff25d864718512baafc31358,0xff25d8647185fbdf3beb1358,0xff1e2086b1030815565f2358,0xff1e2286b1030815565f2358,0xff1860aab1030815565f2358,0xff1862aab1030815565f2358,0xff1860dab1030815565f2358,0xff1862dab1030815565f2358,0xfc051379feaebf0c725d65413d8,0xfc051379febbbf0c725d65413d8],[0xfc824a9238aebf0c725d86473d8,0xfca9238a1b6ebfdf851872093d8,0xfca9238a1eaebfdf851872093d8,0xfc9207185fbdbf0c618a390a3d8,0xfc9207185fbdbf0ea18a390a3d8,0xfc9207185faebfbea18a390a3d8,0xfe390a2481c617ef7cee08623d8,0xfe286dbbe1440c20402ca9233d8,0xfe286fbbe1440c20402ca9233d8,0xfe2e78deaac40c20402ca9233d8,0xfdb6950420c417ef7ceeeb6c3d8,0xfeebdf83e1440c205569bb2d3d8,0xfeebe183e1440c205569bb2d3d8,0xfeee78deaac40c205569bb2d3d8,0x3fb79e9c6ec19c,0x3f7de4d2ebb19c],[0x3fbf0e924de7e021c,0x3fc70e924de7e021c,0x3fbb8e7a71bb2d21c,0x3f862e9c6ecb6e21c,0x3f81f7934bae7821c,0x3f1bdf3beb25d864729c,0x3f51379f8269e8a6aac40c204040c,0x3f51379fee69e8a6aac40c204040c,0x3f51379f8218adbaaac40c204040c,0x3f51379f83ab2dbaaac40c204040c,0x3f51379fefab2dbaaac40c204040c,0x3f51379f83ae6dbaaac40c204040c,0x3f51379fefae6dbaaac40c204040c,0x3f51379f8218afbaaac40c204040c,0x3f51379f83ac2fbaaac40c204040c,0x3f51379fefac2fbaaac40c204040c],[0x3f51379f83ae6fbaaac40c204040c,0x3f51379fefae6fbaaac40c204040c,0x3f51379f8218afc2aac40c204040c,0x3f51379f83abafc2aac40c204040c,0x3f51379fefabafc2aac40c204040c,0x3f51379f83ae6fc2aac40c204040c,0x3f51379fefae6fc2aac40c204040c,0x3f51379f8218b1c2aac40c204040c,0x3f51379f83acb1c2aac40c204040c,0x3f51379fefacb1c2aac40c204040c,0x3f51379f83ae71c2aac40c204040c,0x3f51379fefae71c2aac40c204040c,0x3f51379f83ab2ddeaac40c204040c,0x3f51379fefab2ddeaac40c204040c,0x3f51379f82fbaddeaac40c204040c,0x3f51379feefbaddeaac40c204040c],[0x3f51379f83abaddeaac40c204040c,0x3f51379fefabaddeaac40c204040c,0x3f51379f82dbafdeaac40c204040c,0x3f51379feedbafdeaac40c204040c,0x3f51379f83abafdeaac40c204040c,0x3f51379fefabafdeaac40c204040c,0x3f51379f831c2fdeaac40c204040c,0x3f51379fef1c2fdeaac40c204040c,0x3f51379f83ac2fdeaac40c204040c,0x3f51379fefac2fdeaac40c204040c,0x3f51379f82fc31deaac40c204040c,0x3f51379feefc31deaac40c204040c,0x3f51379f83ac31deaac40c204040c,0x3f51379fefac31deaac40c204040c,0x3f51379f83acb1deaac40c204040c,0x3f51379fefacb1deaac40c204040c],[0x3f51379f82db38deaac40c204040c,0x3f51379fbadb38deaac40c204040c,0x3f51379feedb38deaac40c204040c,0x3f51379f82dbb8deaac40c204040c,0x3f51379feedbb8deaac40c204040c,0x3f51379f82fbb8deaac40c204040c,0x3f51379fc2fbb8deaac40c204040c,0x3f51379feefbb8deaac40c204040c,0x3f51379f82fc38deaac40c204040c,0x3f51379fbafc38deaac40c204040c,0x3f51379feefc38deaac40c204040c,0x3f51379f831c38deaac40c204040c,0x3f51379fef1c38deaac40c204040c,0x3f51379f831cb8deaac40c204040c,0x3f51379fc31cb8deaac40c204040c,0x3f51379fef1cb8deaac40c204040c],[0x3f51379fbade78deaac40c204040c,0x3f51379fbafe78deaac40c204040c,0x3f51379fc2fe78deaac40c204040c,0x3f51379fc31e78deaac40c204040c,0x3f51379f83ae78deaac40c204040c,0x3f51379fefae78deaac40c204040c,0x3f51379f8218a3bafac40c204040c,0x3f51379f8218adbafac40c204040c,0x3f51379f83ae6dbafac40c204040c,0x3f51379fefae6dbafac40c204040c,0x3f51379f8218b8bafac40c204040c,0x3f51379f83ae78bafac40c204040c,0x3f51379fefae78bafac40c204040c,0x3f51379f8218a3c2fac40c204040c,0x3f51379f8218b1c2fac40c204040c,0x3f51379f83ae71c2fac40c204040c],[0x3f51379fefae71c2fac40c204040c,0x3f51379f8218b8c2fac40c204040c,0x3f51379f83ae78c2fac40c204040c,0x3f51379fefae78c2fac40c204040c,0x3f51379f8218adbb6ac40c204040c,0x3f51379f83ab2dbb6ac40c204040c,0x3f51379fefab2dbb6ac40c204040c,0x3f51379f83ae6dbb6ac40c204040c,0x3f51379fefae6dbb6ac40c204040c,0x3f51379f8218afbb6ac40c204040c,0x3f51379f83ac2fbb6ac40c204040c,0x3f51379fefac2fbb6ac40c204040c,0x3f51379f83ae6fbb6ac40c204040c,0x3f51379fefae6fbb6ac40c204040c,0x3f51379f8218afc36ac40c204040c,0x3f51379f83abafc36ac40c204040c],[0x3f51379fefabafc36ac40c204040c,0x3f51379f83ae6fc36ac40c204040c,0x3f51379fefae6fc36ac40c204040c,0x3f51379f8218b1c36ac40c204040c,0x3f51379f83acb1c36ac40c204040c,0x3f51379fefacb1c36ac40c204040c,0x3f51379f83ae71c36ac40c204040c,0x3f51379fefae71c36ac40c204040c,0x3f51379f83ab2ddf6ac40c204040c,0x3f51379fefab2ddf6ac40c204040c,0x3f51379f82fbaddf6ac40c204040c,0x3f51379feefbaddf6ac40c204040c,0x3f51379f83abaddf6ac40c204040c,0x3f51379fefabaddf6ac40c204040c,0x3f51379f82dbafdf6ac40c204040c,0x3f51379feedbafdf6ac40c204040c],[0x3f51379f83abafdf6ac40c204040c,0x3f51379fefabafdf6ac40c204040c,0x3f51379f831c2fdf6ac40c204040c,0x3f51379fef1c2fdf6ac40c204040c,0x3f51379f83ac2fdf6ac40c204040c,0x3f51379fefac2fdf6ac40c204040c,0x3f51379f82fc31df6ac40c204040c,0x3f51379feefc31df6ac40c204040c,0x3f51379f83ac31df6ac40c204040c,0x3f51379fefac31df6ac40c204040c,0x3f51379f83acb1df6ac40c204040c,0x3f51379fefacb1df6ac40c204040c,0x3f51379f82db38df6ac40c204040c,0x3f51379fbadb38df6ac40c204040c,0x3f51379feedb38df6ac40c204040c,0x3f51379f82dbb8df6ac40c204040c],[0x3f51379feedbb8df6ac40c204040c,0x3f51379f82fbb8df6ac40c204040c,0x3f51379fc2fbb8df6ac40c204040c,0x3f51379feefbb8df6ac40c204040c,0x3f51379f82fc38df6ac40c204040c,0x3f51379fbafc38df6ac40c204040c,0x3f51379feefc38df6ac40c204040c,0x3f51379f831c38df6ac40c204040c,0x3f51379fef1c38df6ac40c204040c,0x3f51379f831cb8df6ac40c204040c,0x3f51379fc31cb8df6ac40c204040c,0x3f51379fef1cb8df6ac40c204040c,0x3f51379fbade78df6ac40c204040c,0x3f51379fbafe78df6ac40c204040c,0x3f51379fc2fe78df6ac40c204040c,0x3f51379fc31e78df6ac40c204040c],[0x3f51379f83ae78df6ac40c204040c,0x3f51379fefae78df6ac40c204040c,0x3f2ca92fbaaa689e694d30204040c,0x3f2ca92fc2aa689e694d30204040c,0x3f2ca2481c6f6dba694d30204040c,0x3f2ca2481c6f7cee694d30204040c,0x3f5137afbadf461d961759504040c,0x3f5137babadf461d961759504040c,0x3f5137afbbcf461d961759504040c,0x3f5134baefcf461d961759504040c,0x3f5137baefcf461d961759504040c,0x3f5137baeedbafc31c9759504040c,0x3f2ca93aeedbafc31c9759504040c,0x3f2ca923e78bafc31c9759504040c,0x3f513491e78c2fbadb1b69504040c,0x3f2ca923e78c2fbadb1b69504040c],[0x3f2ca9238a1838e7ab1b69504040c,0x3f51379f8218b8e7ab1b69504040c,0x3f51349141d71bb2dbb890a2c040c,0x3f51349141d71bb2dbba90a2c040c,0x3f55a6ecb6e9a7a29aab10308140c,0x3f5565f2c709a7a29aab10308140c,0x3f5565f2c70beeb77aab10308140c,0x3f55a6ecb6ebf0c77aab10308140c,0x3f55a6ecb6ebf0e37aab10308140c,0x3f55a6ecb6eeb9e37aab10308140c,0x3f5565f2c70eb9e37aab10308140c,0x3f5565f2c70ea48e2dab10308140c,0x3f5565f2c70beeb77dab10308140c,0x3f55a6ecb6ebf0c77dab10308140c,0x3f55a6ecb6ebf0e37dab10308140c,0x3f55a6ecb6eeb9e37dab10308140c],[0x3f5565f2c70eb9e37dab10308140c,0x3f55a6ece37aa9a279a534c08140c,0x3f5565f2e37aa9a279a534c08140c,0x3f30d38f41d73aefcf7e1440c240c,0x3f30d38f41d71bb38df6ac40c240c,0x3ffbdbeeb798628e428920718540c,0x3ffbdbf0c798628e428920718540c,0x3ffbdf3beb98628e428920718540c,0x3ffbdf3beb9bf0c725d864718540c,0x3f2ca9238a181f79349141d71b695597cbaefcf7e1440c204080c,0x3f51349140f38d9669e8a6aaf6de18a390a2481c61440c204080c,0x3f51349140f38d9669e8a6aaf6defc31c976191c61440c204080c,0x3f2ca9238a181f79349141d71bb2dbafe7aefcf461440c204080c,0x3f51349141d71b6955976191c617ef7cee69e8a6aac40c204080c,0x3f51349141d71b6955976191c617ef7cee38a1deaac40c204080c,0x3f51349141d71b6955976191c617ef7cefae78deaac40c204080c],[0x3f51349141d71bb2dbafc31c976191c824a938df6ac40c204080c,0x3f51349141d71b6955976191c617ef7cefae78df6ac40c204080c,0x3f51379f8218a390a2481c6f7cefae78deaa689e694d30204080c,0x3f51349140f38d9669e8a6aaf6df8e7aefcf461d961759504080c,0xfd44de7e0e71c97595040358,0xfc3105fbdf1140f38d302358,0xfc31051bdf1140f38d302358,0xfc76585f2c7081ff7e146358,0xfc76585f2c70860f7e146358,0xfc76585f2c70821f7e146358,0xfc617ef607f0c725d8647358,0xfc617e81fef0c725d8647358,0xfc617e821ef0c725d8647358,0xfc617ef7cef0c725d8647358,0xfd40015565f2c6181f793358,0xfd7cb1c2f8e4289207658358],[0xfd7cb1c2fea4289207658358,0xfc71bd7e0bafc31c97619358,0xfc71bdf2dbafc31c97619358,0xfc71bdf3bbafc31c97619358,0xfda541083105fbdf3b71b358,0xfddf3df8510308155a6dc358,0xfddf3d18510308155a6dc358,0xffbf3d18510308155a6dc358,0xff9e37aab10308155a6dc358,0xfe428920718512bda18a3358,0xfe428920718512bab78a3358,0xfe428920718512bdb78a3358,0xff25d864718512bdafc31358,0xff25d864718512bab7c31358,0xff25d864718512bdb7c31358,0xfd44de7e0e7ac31c975950403d8],[0xfc617ef607fabf0c725d86473d8,0xfc617ef5f83abf0c725d86473d8,0xfc617ef6183abf0c725d86473d8,0xfc617ef6087abf0c725d86473d8,0xfc617e81fefabf0c725d86473d8,0xfc617e821efabf0c725d86473d8,0xfc617ef7cefabf0c725d86473d8,0xfca9238b9b6ebfdf851872093d8,0xfca9238b9eaebfdf851872093d8,0xfc9207185fbdbf0c798a390a3d8,0xfc9207185fbdbf0eb98a390a3d8,0xfc9207185faebfbeb98a390a3d8,0xfd35000420c417ef7cefa7de3d8,0xfe390a2481c617ef7cefa8623d8,0xfe2e6dbaaac40c20402ca9233d8,0xfe2c2fbaaac40c20402ca9233d8],[0xfe2e6fbaaac40c20402ca9233d8,0xfe2bafc2aac40c20402ca9233d8,0xfe2e6fc2aac40c20402ca9233d8,0xfe2e71c2aac40c20402ca9233d8,0xfe2baddeaac40c20402ca9233d8,0xfe2bafdeaac40c20402ca9233d8,0xfe2c2fdeaac40c20402ca9233d8,0xfe2c31deaac40c20402ca9233d8,0xfe2e6dbafac40c20402ca9233d8,0xfe2e78bafac40c20402ca9233d8,0xfe2e71c2fac40c20402ca9233d8,0xfe2e78c2fac40c20402ca9233d8,0xfe2e6dbb6ac40c20402ca9233d8,0xfe2c2fbb6ac40c20402ca9233d8,0xfe2e6fbb6ac40c20402ca9233d8,0xfe2bafc36ac40c20402ca9233d8],[0xfe2e6fc36ac40c20402ca9233d8,0xfe2e71c36ac40c20402ca9233d8,0xfe2baddf6ac40c20402ca9233d8,0xfe2bafdf6ac40c20402ca9233d8,0xfe2c2fdf6ac40c20402ca9233d8,0xfe2c31df6ac40c20402ca9233d8,0xfdb6950420c417ef7cefab6c3d8,0xfeee5f821ac40c205569bb2d3d8,0xfeee638a1ac40c205569bb2d3d8,0xfeee5f82aac40c205569bb2d3d8,0xfee8a182aac40c205569bb2d3d8,0xfeee6182aac40c205569bb2d3d8,0xfee8218aaac40c205569bb2d3d8,0xfeee618aaac40c205569bb2d3d8,0xfeee638aaac40c205569bb2d3d8,0xfee81fdeaac40c205569bb2d3d8],[0xfee821deaac40c205569bb2d3d8,0xfee8a1deaac40c205569bb2d3d8,0xfee8a3deaac40c205569bb2d3d8,0xfee8a1836ac40c205569bb2d3d8,0xfee8218b6ac40c205569bb2d3d8,0xff1c976191c617ef7cefabf03d8,0xfd44de7e0e6dbafc31c97595040458,0xfd44de7e0e7abafc31c97595040458,0xfd44de7e0e7aeefc31c97595040458,0x3fb7be9c6ec19c,0x3fb6c6dcebb19c,0x3f6dcea28eeb6c21c,0x3fba38ba71bb2d21c]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_pool_checked : checkCachedPool raw21PooledWords=true := by
  decide +kernel
end FullTurnCertificate
namespace FullTurnCertificate
def supportBits {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  letI : Std.Commutative (fun a b : ℕ => a ||| b) := ⟨Nat.or_comm⟩
  letI : Std.Associative (fun a b : ℕ => a ||| b) := ⟨Nat.or_assoc⟩
  S.fold (fun a b => a ||| b) 0 (fun u => (1 : ℕ) <<< u.val)
theorem supportBits_mem {n : ℕ} (S : Finset (Fin n)) (u : Fin n) :
    (supportBits S).testBit u.val=true ↔ u∈S := by
  induction S using Finset.induction_on with
  | empty => simp [supportBits]
  | @insert a S ha ih =>
    have hs : supportBits (insert a S)=((1 : ℕ) <<< a.val) ||| supportBits S := by
      simp only [supportBits,Finset.fold_insert ha]
    rw [hs,Nat.testBit_or]
    simp only [Bool.or_eq_true,shiftOne_bit,ih,Finset.mem_insert,Fin.ext_iff]
    exact or_congr eq_comm Iff.rfl
theorem supportBits_not_mem {n : ℕ} (S : Finset (Fin n)) (u : Fin n) :
    (supportBits S).testBit u.val=false ↔ u∉S := by
  have h := supportBits_mem S u
  cases hb : (supportBits S).testBit u.val <;> simp_all
def fastSetCompatibleAtBool {n : ℕ} (sbits tbits : ℕ)
    (m a : Fin 12 → Option (Fin n)) (i : Fin 12) : Bool :=
  match m i,a i with
  | some u,some v => u.val==v.val
  | some u,none => !tbits.testBit u.val
  | none,some v => !sbits.testBit v.val
  | none,none => true
theorem fastSetCompatibleAtBool_iff {n : ℕ} (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (T : Finset (Fin n))
    (a : Fin 12 → Option (Fin n)) (i : Fin 12) :
    fastSetCompatibleAtBool (supportBits S) (supportBits T) m a i=true ↔ CompatibleAt S m T a i := by
  cases hm : m i with
  | none =>
    cases ha : a i <;>
      simp [fastSetCompatibleAtBool,CompatibleAt,hm,ha,supportBits_not_mem]
  | some u =>
    cases ha : a i with
    | none => simp [fastSetCompatibleAtBool,CompatibleAt,hm,ha,supportBits_not_mem]
    | some v =>
      by_cases huv : u=v
      · subst v
        simp [fastSetCompatibleAtBool,CompatibleAt,hm,ha]
      · have hval : u.val≠v.val := fun h => huv (Fin.ext h)
        simp [fastSetCompatibleAtBool,CompatibleAt,hm,ha,huv,hval]
def fastSetCompatibleBool {n : ℕ} (sbits tbits : ℕ)
    (m a : Fin 12 → Option (Fin n)) : Bool :=
  (List.finRange 12).all (fastSetCompatibleAtBool sbits tbits m a)
theorem fastSetCompatibleBool_iff {n : ℕ} (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (T : Finset (Fin n))
    (a : Fin 12 → Option (Fin n)) :
    fastSetCompatibleBool (supportBits S) (supportBits T) m a=true ↔ Compatible S m T a := by
  constructor
  · intro h i
    exact (fastSetCompatibleAtBool_iff S m T a i).mp
      (List.all_eq_true.mp h i (by simp))
  · intro h
    apply List.all_eq_true.mpr
    intro i _
    exact (fastSetCompatibleAtBool_iff S m T a i).mpr (h i)
def forceSupportMasks {β : Type*} (sbits tbits : ℕ) (run : ℕ → ℕ → β) : β :=
  match sbits,tbits with
  | 0,0 => run 0 0
  | 0,t+1 => run 0 (t+1)
  | s+1,0 => run (s+1) 0
  | s+1,t+1 => run (s+1) (t+1)
theorem forceSupportMasks_eq {β : Type*} (sbits tbits : ℕ) (run : ℕ → ℕ → β) :
    forceSupportMasks sbits tbits run=run sbits tbits := by
  cases sbits <;> cases tbits <;> rfl
def foldSetCompatible {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → α → Option α
  | [],input => if prune (S,m) then leaf (S,m) input else some input
  | A::rest,input =>
      let run := fun sbits tbits =>
        (candidatePatterns A m).foldlM (fun tail p =>
          let a := patternAssignment A p
          if fastSetCompatibleBool sbits tbits m a then
            let nextS := S∪cycleSupport A
            let nextM := mergeAssignment m a
            if prune (nextS,nextM) then
              foldSetCompatible leaf prune nextS nextM rest tail else some tail
          else some tail) input
      forceSupportMasks (supportBits S) (supportBits (cycleSupport A)) run
theorem foldSetCompatible_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldSetCompatible leaf prune S m faces input=foldEnumeration leaf prune S m faces input := by
  induction faces generalizing S m input with
  | nil => rfl
  | cons A rest ih =>
    simp only [foldSetCompatible,forceSupportMasks_eq,foldEnumeration]
    congr 1
    funext tail p
    by_cases hc : Compatible S m (cycleSupport A) (patternAssignment A p)
    · have hb := (fastSetCompatibleBool_iff S m (cycleSupport A) (patternAssignment A p)).mpr hc
      simp only [if_pos hc,hb,↓reduceIte]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _
    · have hb : fastSetCompatibleBool (supportBits S) (supportBits (cycleSupport A))
          m (patternAssignment A p)=false := by
        cases h : fastSetCompatibleBool (supportBits S) (supportBits (cycleSupport A))
            m (patternAssignment A p) with
        | false => rfl
        | true => exact False.elim (hc ((fastSetCompatibleBool_iff _ _ _ _).mp h))
      simp only [if_neg hc,hb,Bool.false_eq_true,↓reduceIte]
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
def parityPrune {U : Type*} (anchor : U) (lengths : U → U → Option ℕ)
    (state : PartialState U) : Bool :=
  (List.finRange 12).all (fun i => match state.2 i with
    | none => true
    | some u => match lengths anchor u with
      | none => true
      | some d => decide ((d+i.val)%2=1))
theorem parityPrune_sound {U V : Type*} [DecidableEq U]
    {H : SimpleGraph U} {G : SimpleGraph V} (hbip : G.IsBipartite)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (anchor : U) (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (h1 : E 1=f anchor) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (S : Finset U) (m : Fin 12 → Option U)
    (hm : Fits contact S m) : parityPrune anchor lengths (S,m)=true := by
  have hcancel : ∀ i : Fin 12, 1+((i-1).val : Fin 12)=i := by decide
  have hparity : ∀ i : Fin 12, ((i-1).val+i.val)%2=1 := by decide
  unfold parityPrune
  dsimp only
  apply List.all_eq_true.mpr
  intro i _
  cases hi : m i with
  | none => rfl
  | some u =>
    dsimp only
    cases hr : lengths anchor u with
    | none => rfl
    | some d =>
      simp only [decide_eq_true_eq]
      obtain ⟨p,hp,hlen⟩ := hl anchor u d hr
      have hv : OldPathValid H anchor u p := valid_of_oracle ho hp
      have hEi : E i=f u := (hc i u).mp (hm.forced hi)
      have hEnd : E (1+((i-1).val : Fin 12))=f u := by rw [hcancel i]; exact hEi
      let P : G.Walk (f anchor) (f u) := (oldPathFromValid H anchor u p hv).map f.toHom
      let Q : G.Walk (f anchor) (f u) :=
        ((forwardArc 1 (i-1).val).map E.toHom).copy h1 hEnd
      have hP : P.length=d := by
        simp only [P,Walk.length_map,oldPathFromValid_length,hlen]
      have hQ : Q.length=(i-1).val := by simp [Q]
      have heven := two_colorable_iff_forall_loop_even.mp hbip (f anchor) (P.append Q.reverse)
      have hd : Even (d+(i-1).val) := by
        simpa only [Walk.length_append,Walk.length_reverse,hP,hQ] using heven
      obtain ⟨k,hk⟩ := hd
      have hiParity := hparity i
      omega
def parityArcPrune {U : Type*} [DecidableEq U] (anchor : U)
    (lengths : U → U → Option ℕ) (state : PartialState U) : Bool :=
  parityPrune anchor lengths state && literalArcPrune lengths state
theorem parityArcPrune_sound {U V : Type*} [DecidableEq U]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length) (hbip : G.IsBipartite)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (anchor : U) (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (h1 : E 1=f anchor) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (S : Finset U) (m : Fin 12 → Option U)
    (hm : Fits contact S m) : parityArcPrune anchor lengths (S,m)=true := by
  simp only [parityArcPrune,Bool.and_eq_true]
  exact ⟨parityPrune_sound hbip oracle ho lengths hl anchor f E h1 hc S m hm,
    literalArcPrune_sound hmin oracle ho lengths hl f E hc S m hm⟩
def patchParityAnchor (p : RawPatchData) (hp : PatchPositive p) : Fin p.target.vertexCount :=
  boundedLabels p.target.vertexCount hp.1 p.turn.2.1
theorem rawPatch_transition_of_parityArcFolded {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths) (targets : List NextTarget) {α : Type*}
    (leaf : PartialState (Fin p.target.vertexCount) → α → Option α)
    (hleaf : ∀ state input rest, leaf state input=some rest →
      LeafEvidence (extensionEdges p.target.edges (cycleLabel state.2)) targets)
    (input rest : α)
    (checked : foldEnumeration leaf (parityArcPrune (patchParityAnchor p hp) lengths)
      (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp)
      (patchFaceFunctions p hp) input=some rest)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm,hpatterns,_,h1,_⟩ := rawPatch_extend_at_turn avoid.degree avoid.girth
    avoid.no16 avoid.noTheta3 avoid.noTheta5 cover p hp f
  have hmem := enumerateContacts_complete contact (parityArcPrune (patchParityAnchor p hp) lengths)
    (fun S m hfit => parityArcPrune_sound avoid.girth avoid.bipartite oracle ho lengths hl
      (patchParityAnchor p hp) f E h1 hc S m hfit)
    (patchFaceFunctions p hp) (patchFaceFunctions_injective p hp) hpatterns
    (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp) hm
    (patchFaceFunctions_cover p hp)
  have hfold : foldStates leaf
      (enumerateStates (parityArcPrune (patchParityAnchor p hp) lengths)
        (assignmentSupport (patchRootAssignment p hp))
        (patchRootAssignment p hp) (patchFaceFunctions p hp)) input=some rest := by
    simpa only [foldEnumeration_eq] using checked
  have he := evidence_of_foldStates_mem hleaf hfold hmem
  obtain ⟨R⟩ := extension_edge_realization p.target.edges hp.2.1 f E hc
  exact next_of_leafEvidence R avoid he
theorem rawPatch_transition_of_parityArcEvidence {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths) (targets : List NextTarget)
    (S : Finset (Fin p.target.vertexCount)) (faces : List (RefinementFace p.target.vertexCount))
    (tree : AssignmentTree p.target.vertexCount)
    (hS : S=assignmentSupport (patchRootAssignment p hp))
    (hroot : tree.assignment=patchRootAssignment p hp)
    (hvalid : SupportPlanValid S faces)
    (hfaces : faces.map RefinementFace.face=patchFaceFunctions p hp)
    (hcert : RefinementEvidence p.target.edges targets
      (parityArcPrune (patchParityAnchor p hp) lengths) S faces tree)
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm,hpatterns,_,h1,_⟩ := rawPatch_extend_at_turn avoid.degree avoid.girth
    avoid.no16 avoid.noTheta3 avoid.noTheta5 cover p hp f
  have hm' : Fits contact S tree.assignment := by rw [hS,hroot]; exact hm
  have hinj : ∀ F∈faces, Injective F.face := by
    intro F hF
    apply patchFaceFunctions_injective p hp
    rw [←hfaces]
    exact List.mem_map.mpr ⟨F,hF,rfl⟩
  have hpatterns' : ∀ F∈faces, ∃ pattern : OverlapPattern,
      ∀ i j, contact i=some (F.face j) ↔ OverlapRel pattern i j := by
    intro F hF
    apply hpatterns F.face
    rw [←hfaces]
    exact List.mem_map.mpr ⟨F,hF,rfl⟩
  have he := hcert contact
    (fun S m hfit => parityArcPrune_sound avoid.girth avoid.bipartite oracle ho lengths hl
      (patchParityAnchor p hp) f E h1 hc S m hfit)
    hinj hpatterns' hvalid hm'
  obtain ⟨R⟩ := extension_edge_realization p.target.edges hp.2.1 f E hc
  exact next_of_leafEvidence R avoid he
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def candidateParity {U : Type*} (anchor : U) (lengths : U → U → Option ℕ)
    (A : Fin 12 → U) : OverlapPattern → Bool
  | none => true
  | some (t,s,_,_) => match lengths anchor (A s) with
    | none => true
    | some d => decide ((d+t.val)%2=1)
theorem patternAssignment_start {U : Type*} [DecidableEq U]
    (A : Fin 12 → U) (t s : Fin 12) (flip : Bool) (k : Fin 3) :
    patternAssignment A (some (t,s,flip,k)) t=some (A s) := by
  cases flip <;> simp [patternAssignment,DodecagonTheta.reindex]
theorem mergeAssignment_new_of_compatible {U : Type*} [DecidableEq U]
    {S T : Finset U} {m a : Fin 12 → Option U}
    (compatible : Compatible S m T a) {i : Fin 12} {u : U}
    (ha : a i=some u) : mergeAssignment m a i=some u := by
  cases hm : m i with
  | none => simp only [mergeAssignment,hm,ha]
  | some v =>
    have hv : v=u := by simpa only [CompatibleAt,hm,ha] using (compatible i).1
    simp only [mergeAssignment,hm,hv]
theorem candidateParity_required {U : Type*} [DecidableEq U]
    (anchor : U) (lengths : U → U → Option ℕ) (A : Fin 12 → U)
    (p : OverlapPattern) (S : Finset U) (m : Fin 12 → Option U)
    (compatible : Compatible S m (cycleSupport A) (patternAssignment A p))
    (passed : parityPrune anchor lengths (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))=true) :
    candidateParity anchor lengths A p=true := by
  cases p with
  | none => rfl
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    have hm := mergeAssignment_new_of_compatible compatible (patternAssignment_start A t s flip k)
    have ht := List.all_eq_true.mp passed t (by simp)
    cases hr : lengths anchor (A s) with
    | none => simp only [candidateParity,hr]
    | some d => simpa only [candidateParity,hm,hr] using ht
def foldParityCandidates {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (anchor : Fin n) (lengths : Fin n → Fin n → Option ℕ)
    (S : Finset (Fin n)) (m : Fin 12 → Option (Fin n)) :
    List (Fin 12 → Fin n) → α → Option α
  | [],input => if parityArcPrune anchor lengths (S,m) then leaf (S,m) input else some input
  | A::rest,input =>
      let run := fun sbits tbits => (candidatePatterns A m).foldlM (fun tail p =>
        if candidateParity anchor lengths A p then
          let a := patternAssignment A p
          if fastSetCompatibleBool sbits tbits m a then
            let nextS := S∪cycleSupport A
            let nextM := mergeAssignment m a
            if parityArcPrune anchor lengths (nextS,nextM) then
              foldParityCandidates leaf anchor lengths nextS nextM rest tail else some tail
          else some tail
        else some tail) input
      forceSupportMasks (supportBits S) (supportBits (cycleSupport A)) run
theorem foldParityCandidates_eq_set {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (anchor : Fin n) (lengths : Fin n → Fin n → Option ℕ)
    (S : Finset (Fin n)) (m : Fin 12 → Option (Fin n))
    (faces : List (Fin 12 → Fin n)) (input : α) :
    foldParityCandidates leaf anchor lengths S m faces input=
      foldSetCompatible leaf (parityArcPrune anchor lengths) S m faces input := by
  induction faces generalizing S m input with
  | nil => rfl
  | cons A rest ih =>
    simp only [foldParityCandidates,foldSetCompatible,forceSupportMasks_eq]
    congr 1
    funext tail p
    cases hcp : candidateParity anchor lengths A p
    · simp only [Bool.false_eq_true,↓reduceIte]
      cases hcomp : fastSetCompatibleBool (supportBits S) (supportBits (cycleSupport A))
          m (patternAssignment A p)
      · rfl
      · simp only [↓reduceIte]
        cases hp : parityArcPrune anchor lengths (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
        · rfl
        · have hcompatible := (fastSetCompatibleBool_iff S m (cycleSupport A) (patternAssignment A p)).mp hcomp
          have hh : parityPrune anchor lengths (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))=true ∧
              literalArcPrune lengths (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))=true := by
            simpa only [parityArcPrune,Bool.and_eq_true] using hp
          have hc := candidateParity_required anchor lengths A p S m hcompatible hh.1
          rw [hcp] at hc
          contradiction
    · simp only [↓reduceIte]
      cases hcomp : fastSetCompatibleBool (supportBits S) (supportBits (cycleSupport A))
          m (patternAssignment A p)
      · rfl
      · simp only [↓reduceIte]
        cases hp : parityArcPrune anchor lengths (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
        · rfl
        · exact ih _ _ _
theorem foldParityCandidates_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (anchor : Fin n) (lengths : Fin n → Fin n → Option ℕ)
    (S : Finset (Fin n)) (m : Fin 12 → Option (Fin n))
    (faces : List (Fin 12 → Fin n)) (input : α) :
    foldParityCandidates leaf anchor lengths S m faces input=
      foldEnumeration leaf (parityArcPrune anchor lengths) S m faces input :=
  (foldParityCandidates_eq_set leaf anchor lengths S m faces input).trans
    (foldSetCompatible_eq leaf (parityArcPrune anchor lengths) S m faces input)
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
theorem rawPatch_transition_of_parityCached {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (oracle : Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)))
    (lengths : Fin p.target.vertexCount → Fin p.target.vertexCount → Option ℕ)
    (ho : OracleValid (natEdgeGraph p.target.vertexCount p.target.edges) oracle)
    (hl : LengthSummaryValid oracle lengths)
    (targets : List NextTarget) (pool : List (List ℕ)) (ids : List ℕ)
    (hpool : checkCachedPool pool=true)
    (checked : foldParityCandidates (cachedFoldLeaf pool targets p.target.edges)
      (patchParityAnchor p hp) lengths
      (assignmentSupport (patchRootAssignment p hp))
      (patchRootAssignment p hp) (patchFaceFunctions p hp) ids=some [])
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  apply rawPatch_transition_of_parityArcFolded avoid cover p hp oracle lengths ho hl
    targets (cachedFoldLeaf pool targets p.target.edges)
    (fun _ _ _ h => cachedFoldLeaf_sound hpool h) ids [] (f:=f)
  simpa only [foldParityCandidates_eq] using checked
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
def unpackJobIds : ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ => []
  | count+1,bits,word => word%(2^bits)::unpackJobIds count bits (word.shiftRight bits)
def runHybridFold {n : ℕ} (leaf : PartialState (Fin n) → List ℕ → Option (List ℕ))
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : List ℕ) :=
  foldFastCompatible leaf prune S m faces input
theorem runHybridFold_eq {n : ℕ} (leaf : PartialState (Fin n) → List ℕ → Option (List ℕ))
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : List ℕ) :
    runHybridFold leaf prune S m faces input=foldEnumeration leaf prune S m faces input :=
  foldFastCompatible_eq leaf prune S m faces input
def packedAssignment {n : ℕ} (word : ℕ) (i : Fin 12) : Option (Fin n) :=
  let digit := word / 64^i.val % 64
  if h : digit < n then some ⟨digit,h⟩ else none
theorem supportPlan_supportAfter {n : ℕ} {S : Finset (Fin n)}
    {faces : List (RefinementFace n)} (h : SupportPlanValid S faces) :
    supportAfter S (faces.map RefinementFace.face)=Finset.univ := by
  induction faces generalizing S with
  | nil => exact h
  | cons F faces ih =>
    obtain ⟨hT,hS,hrest⟩ := h
    simpa only [List.map_cons,supportAfter,←hT,←hS] using ih hrest
theorem refinementEvidence_of_foldEnumeration {n : ℕ}
    (edges : List (ℕ×ℕ)) (targets : List NextTarget)
    (leaf : PartialState (Fin n) → List ℕ → Option (List ℕ))
    (hleaf : ∀state input rest,leaf state input=some rest →
      LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (faces : List (RefinementFace n)) (tree : AssignmentTree n)
    (input rest : List ℕ)
    (checked : foldEnumeration leaf prune S tree.assignment
      (faces.map RefinementFace.face) input=some rest) :
    RefinementEvidence edges targets prune S faces tree := by
  intro contact hprune hinj hpatterns hvalid hm
  have hi : ∀ A∈faces.map RefinementFace.face, Injective A := by
    intro A hA
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hA
    exact hinj F hF
  have hp : ∀ A∈faces.map RefinementFace.face, ∃ p : OverlapPattern,
      ∀ i j, contact i=some (A j) ↔ OverlapRel p i j := by
    intro A hA
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hA
    exact hpatterns F hF
  have hmem := enumerateContacts_complete contact prune hprune
    (faces.map RefinementFace.face) hi hp S tree.assignment hm (supportPlan_supportAfter hvalid)
  have hf : foldStates leaf
      (enumerateStates prune S tree.assignment (faces.map RefinementFace.face)) input=some rest := by
    rw [foldEnumeration_eq]
    exact checked
  exact evidence_of_foldStates_mem hleaf hf hmem
theorem refinementEvidence_append {n : ℕ} {edges : List (ℕ×ℕ)}
    {targets : List NextTarget} {prune : PartialState (Fin n) → Bool}
    {S : Finset (Fin n)} {faces : List (RefinementFace n)}
    {xs ys : List (AssignmentTree n)}
    (hx : ∀tree∈xs, RefinementEvidence edges targets prune S faces tree)
    (hy : ∀tree∈ys, RefinementEvidence edges targets prune S faces tree) :
    ∀tree∈xs++ys, RefinementEvidence edges targets prune S faces tree := by
  intro tree ht
  rcases List.mem_append.mp ht with h | h
  · exact hx tree h
  · exact hy tree h
theorem refinementEvidence_singleton {n : ℕ} {edges : List (ℕ×ℕ)}
    {targets : List NextTarget} {prune : PartialState (Fin n) → Bool}
    {S : Finset (Fin n)} {faces : List (RefinementFace n)} {tree : AssignmentTree n}
    (h : RefinementEvidence edges targets prune S faces tree) :
    ∀child∈[tree], RefinementEvidence edges targets prune S faces child := by
  intro child hc
  have : child=tree := List.mem_singleton.mp hc
  simpa only [this] using h
def decodedOverlapPattern (code : ℕ) : OverlapPattern :=
  if code=0 then none else
    let q := code-1
    some (⟨q/72%12,Nat.mod_lt _ (by decide)⟩,
      ⟨q/6%12,Nat.mod_lt _ (by decide)⟩,q/3%2==1,⟨q%3,Nat.mod_lt _ (by decide)⟩)
structure HybridStage (n : ℕ) where
  edges : List (ℕ×ℕ)
  targets : List NextTarget
  leaf : PartialState (Fin n) → List ℕ → Option (List ℕ)
  leaf_sound : ∀state input rest,leaf state input=some rest →
    LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets
  prune : PartialState (Fin n) → Bool
  bits : ℕ
  fold : Finset (Fin n) → (Fin 12 → Option (Fin n)) → List (Fin 12 → Fin n) → List ℕ → Option (List ℕ)
  fold_eq : ∀S m faces input,fold S m faces input=foldEnumeration leaf prune S m faces input
structure PatternContext (n : ℕ) where
  stage : HybridStage n
  support : Finset (Fin n)
  face : RefinementFace n
  faces : List (RefinementFace n)
  assignment : Fin 12 → Option (Fin n)
def PatternContext.tree {n : ℕ} (ctx : PatternContext n) (job : ℕ) : AssignmentTree n :=
  .node (mergeAssignment ctx.assignment
    (patternAssignment ctx.face.face (decodedOverlapPattern (job%1024)))) []
def PatternContext.check {n : ℕ} (ctx : PatternContext n) (jobs : List ℕ) : Bool :=
  jobs.all fun job => decide (ctx.stage.fold
    ctx.face.nextSupport (ctx.tree job).assignment (ctx.faces.map RefinementFace.face)
    (unpackJobIds (job/1024%64) ctx.stage.bits (job/65536))=some [])
theorem PatternContext.evidence {n : ℕ} {ctx : PatternContext n} {jobs : List ℕ}
    (checked : ctx.check jobs=true) :
    ∀tree∈jobs.map ctx.tree, RefinementEvidence ctx.stage.edges ctx.stage.targets
      ctx.stage.prune ctx.face.nextSupport ctx.faces tree := by
  intro tree ht
  obtain ⟨job,hjob,rfl⟩ := List.mem_map.mp ht
  exact refinementEvidence_of_foldEnumeration ctx.stage.edges ctx.stage.targets ctx.stage.leaf ctx.stage.leaf_sound
    ctx.stage.prune ctx.face.nextSupport ctx.faces (ctx.tree job)
    (unpackJobIds (job/1024%64) ctx.stage.bits (job/65536)) []
    (by simpa only [ctx.stage.fold_eq] using
      of_decide_eq_true ((List.all_eq_true.mp checked) job hjob))
def PatternContext.runTrees {n k : ℕ} (ctx : PatternContext n)
    (jobs : Fin k → List ℕ) : List (AssignmentTree n) :=
  (List.finRange k).flatMap (fun i => (jobs i).map ctx.tree)
theorem PatternContext.runEvidence {n k : ℕ} (ctx : PatternContext n)
    {jobs : Fin k → List ℕ} (checked : ∀i,ctx.check (jobs i)=true) :
    ∀tree∈ctx.runTrees jobs, RefinementEvidence ctx.stage.edges ctx.stage.targets
      ctx.stage.prune ctx.face.nextSupport ctx.faces tree := by
  intro tree ht
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  exact PatternContext.evidence (checked i) tree hi
theorem refinementEvidence_nil {n : ℕ} {edges : List (ℕ×ℕ)}
    {targets : List NextTarget} {prune : PartialState (Fin n) → Bool}
    {S : Finset (Fin n)} {faces : List (RefinementFace n)} :
    ∀tree∈([] : List (AssignmentTree n)), RefinementEvidence edges targets prune S faces tree := by
  intro tree h
  simp at h
def PatternContext.node {n : ℕ} (ctx : PatternContext n)
    (children : List (AssignmentTree n)) : AssignmentTree n := .node ctx.assignment children
def PatternContext.c {n : ℕ} (ctx : PatternContext n) (children : List (AssignmentTree n)) : Bool :=
  checkRefinementChildren ctx.stage.prune ctx.support ctx.assignment ctx.face
    (candidatePatterns ctx.face.face ctx.assignment) children
def PatternContext.E {n : ℕ} (ctx : PatternContext n) (tree : AssignmentTree n) : Prop :=
  RefinementEvidence ctx.stage.edges ctx.stage.targets ctx.stage.prune ctx.support
    (ctx.face::ctx.faces) tree
theorem PatternContext.step {n : ℕ} {ctx : PatternContext n} {children : List (AssignmentTree n)}
    (hnode : ctx.c children=true)
    (hchildren : ∀tree∈children, RefinementEvidence ctx.stage.edges ctx.stage.targets
      ctx.stage.prune ctx.face.nextSupport ctx.faces tree) : ctx.E (ctx.node children) :=
  refinementEvidence_node _ _ _ _ ctx.face ctx.faces (ctx.node children) hnode hchildren
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw0NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw0PooledIds : List ℕ := unpackIds 37 5 0x659483085845450d982421843000000038423a5e000000
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw0_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw0PooledWords raw0NextTargets rawPatch0.target.edges)
      (patchParityAnchor rawPatch0 rawPatch0_positive) raw0CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch0 rawPatch0_positive))
      (patchRootAssignment rawPatch0 rawPatch0_positive)
      (patchFaceFunctions rawPatch0 rawPatch0_positive) raw0PooledIds=some [] := by
  decide +kernel
theorem raw0_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch0.target.vertexCount rawPatch0.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw0NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch0 rawPatch0_positive
    raw0FastOracle raw0CompactLengthOracle
    raw0_fast_oracle_valid raw0_compact_length_summary
    raw0NextTargets raw0PooledWords raw0PooledIds raw0_pool_checked raw0_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw1NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw1PooledIds : List ℕ := unpackIds 37 5 0x751864085e31952c882022042e0000002c42415a000000
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw1_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw1PooledWords raw1NextTargets rawPatch1.target.edges)
      (patchParityAnchor rawPatch1 rawPatch1_positive) raw1CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch1 rawPatch1_positive))
      (patchRootAssignment rawPatch1 rawPatch1_positive)
      (patchFaceFunctions rawPatch1 rawPatch1_positive) raw1PooledIds=some [] := by
  decide +kernel
theorem raw1_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch1.target.vertexCount rawPatch1.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw1NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch1 rawPatch1_positive
    raw1FastOracle raw1CompactLengthOracle
    raw1_fast_oracle_valid raw1_compact_length_summary
    raw1NextTargets raw1PooledWords raw1PooledIds raw1_pool_checked raw1_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw2NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw2PooledIds : List ℕ := unpackIds 37 5 0x6514211cd6108c4c781a824930000000388710a2000000
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw2_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw2PooledWords raw2NextTargets rawPatch2.target.edges)
      (patchParityAnchor rawPatch2 rawPatch2_positive) raw2CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch2 rawPatch2_positive))
      (patchRootAssignment rawPatch2 rawPatch2_positive)
      (patchFaceFunctions rawPatch2 rawPatch2_positive) raw2PooledIds=some [] := by
  decide +kernel
theorem raw2_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch2.target.vertexCount rawPatch2.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw2NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch2 rawPatch2_positive
    raw2FastOracle raw2CompactLengthOracle
    raw2_fast_oracle_valid raw2_compact_length_summary
    raw2NextTargets raw2PooledWords raw2PooledIds raw2_pool_checked raw2_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw3NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw3PooledIds : List ℕ := unpackIds 37 5 0x6a142110e2108872681689a60e0000003147211e000000
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw3_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw3PooledWords raw3NextTargets rawPatch3.target.edges)
      (patchParityAnchor rawPatch3 rawPatch3_positive) raw3CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch3 rawPatch3_positive))
      (patchRootAssignment rawPatch3 rawPatch3_positive)
      (patchFaceFunctions rawPatch3 rawPatch3_positive) raw3PooledIds=some [] := by
  decide +kernel
theorem raw3_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch3.target.vertexCount rawPatch3.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw3NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch3 rawPatch3_positive
    raw3FastOracle raw3CompactLengthOracle
    raw3_fast_oracle_valid raw3_compact_length_summary
    raw3NextTargets raw3PooledWords raw3PooledIds raw3_pool_checked raw3_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw4NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw4PooledIds : List ℕ := unpackIds 10 4 0x1345270680
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw4_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw4PooledWords raw4NextTargets rawPatch4.target.edges)
      (patchParityAnchor rawPatch4 rawPatch4_positive) raw4CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch4 rawPatch4_positive))
      (patchRootAssignment rawPatch4 rawPatch4_positive)
      (patchFaceFunctions rawPatch4 rawPatch4_positive) raw4PooledIds=some [] := by
  decide +kernel
theorem raw4_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch4.target.vertexCount rawPatch4.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw4NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch4 rawPatch4_positive
    raw4FastOracle raw4CompactLengthOracle
    raw4_fast_oracle_valid raw4_compact_length_summary
    raw4NextTargets raw4PooledWords raw4PooledIds raw4_pool_checked raw4_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw5NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw5PooledIds : List ℕ := unpackIds 6 3 0x435a
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw5_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw5PooledWords raw5NextTargets rawPatch5.target.edges)
      (patchParityAnchor rawPatch5 rawPatch5_positive) raw5CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch5 rawPatch5_positive))
      (patchRootAssignment rawPatch5 rawPatch5_positive)
      (patchFaceFunctions rawPatch5 rawPatch5_positive) raw5PooledIds=some [] := by
  decide +kernel
theorem raw5_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch5.target.vertexCount rawPatch5.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw5NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch5 rawPatch5_positive
    raw5FastOracle raw5CompactLengthOracle
    raw5_fast_oracle_valid raw5_compact_length_summary
    raw5NextTargets raw5PooledWords raw5PooledIds raw5_pool_checked raw5_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw6NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw6PooledIds : List ℕ := unpackIds 10 4 0x1326045780
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw6_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw6PooledWords raw6NextTargets rawPatch6.target.edges)
      (patchParityAnchor rawPatch6 rawPatch6_positive) raw6CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch6 rawPatch6_positive))
      (patchRootAssignment rawPatch6 rawPatch6_positive)
      (patchFaceFunctions rawPatch6 rawPatch6_positive) raw6PooledIds=some [] := by
  decide +kernel
theorem raw6_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch6.target.vertexCount rawPatch6.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw6NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch6 rawPatch6_positive
    raw6FastOracle raw6CompactLengthOracle
    raw6_fast_oracle_valid raw6_compact_length_summary
    raw6NextTargets raw6PooledWords raw6PooledIds raw6_pool_checked raw6_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw7NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw7PooledIds : List ℕ := unpackIds 4 2 0xc9
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw7_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw7PooledWords raw7NextTargets rawPatch7.target.edges)
      (patchParityAnchor rawPatch7 rawPatch7_positive) raw7CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch7 rawPatch7_positive))
      (patchRootAssignment rawPatch7 rawPatch7_positive)
      (patchFaceFunctions rawPatch7 rawPatch7_positive) raw7PooledIds=some [] := by
  decide +kernel
theorem raw7_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch7.target.vertexCount rawPatch7.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw7NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch7 rawPatch7_positive
    raw7FastOracle raw7CompactLengthOracle
    raw7_fast_oracle_valid raw7_compact_length_summary
    raw7NextTargets raw7PooledWords raw7PooledIds raw7_pool_checked raw7_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw8NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw8PooledIds : List ℕ := unpackIds 149 6 0x22c616dc28a5d8145b49186ad004224d092051ba8724a596871e6248230401089402481473a806c03c02802805c06001401402c03801801802c0e800c0100340340100516003013540b2f00f00f02702301901a00700700b00e00800800b03500300400e0250040145800c04d5032d00
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw8_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw8PooledWords raw8NextTargets rawPatch8.target.edges)
      (patchParityAnchor rawPatch8 rawPatch8_positive) raw8CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch8 rawPatch8_positive))
      (patchRootAssignment rawPatch8 rawPatch8_positive)
      (patchFaceFunctions rawPatch8 rawPatch8_positive) raw8PooledIds=some [] := by
  decide +kernel
theorem raw8_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch8.target.vertexCount rawPatch8.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw8NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch8 rawPatch8_positive
    raw8FastOracle raw8CompactLengthOracle
    raw8_fast_oracle_valid raw8_compact_length_summary
    raw8NextTargets raw8PooledWords raw8PooledIds raw8_pool_checked raw8_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw9NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw9PooledIds : List ℕ := unpackIds 161 6 0x29be87d13d928a69b145b49186f2304224c093052dcf44f72bb1d7871e22482308c10893424c14b1d807c05803806402802806806c01401404008001801804008400c01003003001005580030145c0d7400e01600e01c02e02a01d01e00700702202000800801002100300400d00d0040156000c0517032cc0
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw9_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw9PooledWords raw9NextTargets rawPatch9.target.edges)
      (patchParityAnchor rawPatch9 rawPatch9_positive) raw9CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch9 rawPatch9_positive))
      (patchRootAssignment rawPatch9 rawPatch9_positive)
      (patchFaceFunctions rawPatch9 rawPatch9_positive) raw9PooledIds=some [] := by
  decide +kernel
theorem raw9_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch9.target.vertexCount rawPatch9.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw9NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch9 rawPatch9_positive
    raw9FastOracle raw9CompactLengthOracle
    raw9_fast_oracle_valid raw9_compact_length_summary
    raw9NextTargets raw9PooledWords raw9PooledIds raw9_pool_checked raw9_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw10NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw10PooledIds : List ℕ := unpackIds 149 6 0x23add75ca4aa8a9624d8041b89145b100c724e1da0d5bd46420a82461ad4031c94076835703c03c07003c0280900280980cc05d2c5360104b44514bdc420e3886c45b40000000000000000000000000000174b25190822d11862f610846721b116d40000000000000000000000000000
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw10_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw10PooledWords raw10NextTargets rawPatch10.target.edges)
      (patchParityAnchor rawPatch10 rawPatch10_positive) raw10CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch10 rawPatch10_positive))
      (patchRootAssignment rawPatch10 rawPatch10_positive)
      (patchFaceFunctions rawPatch10 rawPatch10_positive) raw10PooledIds=some [] := by
  decide +kernel
theorem raw10_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch10.target.vertexCount rawPatch10.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw10NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch10 rawPatch10_positive
    raw10FastOracle raw10CompactLengthOracle
    raw10_fast_oracle_valid raw10_compact_length_summary
    raw10NextTargets raw10PooledWords raw10PooledIds raw10_pool_checked raw10_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw11NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw11PooledIds : List ℕ := unpackIds 78 6 0x6d24c41212051693400482c13c03a45151867481c788d00120d04f00e8de49310424c1452560832cb0d10907d45461893071c95820cc703442420
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw11_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw11PooledWords raw11NextTargets rawPatch11.target.edges)
      (patchParityAnchor rawPatch11 rawPatch11_positive) raw11CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch11 rawPatch11_positive))
      (patchRootAssignment rawPatch11 rawPatch11_positive)
      (patchFaceFunctions rawPatch11 rawPatch11_positive) raw11PooledIds=some [] := by
  decide +kernel
theorem raw11_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch11.target.vertexCount rawPatch11.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw11NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch11 rawPatch11_positive
    raw11FastOracle raw11CompactLengthOracle
    raw11_fast_oracle_valid raw11_compact_length_summary
    raw11NextTargets raw11PooledWords raw11PooledIds raw11_pool_checked raw11_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw12NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw12PooledIds : List ℕ := unpackIds 78 6 0x71044411b20515ba800482813403244931865881c775e00120b04d00c7e9411104894145ad508328a0cf08e8d24c61965071e05420cb2c33c23a1
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw12_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw12PooledWords raw12NextTargets rawPatch12.target.edges)
      (patchParityAnchor rawPatch12 rawPatch12_positive) raw12CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch12 rawPatch12_positive))
      (patchRootAssignment rawPatch12 rawPatch12_positive)
      (patchFaceFunctions rawPatch12 rawPatch12_positive) raw12PooledIds=some [] := by
  decide +kernel
theorem raw12_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch12.target.vertexCount rawPatch12.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw12NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch12 rawPatch12_positive
    raw12FastOracle raw12CompactLengthOracle
    raw12_fast_oracle_valid raw12_compact_length_summary
    raw12NextTargets raw12PooledWords raw12PooledIds raw12_pool_checked raw12_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw13NextTargets : List NextTarget := [rawPatch14.target,rawPatch15.target,rawPatch16.target,rawPatch17.target,rawPatch18.target]
def raw13PooledIds : List ℕ := unpackIds 76 6 0x45210464814566100120a04e00d8935061972071cc3000482c138035e45210461514561608328a0d008f8135061975471cc5820cb2c34023df
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw13_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw13PooledWords raw13NextTargets rawPatch13.target.edges)
      (patchParityAnchor rawPatch13 rawPatch13_positive) raw13CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch13 rawPatch13_positive))
      (patchRootAssignment rawPatch13 rawPatch13_positive)
      (patchFaceFunctions rawPatch13 rawPatch13_positive) raw13PooledIds=some [] := by
  decide +kernel
theorem raw13_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch13.target.vertexCount rawPatch13.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw13NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch13 rawPatch13_positive
    raw13FastOracle raw13CompactLengthOracle
    raw13_fast_oracle_valid raw13_compact_length_summary
    raw13NextTargets raw13PooledWords raw13PooledIds raw13_pool_checked raw13_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
abbrev raw14EdgeValues : List (ℕ×ℕ) := rawPatch14.target.edges
theorem raw14_edge_values : rawPatch14.target.edges=raw14EdgeValues := rfl
def raw14ChunkTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw14ChunkPrune : PartialState (Fin 51) → Bool :=
  parityArcPrune (patchParityAnchor rawPatch14 rawPatch14_positive) raw14CompactLengthOracle
def raw14ChunkRoot : Fin 12 → Option (Fin 51) := patchRootAssignment rawPatch14 rawPatch14_positive
def raw14ChunkSupport0 : Finset (Fin 51) := {3,4,36}
def raw14ChunkSupport1 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,36}
def raw14ChunkSupport2 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,36}
def raw14ChunkSupport3 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,36}
def raw14ChunkSupport4 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,36,37,38,39,40,41,42,43}
def raw14ChunkSupport5 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43}
def raw14ChunkSupport6 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50}
def raw14ChunkFace0 : Fin 12 → Fin 51 := ![0,1,2,3,4,5,6,7,8,9,10,11]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_chunk_face0_eq :
    patchFaceFunction rawPatch14 rawPatch14_positive [0,1,2,3,4,5,6,7,8,9,10,11]=raw14ChunkFace0 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch14 rawPatch14_positive [0,1,2,3,4,5,6,7,8,9,10,11] i).val=(raw14ChunkFace0 i).val) i
def raw14ChunkRefFace0 : RefinementFace 51 :=
  ⟨{0,1,2,3,4,5,6,7,8,9,10,11},raw14ChunkSupport1,raw14ChunkFace0⟩
def raw14ChunkFace1 : Fin 12 → Fin 51 := ![0,1,2,12,13,14,15,16,17,18,19,20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_chunk_face1_eq :
    patchFaceFunction rawPatch14 rawPatch14_positive [0,1,2,12,13,14,15,16,17,18,19,20]=raw14ChunkFace1 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch14 rawPatch14_positive [0,1,2,12,13,14,15,16,17,18,19,20] i).val=(raw14ChunkFace1 i).val) i
def raw14ChunkRefFace1 : RefinementFace 51 :=
  ⟨{0,1,2,12,13,14,15,16,17,18,19,20},raw14ChunkSupport2,raw14ChunkFace1⟩
def raw14ChunkFace2 : Fin 12 → Fin 51 := ![0,1,21,22,23,24,25,26,27,28,29,11]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_chunk_face2_eq :
    patchFaceFunction rawPatch14 rawPatch14_positive [0,1,21,22,23,24,25,26,27,28,29,11]=raw14ChunkFace2 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch14 rawPatch14_positive [0,1,21,22,23,24,25,26,27,28,29,11] i).val=(raw14ChunkFace2 i).val) i
def raw14ChunkRefFace2 : RefinementFace 51 :=
  ⟨{0,1,11,21,22,23,24,25,26,27,28,29},raw14ChunkSupport3,raw14ChunkFace2⟩
def raw14ChunkFace3 : Fin 12 → Fin 51 := ![0,11,10,43,42,41,40,39,38,37,19,20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_chunk_face3_eq :
    patchFaceFunction rawPatch14 rawPatch14_positive [0,11,10,43,42,41,40,39,38,37,19,20]=raw14ChunkFace3 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch14 rawPatch14_positive [0,11,10,43,42,41,40,39,38,37,19,20] i).val=(raw14ChunkFace3 i).val) i
def raw14ChunkRefFace3 : RefinementFace 51 :=
  ⟨{0,10,11,19,20,37,38,39,40,41,42,43},raw14ChunkSupport4,raw14ChunkFace3⟩
def raw14ChunkFace4 : Fin 12 → Fin 51 := ![1,2,3,36,35,34,33,32,31,30,22,21]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_chunk_face4_eq :
    patchFaceFunction rawPatch14 rawPatch14_positive [1,2,3,36,35,34,33,32,31,30,22,21]=raw14ChunkFace4 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch14 rawPatch14_positive [1,2,3,36,35,34,33,32,31,30,22,21] i).val=(raw14ChunkFace4 i).val) i
def raw14ChunkRefFace4 : RefinementFace 51 :=
  ⟨{1,2,3,21,22,30,31,32,33,34,35,36},raw14ChunkSupport5,raw14ChunkFace4⟩
def raw14ChunkFace5 : Fin 12 → Fin 51 := ![2,3,4,50,49,48,47,46,45,44,13,12]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_chunk_face5_eq :
    patchFaceFunction rawPatch14 rawPatch14_positive [2,3,4,50,49,48,47,46,45,44,13,12]=raw14ChunkFace5 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch14 rawPatch14_positive [2,3,4,50,49,48,47,46,45,44,13,12] i).val=(raw14ChunkFace5 i).val) i
def raw14ChunkRefFace5 : RefinementFace 51 :=
  ⟨{2,3,4,12,13,44,45,46,47,48,49,50},raw14ChunkSupport6,raw14ChunkFace5⟩
def raw14ChunkPlan6 : List (RefinementFace 51) := []
def raw14ChunkPlan5 : List (RefinementFace 51) := raw14ChunkRefFace5::raw14ChunkPlan6
def raw14ChunkPlan4 : List (RefinementFace 51) := raw14ChunkRefFace4::raw14ChunkPlan5
def raw14ChunkPlan3 : List (RefinementFace 51) := raw14ChunkRefFace3::raw14ChunkPlan4
def raw14ChunkPlan2 : List (RefinementFace 51) := raw14ChunkRefFace2::raw14ChunkPlan3
def raw14ChunkPlan1 : List (RefinementFace 51) := raw14ChunkRefFace1::raw14ChunkPlan2
def raw14ChunkPlan0 : List (RefinementFace 51) := raw14ChunkRefFace0::raw14ChunkPlan1
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_chunk_root_support :
    raw14ChunkSupport0=assignmentSupport raw14ChunkRoot := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_chunk_plan_valid : SupportPlanValid raw14ChunkSupport0 raw14ChunkPlan0 := by
  decide +kernel
theorem raw14_chunk_plan_faces :
    raw14ChunkPlan0.map RefinementFace.face=patchFaceFunctions rawPatch14 rawPatch14_positive := by
  change [raw14ChunkFace0,raw14ChunkFace1,raw14ChunkFace2,raw14ChunkFace3,raw14ChunkFace4,raw14ChunkFace5] = [patchFaceFunction rawPatch14 rawPatch14_positive [0,1,2,3,4,5,6,7,8,9,10,11],patchFaceFunction rawPatch14 rawPatch14_positive [0,1,2,12,13,14,15,16,17,18,19,20],patchFaceFunction rawPatch14 rawPatch14_positive [0,1,21,22,23,24,25,26,27,28,29,11],patchFaceFunction rawPatch14 rawPatch14_positive [0,11,10,43,42,41,40,39,38,37,19,20],patchFaceFunction rawPatch14 rawPatch14_positive [1,2,3,36,35,34,33,32,31,30,22,21],patchFaceFunction rawPatch14 rawPatch14_positive [2,3,4,50,49,48,47,46,45,44,13,12]]
  simp only [raw14_chunk_face0_eq,raw14_chunk_face1_eq,raw14_chunk_face2_eq,raw14_chunk_face3_eq,raw14_chunk_face4_eq,raw14_chunk_face5_eq]
  rfl
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw14Word24Stage : HybridStage 51 := ⟨raw14EdgeValues,raw14ChunkTargets,cachedFoldLeaf (n:=51) raw14PooledWords raw14ChunkTargets raw14EdgeValues,(fun _ _ _ h => cachedFoldLeaf_sound raw14_pool_checked h),raw14ChunkPrune,8,(foldParityCandidates (cachedFoldLeaf raw14PooledWords raw14ChunkTargets raw14EdgeValues) (patchParityAnchor rawPatch14 rawPatch14_positive) raw14CompactLengthOracle),(foldParityCandidates_eq (cachedFoldLeaf raw14PooledWords raw14ChunkTargets raw14EdgeValues) (patchParityAnchor rawPatch14 rawPatch14_positive) raw14CompactLengthOracle)⟩
def raw14Word24Context0 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport0,raw14ChunkRefFace0,raw14ChunkPlan1,packedAssignment 0xfffffffffffffe40c4⟩
def raw14Word24Context1 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport1,raw14ChunkRefFace1,raw14ChunkPlan2,packedAssignment 0xfffffffffffffe40c4⟩
def raw14Word24Context2 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport2,raw14ChunkRefFace2,raw14ChunkPlan3,packedAssignment 0xfffffffffffffe40c4⟩
def raw14Word24Context3 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport3,raw14ChunkRefFace3,raw14ChunkPlan4,packedAssignment 0xfffffffffffffe40c4⟩
def raw14Word24Context1050 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport1,raw14ChunkRefFace1,raw14ChunkPlan2,packedAssignment 0x17fffffffffffe40c4⟩
def raw14Word24Context1051 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport2,raw14ChunkRefFace2,raw14ChunkPlan3,packedAssignment 0x17fffffffffffe40c4⟩
def raw14Word24Context1052 : PatternContext 51 := ⟨raw14Word24Stage,raw14ChunkSupport3,raw14ChunkRefFace3,raw14ChunkPlan4,packedAssignment 0x17fffffffffffe40c4⟩
def raw14RunJobs0 : Fin 1 → List ℕ := ![[0x9fb00a34]]
def raw14RunJobs1 : Fin 1 → List ℕ := ![[0x2d00a20011e1,0x78007c002d00b80021e4,0x6a006a003c003c002223,0x7e003c001232]]
def raw14RunJobs2 : Fin 12 → List ℕ := ![[0x91009800121200a5a7002993,0x120082001194],[0x5c005c005d005d005b005b006600660069006900670067006800680071007100700070005e73005e7300a996],[0x1a001a001b001b00200020001f001f000c000c005197],[0x92009900720072008400840031d5,0x6e006e004200420021d6],[0x1a001a001b001b00200020001f001f000c000c000c000c0061d8],[0x1300820011e1,0x94009b001300400021e4,0x93009a001300400021e5],[0x1000110021002100210021006c006c006b006b00100011006217],[0x1d001d001d001d006200620061006100100011005218],[0x6f006f00420085002223,0x95009c006d006d00830083003226,0x3a003d001232],[0x3a003d001233],[0x9000900090009001e001e0077007b00090009001e001e006400640076007a006300630079007d00a265],[0x65006500a800a9002274]]
def raw14RunJobs3 : Fin 9 → List ℕ := ![[0xb700b4b600b1b3002000,0x5f74005f74001945,0x272b00273f001946],[0x6075006075001948,0x282b00283f001949,0x1c22001c22001987,0xd000d001188],[0x283900284300198a,0x39004300118b,0x272c0027ab001993,0x2c00a3001194],[0x1c22001c22001996,0xe000e001197,0xe000e0011c9,0x3300360011ca,0x3300360011cc],[0xd000d0011d5,0xa000a0011d6,0xe000e0011d8,0xb000b0011d9,0x2300250011e1,0xd000d0011e4],[0x2300250011e5,0xb000b00120b,0xa000ae00120c,0x240026001217,0x240026001218,0xb000b00121a],[0xa000a001223,0x340037001226,0x340037001227,0xa000a001232,0x7f003b001233,0xac00ad001259],[0x2e002e00125a,0x3200350038001a65,0x3200350038001a68,0x3b003b001274,0x2e002e001275],[0x900097009e001aa7,0x8f0096009d001ab6]]
def raw14RunJobs4 : Fin 1 → List ℕ := ![[0x2daf09e1,0x787c2da411e4,0x4f4f41411223,0x7e410a32]]
def raw14RunJobs5 : Fin 5 → List ℕ := ![[0x12a60993,0x12810994,0x4d4d4e4e5656555558582996,0x171706061197,0x5757868611d5],[0x5353444411d6,0x17170606060619d8,0x138109e1,0x134009e4,0x2a2a09e5],[0x181818185151505010112a17,0x151515154949484810112a18,0x545444851223],[0x52522a2a1226,0x3a3d0a32,0x29290a33],[0x40404041616777b040416164b4b767a4a4a797d5265,0x4c4c29291274]]
def raw14RunJobs6 : Fin 3 → List ℕ := ![[0xa1b5b20c00,0x59590945,0x2b800946,0x5a5a0948,0x2b3f0949,0x19190987,0x7070988,0x3943098a,0x2c800993,0x2caa0994,0x19190996],[0x8080997,0x80809c9,0x333609ca,0x70709d5,0x50509d6,0x80809d8,0x232509e1,0x70709e4,0x232509e5,0x24260a17,0x24260a18,0x5050a23],[0x34370a26,0x5050a32,0x7f3e0a33,0x3235380e65,0x3e3e0a74]]
def raw14ChunkNode1052 : AssignmentTree 51 := raw14Word24Context1052.node (raw14Word24Context1052.runTrees raw14RunJobs6)
def raw14ChunkNode1051 : AssignmentTree 51 := raw14Word24Context1051.node ([raw14ChunkNode1052]++(raw14Word24Context1051.runTrees raw14RunJobs5))
def raw14ChunkNode1050 : AssignmentTree 51 := raw14Word24Context1050.node ([raw14ChunkNode1051]++(raw14Word24Context1050.runTrees raw14RunJobs4))
def raw14ChunkNode3 : AssignmentTree 51 := raw14Word24Context3.node (raw14Word24Context3.runTrees raw14RunJobs3)
def raw14ChunkNode2 : AssignmentTree 51 := raw14Word24Context2.node ([raw14ChunkNode3]++(raw14Word24Context2.runTrees raw14RunJobs2))
def raw14ChunkNode1 : AssignmentTree 51 := raw14Word24Context1.node ([raw14ChunkNode2]++(raw14Word24Context1.runTrees raw14RunJobs1))
def raw14ChunkNode0 : AssignmentTree 51 := raw14Word24Context0.node ([raw14ChunkNode1]++([raw14ChunkNode1050]++(raw14Word24Context0.runTrees raw14RunJobs0)))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_chunk_root_eq : raw14ChunkNode0.assignment=raw14ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_chunk_children_0 : raw14Word24Context0.c raw14ChunkNode0.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_chunk_children_1 : raw14Word24Context1.c raw14ChunkNode1.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_chunk_children_2 : raw14Word24Context2.c raw14ChunkNode2.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_chunk_children_3 : raw14Word24Context3.c raw14ChunkNode3.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_chunk_children_1050 : raw14Word24Context1050.c raw14ChunkNode1050.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_chunk_children_1051 : raw14Word24Context1051.c raw14ChunkNode1051.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_chunk_children_1052 : raw14Word24Context1052.c raw14ChunkNode1052.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_run_checked_0 : ∀i : Fin 1,raw14Word24Context0.check (raw14RunJobs0 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_run_checked_1 : ∀i : Fin 1,raw14Word24Context1.check (raw14RunJobs1 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_run_checked_2 : ∀i : Fin 12,raw14Word24Context2.check (raw14RunJobs2 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_run_checked_3 : ∀i : Fin 9,raw14Word24Context3.check (raw14RunJobs3 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_run_checked_4 : ∀i : Fin 1,raw14Word24Context1050.check (raw14RunJobs4 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_run_checked_5 : ∀i : Fin 5,raw14Word24Context1051.check (raw14RunJobs5 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw14_run_checked_6 : ∀i : Fin 3,raw14Word24Context1052.check (raw14RunJobs6 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw14_chunk_evidence_1052 : raw14Word24Context1052.E raw14ChunkNode1052 :=
  PatternContext.step (ctx:=raw14Word24Context1052) raw14_chunk_children_1052 (raw14Word24Context1052.runEvidence raw14_run_checked_6)
theorem raw14_chunk_evidence_1051 : raw14Word24Context1051.E raw14ChunkNode1051 :=
  PatternContext.step (ctx:=raw14Word24Context1051) raw14_chunk_children_1051 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1052) (raw14Word24Context1051.runEvidence raw14_run_checked_5))
theorem raw14_chunk_evidence_1050 : raw14Word24Context1050.E raw14ChunkNode1050 :=
  PatternContext.step (ctx:=raw14Word24Context1050) raw14_chunk_children_1050 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1051) (raw14Word24Context1050.runEvidence raw14_run_checked_4))
theorem raw14_chunk_evidence_3 : raw14Word24Context3.E raw14ChunkNode3 :=
  PatternContext.step (ctx:=raw14Word24Context3) raw14_chunk_children_3 (raw14Word24Context3.runEvidence raw14_run_checked_3)
theorem raw14_chunk_evidence_2 : raw14Word24Context2.E raw14ChunkNode2 :=
  PatternContext.step (ctx:=raw14Word24Context2) raw14_chunk_children_2 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_3) (raw14Word24Context2.runEvidence raw14_run_checked_2))
theorem raw14_chunk_evidence_1 : raw14Word24Context1.E raw14ChunkNode1 :=
  PatternContext.step (ctx:=raw14Word24Context1) raw14_chunk_children_1 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_2) (raw14Word24Context1.runEvidence raw14_run_checked_1))
theorem raw14_chunk_evidence_0 : raw14Word24Context0.E raw14ChunkNode0 :=
  PatternContext.step (ctx:=raw14Word24Context0) raw14_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw14_chunk_evidence_1050) (raw14Word24Context0.runEvidence raw14_run_checked_0)))
theorem raw14_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch14.target.vertexCount rawPatch14.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw14ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw14EdgeValues raw14ChunkTargets raw14ChunkPrune raw14ChunkSupport0 raw14ChunkPlan0 raw14ChunkNode0 := raw14_chunk_evidence_0
  rw [←raw14_edge_values] at hcert
  exact rawPatch_transition_of_parityArcEvidence avoid cover rawPatch14 rawPatch14_positive
    raw14FastOracle raw14CompactLengthOracle
    raw14_fast_oracle_valid raw14_compact_length_summary
    raw14ChunkTargets raw14ChunkSupport0 raw14ChunkPlan0 raw14ChunkNode0
    raw14_chunk_root_support raw14_chunk_root_eq raw14_chunk_plan_valid raw14_chunk_plan_faces hcert f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw14NextTargets : List NextTarget := raw14ChunkTargets
theorem raw14_transition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch14.target.vertexCount rawPatch14.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw14NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  raw14_chunked_transition avoid cover f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw15NextTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw15PooledIds : List ℕ := unpackIds 410 8 0x1818188230304646466c6e701213303012131b7331319590454545282b2e474747282b2e31311a5c01011a602323979c5c5c2323676701013472191900000000348a505458853737373701014f5357010101292c2f292c2f3838050577770606010105053838060605051b5d060607072a2d2a2d5256050507070606595e07070e0e12135e5e0f0f5d5d0e0e515507070f0f0f0f325f328b4848338c49490e0e338f4939483988989600000000181818825a5a4b4b4b6c6e7012131b5a12131b1e74741e1e4a4a4a282b2e4c4c4c282b2e1a601a6002021a3625252424262627271e1e75752525242426262727696968686a6a6b6b020234368383191919190000000034728635358735355054585054581d1d1d1c1c1c6d6f716d6f711c1c02024f53574f5357020202030303292c2f292c2f1d1d03033a3a0808363603030909020208085b5b3a3a09090303845b08081b7309090a0a2a2d2a2d5256525608080a0a5989090959910a0a101012138d8e111176761010515551550a0a11111111325f325f4d4d33784e4e101033784e394d39929394
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw15_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw15PooledWords raw15NextTargets rawPatch15.target.edges)
      (patchParityAnchor rawPatch15 rawPatch15_positive) raw15CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch15 rawPatch15_positive))
      (patchRootAssignment rawPatch15 rawPatch15_positive)
      (patchFaceFunctions rawPatch15 rawPatch15_positive) raw15PooledIds=some [] := by
  decide +kernel
theorem raw15_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch15.target.vertexCount rawPatch15.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw15NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch15 rawPatch15_positive
    raw15FastOracle raw15CompactLengthOracle
    raw15_fast_oracle_valid raw15_compact_length_summary
    raw15NextTargets raw15PooledWords raw15PooledIds raw15_pool_checked raw15_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw16NextTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw16PooledIds : List ℕ := unpackIds 410 8 0x51037d0003513a7d7e000000000000000404040404049795040400000000061c071e9bae4d4d2727051b052e04041b4d052c052e26037c2c2603038c2727666680828483818586492d2d0545051818330b2e3c050b33430b1c09090909410b281a1a0606064b116b473e281111131313010101019d4a2d2d0546051919330b2e3d050b33430b1e0a0a0a0a420b28434b0707074b116b473f28111132326990574794573169319c01895656888a03033a8e51033a3a7e8f01645454636501645555636534346d6d061c071e061c071e34346e6e2a5b5b2b2a5c5c2b021b02301b6c1b6c022c02307f262603032c7f26ad037c8d2a59592b2a5a5a2b535e5e67535f5f67878b52521f1d5d5d6868023b3b3b982f2f49491f1d60601d024545021818181f40350c303c3c020c4c354462620c1c0909090941410c291a1a1a06060692126f483e3e29121213131301010101992f2f4a4a1f1d61611d024646021919191f40350c303d3d020c4c3544404c0c1e0a0a0a0a42420c2991449607070793126f483f3f29121232326a7058487058316a319a
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw16_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw16PooledWords raw16NextTargets rawPatch16.target.edges)
      (patchParityAnchor rawPatch16 rawPatch16_positive) raw16CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch16 rawPatch16_positive))
      (patchRootAssignment rawPatch16 rawPatch16_positive)
      (patchFaceFunctions rawPatch16 rawPatch16_positive) raw16PooledIds=some [] := by
  decide +kernel
theorem raw16_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch16.target.vertexCount rawPatch16.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw16NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch16 rawPatch16_positive
    raw16FastOracle raw16CompactLengthOracle
    raw16_fast_oracle_valid raw16_compact_length_summary
    raw16NextTargets raw16PooledWords raw16PooledIds raw16_pool_checked raw16_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw17NextTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw17PooledIds : List ℕ := unpackIds 307 7 0x44891b48912e5cba348943c822443c8139a8d1a952b56ad3a7d0af5ebce9f428d1927204092786cda952e5c9b3712201029660000973810204081060e8d10204183060c9ba0810f203c801830810204162c7901831d3a162e1fd081060c183123b49a1830870d8b1162dbeb629d827cdb398000000112246d3870cd9b38d2250f204dc0f204cace9c54ab264c8e9f42d1a343a7d0927849e02044931c3854acf9e70e458a081254d66c80000002599730642850a14280815bbf8c102051e4cb8f265a850142a64c1830204142a850183050a4e6860c1c39e407905ec4142870e18365dc1c38d1a3c86dd438750a0346ddc21c38e1c387247691db56adf8366c346b7d2d93b54fbf8f2
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw17_packed_checked :
    foldParityCandidates (cachedFoldLeaf raw17PooledWords raw17NextTargets rawPatch17.target.edges)
      (patchParityAnchor rawPatch17 rawPatch17_positive) raw17CompactLengthOracle
      (assignmentSupport (patchRootAssignment rawPatch17 rawPatch17_positive))
      (patchRootAssignment rawPatch17 rawPatch17_positive)
      (patchFaceFunctions rawPatch17 rawPatch17_positive) raw17PooledIds=some [] := by
  decide +kernel
theorem raw17_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch17.target.vertexCount rawPatch17.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,raw17NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_parityCached avoid cover rawPatch17 rawPatch17_positive
    raw17FastOracle raw17CompactLengthOracle
    raw17_fast_oracle_valid raw17_compact_length_summary
    raw17NextTargets raw17PooledWords raw17PooledIds raw17_pool_checked raw17_packed_checked f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
abbrev raw18EdgeValues : List (ℕ×ℕ) := rawPatch18.target.edges
theorem raw18_edge_values : rawPatch18.target.edges=raw18EdgeValues := rfl
def raw18ChunkTargets : List NextTarget := [rawPatch19.target,rawPatch20.target,rawPatch21.target]
def raw18ChunkPrune : PartialState (Fin 44) → Bool :=
  parityArcPrune (patchParityAnchor rawPatch18 rawPatch18_positive) raw18CompactLengthOracle
def raw18ChunkRoot : Fin 12 → Option (Fin 44) := patchRootAssignment rawPatch18 rawPatch18_positive
def raw18ChunkSupport0 : Finset (Fin 44) := {21,22,26}
def raw18ChunkSupport1 : Finset (Fin 44) := {0,1,2,3,4,5,6,7,8,9,10,11,21,22,26}
def raw18ChunkSupport2 : Finset (Fin 44) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,26}
def raw18ChunkSupport3 : Finset (Fin 44) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26}
def raw18ChunkSupport4 : Finset (Fin 44) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29}
def raw18ChunkSupport5 : Finset (Fin 44) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36}
def raw18ChunkSupport6 : Finset (Fin 44) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36}
def raw18ChunkSupport7 : Finset (Fin 44) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36}
def raw18ChunkSupport8 : Finset (Fin 44) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43}
def raw18ChunkFace0 : Fin 12 → Fin 44 := ![0,1,2,3,4,5,6,7,8,9,10,11]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_face0_eq :
    patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,3,4,5,6,7,8,9,10,11]=raw18ChunkFace0 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,3,4,5,6,7,8,9,10,11] i).val=(raw18ChunkFace0 i).val) i
def raw18ChunkRefFace0 : RefinementFace 44 :=
  ⟨{0,1,2,3,4,5,6,7,8,9,10,11},raw18ChunkSupport1,raw18ChunkFace0⟩
def raw18ChunkFace1 : Fin 12 → Fin 44 := ![0,1,2,12,13,14,15,16,17,18,19,20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_face1_eq :
    patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,12,13,14,15,16,17,18,19,20]=raw18ChunkFace1 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,12,13,14,15,16,17,18,19,20] i).val=(raw18ChunkFace1 i).val) i
def raw18ChunkRefFace1 : RefinementFace 44 :=
  ⟨{0,1,2,12,13,14,15,16,17,18,19,20},raw18ChunkSupport2,raw18ChunkFace1⟩
def raw18ChunkFace2 : Fin 12 → Fin 44 := ![0,1,21,22,23,24,25,7,8,9,10,11]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_face2_eq :
    patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,22,23,24,25,7,8,9,10,11]=raw18ChunkFace2 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,22,23,24,25,7,8,9,10,11] i).val=(raw18ChunkFace2 i).val) i
def raw18ChunkRefFace2 : RefinementFace 44 :=
  ⟨{0,1,7,8,9,10,11,21,22,23,24,25},raw18ChunkSupport3,raw18ChunkFace2⟩
def raw18ChunkFace3 : Fin 12 → Fin 44 := ![0,1,21,26,27,28,29,16,17,18,19,20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_face3_eq :
    patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,26,27,28,29,16,17,18,19,20]=raw18ChunkFace3 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,26,27,28,29,16,17,18,19,20] i).val=(raw18ChunkFace3 i).val) i
def raw18ChunkRefFace3 : RefinementFace 44 :=
  ⟨{0,1,16,17,18,19,20,21,26,27,28,29},raw18ChunkSupport4,raw18ChunkFace3⟩
def raw18ChunkFace4 : Fin 12 → Fin 44 := ![0,11,10,36,35,34,33,32,31,30,19,20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_face4_eq :
    patchFaceFunction rawPatch18 rawPatch18_positive [0,11,10,36,35,34,33,32,31,30,19,20]=raw18ChunkFace4 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [0,11,10,36,35,34,33,32,31,30,19,20] i).val=(raw18ChunkFace4 i).val) i
def raw18ChunkRefFace4 : RefinementFace 44 :=
  ⟨{0,10,11,19,20,30,31,32,33,34,35,36},raw18ChunkSupport5,raw18ChunkFace4⟩
def raw18ChunkFace5 : Fin 12 → Fin 44 := ![1,2,3,4,5,6,7,25,24,23,22,21]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_face5_eq :
    patchFaceFunction rawPatch18 rawPatch18_positive [1,2,3,4,5,6,7,25,24,23,22,21]=raw18ChunkFace5 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [1,2,3,4,5,6,7,25,24,23,22,21] i).val=(raw18ChunkFace5 i).val) i
def raw18ChunkRefFace5 : RefinementFace 44 :=
  ⟨{1,2,3,4,5,6,7,21,22,23,24,25},raw18ChunkSupport6,raw18ChunkFace5⟩
def raw18ChunkFace6 : Fin 12 → Fin 44 := ![1,2,12,13,14,15,16,29,28,27,26,21]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_face6_eq :
    patchFaceFunction rawPatch18 rawPatch18_positive [1,2,12,13,14,15,16,29,28,27,26,21]=raw18ChunkFace6 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [1,2,12,13,14,15,16,29,28,27,26,21] i).val=(raw18ChunkFace6 i).val) i
def raw18ChunkRefFace6 : RefinementFace 44 :=
  ⟨{1,2,12,13,14,15,16,21,26,27,28,29},raw18ChunkSupport7,raw18ChunkFace6⟩
def raw18ChunkFace7 : Fin 12 → Fin 44 := ![2,3,4,43,42,41,40,39,38,37,13,12]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_face7_eq :
    patchFaceFunction rawPatch18 rawPatch18_positive [2,3,4,43,42,41,40,39,38,37,13,12]=raw18ChunkFace7 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch18 rawPatch18_positive [2,3,4,43,42,41,40,39,38,37,13,12] i).val=(raw18ChunkFace7 i).val) i
def raw18ChunkRefFace7 : RefinementFace 44 :=
  ⟨{2,3,4,12,13,37,38,39,40,41,42,43},raw18ChunkSupport8,raw18ChunkFace7⟩
def raw18ChunkPlan8 : List (RefinementFace 44) := []
def raw18ChunkPlan7 : List (RefinementFace 44) := raw18ChunkRefFace7::raw18ChunkPlan8
def raw18ChunkPlan6 : List (RefinementFace 44) := raw18ChunkRefFace6::raw18ChunkPlan7
def raw18ChunkPlan5 : List (RefinementFace 44) := raw18ChunkRefFace5::raw18ChunkPlan6
def raw18ChunkPlan4 : List (RefinementFace 44) := raw18ChunkRefFace4::raw18ChunkPlan5
def raw18ChunkPlan3 : List (RefinementFace 44) := raw18ChunkRefFace3::raw18ChunkPlan4
def raw18ChunkPlan2 : List (RefinementFace 44) := raw18ChunkRefFace2::raw18ChunkPlan3
def raw18ChunkPlan1 : List (RefinementFace 44) := raw18ChunkRefFace1::raw18ChunkPlan2
def raw18ChunkPlan0 : List (RefinementFace 44) := raw18ChunkRefFace0::raw18ChunkPlan1
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_root_support :
    raw18ChunkSupport0=assignmentSupport raw18ChunkRoot := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_plan_valid : SupportPlanValid raw18ChunkSupport0 raw18ChunkPlan0 := by
  decide +kernel
theorem raw18_chunk_plan_faces :
    raw18ChunkPlan0.map RefinementFace.face=patchFaceFunctions rawPatch18 rawPatch18_positive := by
  change [raw18ChunkFace0,raw18ChunkFace1,raw18ChunkFace2,raw18ChunkFace3,raw18ChunkFace4,raw18ChunkFace5,raw18ChunkFace6,raw18ChunkFace7] = [patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,3,4,5,6,7,8,9,10,11],patchFaceFunction rawPatch18 rawPatch18_positive [0,1,2,12,13,14,15,16,17,18,19,20],patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,22,23,24,25,7,8,9,10,11],patchFaceFunction rawPatch18 rawPatch18_positive [0,1,21,26,27,28,29,16,17,18,19,20],patchFaceFunction rawPatch18 rawPatch18_positive [0,11,10,36,35,34,33,32,31,30,19,20],patchFaceFunction rawPatch18 rawPatch18_positive [1,2,3,4,5,6,7,25,24,23,22,21],patchFaceFunction rawPatch18 rawPatch18_positive [1,2,12,13,14,15,16,29,28,27,26,21],patchFaceFunction rawPatch18 rawPatch18_positive [2,3,4,43,42,41,40,39,38,37,13,12]]
  simp only [raw18_chunk_face0_eq,raw18_chunk_face1_eq,raw18_chunk_face2_eq,raw18_chunk_face3_eq,raw18_chunk_face4_eq,raw18_chunk_face5_eq,raw18_chunk_face6_eq,raw18_chunk_face7_eq]
  rfl
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw18Word24Stage : HybridStage 44 := ⟨raw18EdgeValues,raw18ChunkTargets,cachedFoldLeaf (n:=44) raw18PooledWords raw18ChunkTargets raw18EdgeValues,(fun _ _ _ h => cachedFoldLeaf_sound raw18_pool_checked h),raw18ChunkPrune,7,(foldParityCandidates (cachedFoldLeaf raw18PooledWords raw18ChunkTargets raw18EdgeValues) (patchParityAnchor rawPatch18 rawPatch18_positive) raw18CompactLengthOracle),(foldParityCandidates_eq (cachedFoldLeaf raw18PooledWords raw18ChunkTargets raw18EdgeValues) (patchParityAnchor rawPatch18 rawPatch18_positive) raw18CompactLengthOracle)⟩
def raw18Word24Context0 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport0,raw18ChunkRefFace0,raw18ChunkPlan1,packedAssignment 0xfffffffffffffda556⟩
def raw18Word24Context1 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport1,raw18ChunkRefFace1,raw18ChunkPlan2,packedAssignment 0xfffffffffffffda556⟩
def raw18Word24Context2 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport2,raw18ChunkRefFace2,raw18ChunkPlan3,packedAssignment 0xfffffffffffffda556⟩
def raw18Word24Context3 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport3,raw18ChunkRefFace3,raw18ChunkPlan4,packedAssignment 0xfffffffffffffda556⟩
def raw18Word24Context4 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0xfffffffffffffda556⟩
def raw18Word24Context191 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0xffffffffffff6da556⟩
def raw18Word24Context378 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport3,raw18ChunkRefFace3,raw18ChunkPlan4,packedAssignment 0x5ffffffffffffda556⟩
def raw18Word24Context379 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0x5ffffffffffffda556⟩
def raw18Word24Context566 : PatternContext 44 := ⟨raw18Word24Stage,raw18ChunkSupport4,raw18ChunkRefFace4,raw18ChunkPlan5,packedAssignment 0x5fffffffffff6da556⟩
def raw18RunJobs0 : Fin 1 → List ℕ := ![[0x21d,0x22c]]
def raw18RunJobs1 : Fin 1 → List ℕ := ![[0x1db,0x1de]]
def raw18RunJobs2 : Fin 5 → List ℕ := ![[0x10222245263a64cda42450c18288c921514c00],[0xe20142820428539258d,0x1c01a0d8e,0xf2218303062c5ba2590,0x2009b0d91],[0x104b20dcf,0x3105d0,0x2009b0dd2,0x1c01a0ddb,0x104b20dde,0x3405df,0x441f0e11,0x441f0e12,0x242310e1d],[0x2424a0e20,0x39e0e2c,0x39e0e2d,0x30c2c18b22187be265f],[0x20a2810a201473d266e]]
def raw18RunJobs3 : Fin 5 → List ℕ := ![[0xfe1a143323a54ad642450bd7a88c921524c00],[0xe20142820428539258d,0x1c01a0d8e,0xf2218303062c5ba2590,0x2009b0d91],[0x104ae0dcf,0x2e05d0,0x2009b0dd2,0x1c01a0ddb,0x104b20dde,0x3405df,0x441d0e11,0x441d0e12,0x242310e1d],[0x242340e20,0x39c0e2c,0x39c0e2d,0x30c2c18b22187bc265f],[0x20a2810a201473b266e]]
def raw18RunJobs4 : Fin 5 → List ℕ := ![[0x10222245254a64cd9b234ea58278a8e0d04c00],[0xe20142820428537258d,0x1c0180d8e,0xf2218303062c5b82590,0x200990d91],[0x104cf0dcf,0x2005d0,0x200990dd2,0x1c0180ddb,0x104cb0dde,0x3305df,0x441f0e11,0x441f0e12,0x242200e1d],[0x2424a0e20,0x39e0e2c,0x39e0e2d,0x30c2c18b22187be265f],[0x20a2810a201473d266e]]
def raw18RunJobs5 : Fin 5 → List ℕ := ![[0xfe1a143314a54ad5aa34ea57a78a8e0d34c00],[0xe20142820428537258d,0x1c0180d8e,0xf2218303062c5b82590,0x200990d91],[0x104ae0dcf,0x2005d0,0x200990dd2,0x1c0180ddb,0x104cb0dde,0x3305df,0x441d0e11,0x441d0e12,0x242200e1d],[0x242330e20,0x39c0e2c,0x39c0e2d,0x30c2c18b22187bc265f],[0x20a2810a201473b266e]]
def raw18ChunkNode566 : AssignmentTree 44 := raw18Word24Context566.node (raw18Word24Context566.runTrees raw18RunJobs5)
def raw18ChunkNode379 : AssignmentTree 44 := raw18Word24Context379.node (raw18Word24Context379.runTrees raw18RunJobs4)
def raw18ChunkNode378 : AssignmentTree 44 := raw18Word24Context378.node ([raw18ChunkNode379]++[raw18ChunkNode566])
def raw18ChunkNode191 : AssignmentTree 44 := raw18Word24Context191.node (raw18Word24Context191.runTrees raw18RunJobs3)
def raw18ChunkNode4 : AssignmentTree 44 := raw18Word24Context4.node (raw18Word24Context4.runTrees raw18RunJobs2)
def raw18ChunkNode3 : AssignmentTree 44 := raw18Word24Context3.node ([raw18ChunkNode4]++[raw18ChunkNode191])
def raw18ChunkNode2 : AssignmentTree 44 := raw18Word24Context2.node ([raw18ChunkNode3]++[raw18ChunkNode378])
def raw18ChunkNode1 : AssignmentTree 44 := raw18Word24Context1.node ([raw18ChunkNode2]++(raw18Word24Context1.runTrees raw18RunJobs1))
def raw18ChunkNode0 : AssignmentTree 44 := raw18Word24Context0.node ([raw18ChunkNode1]++(raw18Word24Context0.runTrees raw18RunJobs0))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_root_eq : raw18ChunkNode0.assignment=raw18ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_children_0 : raw18Word24Context0.c raw18ChunkNode0.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_children_1 : raw18Word24Context1.c raw18ChunkNode1.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_children_2 : raw18Word24Context2.c raw18ChunkNode2.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_children_3 : raw18Word24Context3.c raw18ChunkNode3.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_children_4 : raw18Word24Context4.c raw18ChunkNode4.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_children_191 : raw18Word24Context191.c raw18ChunkNode191.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_children_378 : raw18Word24Context378.c raw18ChunkNode378.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_children_379 : raw18Word24Context379.c raw18ChunkNode379.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_chunk_children_566 : raw18Word24Context566.c raw18ChunkNode566.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_run_checked_0 : ∀i : Fin 1,raw18Word24Context0.check (raw18RunJobs0 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_run_checked_1 : ∀i : Fin 1,raw18Word24Context1.check (raw18RunJobs1 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_run_checked_2 : ∀i : Fin 5,raw18Word24Context4.check (raw18RunJobs2 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_run_checked_3 : ∀i : Fin 5,raw18Word24Context191.check (raw18RunJobs3 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_run_checked_4 : ∀i : Fin 5,raw18Word24Context379.check (raw18RunJobs4 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw18_run_checked_5 : ∀i : Fin 5,raw18Word24Context566.check (raw18RunJobs5 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw18_chunk_evidence_566 : raw18Word24Context566.E raw18ChunkNode566 :=
  PatternContext.step (ctx:=raw18Word24Context566) raw18_chunk_children_566 (raw18Word24Context566.runEvidence raw18_run_checked_5)
theorem raw18_chunk_evidence_379 : raw18Word24Context379.E raw18ChunkNode379 :=
  PatternContext.step (ctx:=raw18Word24Context379) raw18_chunk_children_379 (raw18Word24Context379.runEvidence raw18_run_checked_4)
theorem raw18_chunk_evidence_378 : raw18Word24Context378.E raw18ChunkNode378 :=
  PatternContext.step (ctx:=raw18Word24Context378) raw18_chunk_children_378 (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_379) (refinementEvidence_singleton raw18_chunk_evidence_566))
theorem raw18_chunk_evidence_191 : raw18Word24Context191.E raw18ChunkNode191 :=
  PatternContext.step (ctx:=raw18Word24Context191) raw18_chunk_children_191 (raw18Word24Context191.runEvidence raw18_run_checked_3)
theorem raw18_chunk_evidence_4 : raw18Word24Context4.E raw18ChunkNode4 :=
  PatternContext.step (ctx:=raw18Word24Context4) raw18_chunk_children_4 (raw18Word24Context4.runEvidence raw18_run_checked_2)
theorem raw18_chunk_evidence_3 : raw18Word24Context3.E raw18ChunkNode3 :=
  PatternContext.step (ctx:=raw18Word24Context3) raw18_chunk_children_3 (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_4) (refinementEvidence_singleton raw18_chunk_evidence_191))
theorem raw18_chunk_evidence_2 : raw18Word24Context2.E raw18ChunkNode2 :=
  PatternContext.step (ctx:=raw18Word24Context2) raw18_chunk_children_2 (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_3) (refinementEvidence_singleton raw18_chunk_evidence_378))
theorem raw18_chunk_evidence_1 : raw18Word24Context1.E raw18ChunkNode1 :=
  PatternContext.step (ctx:=raw18Word24Context1) raw18_chunk_children_1 (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_2) (raw18Word24Context1.runEvidence raw18_run_checked_1))
theorem raw18_chunk_evidence_0 : raw18Word24Context0.E raw18ChunkNode0 :=
  PatternContext.step (ctx:=raw18Word24Context0) raw18_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw18_chunk_evidence_1) (raw18Word24Context0.runEvidence raw18_run_checked_0))
theorem raw18_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch18.target.vertexCount rawPatch18.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw18ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw18EdgeValues raw18ChunkTargets raw18ChunkPrune raw18ChunkSupport0 raw18ChunkPlan0 raw18ChunkNode0 := raw18_chunk_evidence_0
  rw [←raw18_edge_values] at hcert
  exact rawPatch_transition_of_parityArcEvidence avoid cover rawPatch18 rawPatch18_positive
    raw18FastOracle raw18CompactLengthOracle
    raw18_fast_oracle_valid raw18_compact_length_summary
    raw18ChunkTargets raw18ChunkSupport0 raw18ChunkPlan0 raw18ChunkNode0
    raw18_chunk_root_support raw18_chunk_root_eq raw18_chunk_plan_valid raw18_chunk_plan_faces hcert f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw18NextTargets : List NextTarget := raw18ChunkTargets
theorem raw18_transition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch18.target.vertexCount rawPatch18.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw18NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  raw18_chunked_transition avoid cover f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
abbrev raw19EdgeValues : List (ℕ×ℕ) := rawPatch19.target.edges
theorem raw19_edge_values : rawPatch19.target.edges=raw19EdgeValues := rfl
def raw19ChunkTargets : List NextTarget := []
def raw19ChunkPrune : PartialState (Fin 48) → Bool :=
  parityArcPrune (patchParityAnchor rawPatch19 rawPatch19_positive) raw19CompactLengthOracle
def raw19ChunkRoot : Fin 12 → Option (Fin 48) := patchRootAssignment rawPatch19 rawPatch19_positive
def raw19ChunkSupport0 : Finset (Fin 48) := {6,7,47}
def raw19ChunkSupport1 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,47}
def raw19ChunkSupport2 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,47}
def raw19ChunkSupport3 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,47}
def raw19ChunkSupport4 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,47}
def raw19ChunkSupport5 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,47}
def raw19ChunkSupport6 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,47}
def raw19ChunkSupport7 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47}
def raw19ChunkFace0 : Fin 12 → Fin 48 := ![0,1,2,3,4,5,6,7,8,9,10,11]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_face0_eq :
    patchFaceFunction rawPatch19 rawPatch19_positive [0,1,2,3,4,5,6,7,8,9,10,11]=raw19ChunkFace0 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch19 rawPatch19_positive [0,1,2,3,4,5,6,7,8,9,10,11] i).val=(raw19ChunkFace0 i).val) i
def raw19ChunkRefFace0 : RefinementFace 48 :=
  ⟨{0,1,2,3,4,5,6,7,8,9,10,11},raw19ChunkSupport1,raw19ChunkFace0⟩
def raw19ChunkFace1 : Fin 12 → Fin 48 := ![0,1,2,12,13,14,15,16,17,18,19,20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_face1_eq :
    patchFaceFunction rawPatch19 rawPatch19_positive [0,1,2,12,13,14,15,16,17,18,19,20]=raw19ChunkFace1 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch19 rawPatch19_positive [0,1,2,12,13,14,15,16,17,18,19,20] i).val=(raw19ChunkFace1 i).val) i
def raw19ChunkRefFace1 : RefinementFace 48 :=
  ⟨{0,1,2,12,13,14,15,16,17,18,19,20},raw19ChunkSupport2,raw19ChunkFace1⟩
def raw19ChunkFace2 : Fin 12 → Fin 48 := ![0,1,21,22,23,24,25,7,8,9,10,11]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_face2_eq :
    patchFaceFunction rawPatch19 rawPatch19_positive [0,1,21,22,23,24,25,7,8,9,10,11]=raw19ChunkFace2 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch19 rawPatch19_positive [0,1,21,22,23,24,25,7,8,9,10,11] i).val=(raw19ChunkFace2 i).val) i
def raw19ChunkRefFace2 : RefinementFace 48 :=
  ⟨{0,1,7,8,9,10,11,21,22,23,24,25},raw19ChunkSupport3,raw19ChunkFace2⟩
def raw19ChunkFace3 : Fin 12 → Fin 48 := ![0,11,33,32,31,30,29,28,27,26,19,20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_face3_eq :
    patchFaceFunction rawPatch19 rawPatch19_positive [0,11,33,32,31,30,29,28,27,26,19,20]=raw19ChunkFace3 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch19 rawPatch19_positive [0,11,33,32,31,30,29,28,27,26,19,20] i).val=(raw19ChunkFace3 i).val) i
def raw19ChunkRefFace3 : RefinementFace 48 :=
  ⟨{0,11,19,20,26,27,28,29,30,31,32,33},raw19ChunkSupport4,raw19ChunkFace3⟩
def raw19ChunkFace4 : Fin 12 → Fin 48 := ![1,2,3,4,5,6,7,25,24,23,22,21]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_face4_eq :
    patchFaceFunction rawPatch19 rawPatch19_positive [1,2,3,4,5,6,7,25,24,23,22,21]=raw19ChunkFace4 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch19 rawPatch19_positive [1,2,3,4,5,6,7,25,24,23,22,21] i).val=(raw19ChunkFace4 i).val) i
def raw19ChunkRefFace4 : RefinementFace 48 :=
  ⟨{1,2,3,4,5,6,7,21,22,23,24,25},raw19ChunkSupport5,raw19ChunkFace4⟩
def raw19ChunkFace5 : Fin 12 → Fin 48 := ![2,3,4,40,39,38,37,36,35,34,13,12]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_face5_eq :
    patchFaceFunction rawPatch19 rawPatch19_positive [2,3,4,40,39,38,37,36,35,34,13,12]=raw19ChunkFace5 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch19 rawPatch19_positive [2,3,4,40,39,38,37,36,35,34,13,12] i).val=(raw19ChunkFace5 i).val) i
def raw19ChunkRefFace5 : RefinementFace 48 :=
  ⟨{2,3,4,12,13,34,35,36,37,38,39,40},raw19ChunkSupport6,raw19ChunkFace5⟩
def raw19ChunkFace6 : Fin 12 → Fin 48 := ![4,5,6,47,46,45,44,43,42,41,39,40]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_face6_eq :
    patchFaceFunction rawPatch19 rawPatch19_positive [4,5,6,47,46,45,44,43,42,41,39,40]=raw19ChunkFace6 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch19 rawPatch19_positive [4,5,6,47,46,45,44,43,42,41,39,40] i).val=(raw19ChunkFace6 i).val) i
def raw19ChunkRefFace6 : RefinementFace 48 :=
  ⟨{4,5,6,39,40,41,42,43,44,45,46,47},raw19ChunkSupport7,raw19ChunkFace6⟩
def raw19ChunkPlan7 : List (RefinementFace 48) := []
def raw19ChunkPlan6 : List (RefinementFace 48) := raw19ChunkRefFace6::raw19ChunkPlan7
def raw19ChunkPlan5 : List (RefinementFace 48) := raw19ChunkRefFace5::raw19ChunkPlan6
def raw19ChunkPlan4 : List (RefinementFace 48) := raw19ChunkRefFace4::raw19ChunkPlan5
def raw19ChunkPlan3 : List (RefinementFace 48) := raw19ChunkRefFace3::raw19ChunkPlan4
def raw19ChunkPlan2 : List (RefinementFace 48) := raw19ChunkRefFace2::raw19ChunkPlan3
def raw19ChunkPlan1 : List (RefinementFace 48) := raw19ChunkRefFace1::raw19ChunkPlan2
def raw19ChunkPlan0 : List (RefinementFace 48) := raw19ChunkRefFace0::raw19ChunkPlan1
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_root_support :
    raw19ChunkSupport0=assignmentSupport raw19ChunkRoot := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_plan_valid : SupportPlanValid raw19ChunkSupport0 raw19ChunkPlan0 := by
  decide +kernel
theorem raw19_chunk_plan_faces :
    raw19ChunkPlan0.map RefinementFace.face=patchFaceFunctions rawPatch19 rawPatch19_positive := by
  change [raw19ChunkFace0,raw19ChunkFace1,raw19ChunkFace2,raw19ChunkFace3,raw19ChunkFace4,raw19ChunkFace5,raw19ChunkFace6] = [patchFaceFunction rawPatch19 rawPatch19_positive [0,1,2,3,4,5,6,7,8,9,10,11],patchFaceFunction rawPatch19 rawPatch19_positive [0,1,2,12,13,14,15,16,17,18,19,20],patchFaceFunction rawPatch19 rawPatch19_positive [0,1,21,22,23,24,25,7,8,9,10,11],patchFaceFunction rawPatch19 rawPatch19_positive [0,11,33,32,31,30,29,28,27,26,19,20],patchFaceFunction rawPatch19 rawPatch19_positive [1,2,3,4,5,6,7,25,24,23,22,21],patchFaceFunction rawPatch19 rawPatch19_positive [2,3,4,40,39,38,37,36,35,34,13,12],patchFaceFunction rawPatch19 rawPatch19_positive [4,5,6,47,46,45,44,43,42,41,39,40]]
  simp only [raw19_chunk_face0_eq,raw19_chunk_face1_eq,raw19_chunk_face2_eq,raw19_chunk_face3_eq,raw19_chunk_face4_eq,raw19_chunk_face5_eq,raw19_chunk_face6_eq]
  rfl
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw19Word24Stage : HybridStage 48 := ⟨raw19EdgeValues,raw19ChunkTargets,cachedFoldLeaf (n:=48) raw19PooledWords raw19ChunkTargets raw19EdgeValues,(fun _ _ _ h => cachedFoldLeaf_sound raw19_pool_checked h),raw19ChunkPrune,9,(foldParityCandidates (cachedFoldLeaf raw19PooledWords raw19ChunkTargets raw19EdgeValues) (patchParityAnchor rawPatch19 rawPatch19_positive) raw19CompactLengthOracle),(foldParityCandidates_eq (cachedFoldLeaf raw19PooledWords raw19ChunkTargets raw19EdgeValues) (patchParityAnchor rawPatch19 rawPatch19_positive) raw19CompactLengthOracle)⟩
def raw19Word24Context0 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport0,raw19ChunkRefFace0,raw19ChunkPlan1,packedAssignment 0xfffffffffffffef187⟩
def raw19Word24Context1 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport1,raw19ChunkRefFace1,raw19ChunkPlan2,packedAssignment 0xfffffffffffffef187⟩
def raw19Word24Context2 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport2,raw19ChunkRefFace2,raw19ChunkPlan3,packedAssignment 0xfffffffffffffef187⟩
def raw19Word24Context3 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport3,raw19ChunkRefFace3,raw19ChunkPlan4,packedAssignment 0x67fffffffffffef187⟩
def raw19Word24Context3397 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport1,raw19ChunkRefFace1,raw19ChunkPlan2,packedAssignment 0x23fffffffffffef187⟩
def raw19Word24Context3398 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport2,raw19ChunkRefFace2,raw19ChunkPlan3,packedAssignment 0x23fffffffffffef187⟩
def raw19Word24Context3399 : PatternContext 48 := ⟨raw19Word24Stage,raw19ChunkSupport3,raw19ChunkRefFace3,raw19ChunkPlan4,packedAssignment 0x23fffffffffffef187⟩
def raw19RunJobs0 : Fin 1 → List ℕ := ![[0x1fe]]
def raw19RunJobs1 : Fin 17 → List ℕ := ![[0x2d2bc5e0c462318d0f47a3d28bc,0x6a372411c924b190a,0x251280804062083d1ccb],[0x251280804060c83d1d0d,0xb3da9249249248b85d214b,0x81c051c2b470ac944a214c],[0x20100804100804020301832190b85d394e,0x2010080410080b85cb85d294f],[0x1a8d46e37241208e4724924964b3157,0xcf3c0958,0xcf2e095a,0xcf2c095b,0x723a098d,0x6c36098e],[0x2010080410080b85c723a2990,0x2011c8e8723a1991,0x80c0c562b158ac944a2199],[0x3e9f8fa7e119a,0xfa7e099c,0xd068099d,0xfa81048211a5,0x128944a0da8,0xd86c360da9,0x1a0d0680dcf,0x9048240dd0],[0x804f47a3d9f0f67c21d2,0x6c3609db,0xca6609dc,0xca6609de,0xca6609df,0x6633598cd11e7,0xc46c360dea],[0xc448240deb,0x624d5a4d211f6,0x1893209f7,0x140c030200804020da74249c2713d3c9f3e11],[0x341a0d068341a0d068341a0d068341a0d3e12,0x48241209048241a1d],[0x604128944a251a1e,0x60462b199cce1a20,0x21f160a29,0x24048240e2c,0x2401a0d0e2d,0x2814a552b1238],[0x128944a251239],[0x68341a0d068341a0d068341a0d06aec1a0d0b8342e0d0b85c1a0d625f],[0x7840a253028180a060181006044985d27210bc8c2f220b85d02816260],[0xc0825128944a251e6b,0x68360a0d068341a0d226e],[0xac568e15c012291832f97ec02e7a,0xac568e15c012291832f97ec02e7b],[0x150a8542a150a80f081d0e8c7638140c05031d0e8030200c089339a4c5273901ce3e7339c7267348ead],[0x2f57b615ed9a0e03024785307b6cc102813ebc]]
def raw19RunJobs2 : Fin 1 → List ℕ := ![[0x2ef]]
def raw19RunJobs3 : Fin 32 → List ℕ := ![[0x17cbe5f2f8984d389b17cbe26130984c5e2f33d9f379d178bc4e279389e4e27cc6733b7c00],[0x4a248266530984262f164b2590904824293cb0],[0x24c99140a05226168b45a2928fe],[0x4a64a2665b0d86262f168b45a0d86c36293cbf],[0x24f193c9e45226349a4d2292901,0x40201008040201008040228bc],[0x804020100804020100804020100804023ccb],[0x10080402010080402010080402310d],[0x18100604018100604018100604018100604018100604018100604613f],[0x6040181006040181006040181006043940],[0x181006040181006040181006040181006040181006045142],[0x3b1d8ea753b9dcf0782143],[0x28180a06028180a06028180a06028180a06028180a06514b],[0x241208e4724924964b214c],[0x28180a06028180a06028180a06028180a06028180a06028180a06614e],[0xa06028180a06028180a06028180a06394f],[0xfa6d3299140a050280fa6c3e260f8b43e2d0f8b43f2f515a],[0x3e9b2d96c2412090482a150a8543f2d395b],[0xa25360b04361b0d86c763b1d8eca2533981,0xa253160b0a2531982],[0x3b1d8ea753b9dcf0782184,0x1e10078401e10078401e10078401e10398d],[0x1a8d46e37118e,0x1e10078401e10078401e10078401e103990,0x2a954ac561191],[0x241208e4724924964b2199,0xa0522d96c2412090482a150a854a052399c],[0xa052160b0a052199d,0x2a954ac5611c3,0x301809c4,0xae582b960ae5819cf,0x3c1e09d0,0x2a954ac5611d2],[0x1a8d46e3711db,0x984d09dc,0x984d26134984d19de,0x301809df,0x1a8d46e3711ea,0x3c1e09eb,0xc06030181211],[0x402010081212,0x3c1e0f0783c1e1a1d,0x582c64320fe7f1a1e,0x30180c06030181a20],[0x85c4a21171229,0xf0783c1e122c,0x40201008122d],[0x2010080402010080402010080402010083e5f],[0x402010080402010080402010080402013e60],[0x4824150a84824150a96cb64e27c6cfe7f3e6b],[0x2010080402010080402010080402010083e6e,0x10e8ac32270d8a42a2318267a],[0x1008040201008040201267b],[0x100804020100804020100804020100804020100804020100804020166ad],[0x100804020100804020100804020100804020100804020156bc]]
def raw19RunJobs4 : Fin 9 → List ℕ := ![[0x5e0c4623104824323d20bc,0x6434219088846190a,0x2083d08cb,0xc83d090d,0xb85d094b,0x8a45094c],[0x32190b85d114e,0x5d85cb85d114f,0x190c868342190c8442221108c463157,0x12a950958,0xcf3d095a],[0xce9a095b,0x723a098d,0x6633098e,0xb85c723a1190,0x1c8e8723a1191,0x8a450999,0x1349a099c,0xfa7e099d,0x4aa55048211a5],[0x1148a450da8,0xcc66330da9,0x1e8f67c0dcf,0x8c46230dd0,0x127a04824f67c19d2,0x663309db,0xca6609de,0xca6609df],[0xc466330dea,0xc446230deb,0x140c030200804020da74249c2713d3c9f3e11],[0x30180c06030180c06030180c06030180c3e12,0x46231188c46231a1d],[0x60462b19a2d11a20,0x24046230e2c,0x240180c0e2d],[0x6030180c06030180c06030180c062ec180c5d031740c0b85c180c625f],[0x60320a0c06030180c226e]]
def raw19RunJobs5 : Fin 23 → List ℕ := ![[0x2412090486432804002412190c864329e4f8f0788040341a03c1e325924e27c767f3e7c00],[0x2412196502432194e164b2590904824293cb0],[0x1209140a012191e0b45a2928fe],[0x2412196582432194e968b45a0d86c36293cbf],[0x12093c9e412191e1a4d2292901,0x40201008040201008040228bc],[0x804020100804020100804020100804023ccb],[0x10080402010080402010080402310d],[0x18100604018100604018100604018100604018100604018100604613f],[0x6040181006040181006040181006043940],[0x181006040181006040181006040181006040181006045142],[0x4c2612c964ba5ed9092143],[0x28180a06028180a06028180a06028180a06028180a06514b],[0x2190c8442221108c46214c],[0x28180a06028180a06028180a06028180a06028180a06028180a06614e],[0xa06028180a06028180a06028180a06394f],[0x48241209140a050280482432191e0f03e2d0f8b43ea0515a],[0x1209048242412090482a150a8543ea0395b],[0x120904824361b0d86c763b1d8eca2533981,0x1209160b0a2531982],[0x4c2612c964ba5e136e2184,0x2cb080985,0x1e10078401e10078401e10078401e10398d],[0x190c86834118e,0x1e10078401e10078401e10078401e103990],[0x2190c8442221108c462199,0x1209048242412090482a150a854a052399c],[0x1209160b0a052199d,0x2116b09c6,0xae582b960ae5819cf,0x3a1d09d0,0x190c8683411db],[0x984d26134984d19de,0x190c8683411ea,0x3a1d09eb,0x3a1d0e8743a1d1a1d,0xe8743a1d122c]]
def raw19ChunkNode3399 : AssignmentTree 48 := raw19Word24Context3399.node (raw19Word24Context3399.runTrees raw19RunJobs5)
def raw19ChunkNode3398 : AssignmentTree 48 := raw19Word24Context3398.node [raw19ChunkNode3399]
def raw19ChunkNode3397 : AssignmentTree 48 := raw19Word24Context3397.node ([raw19ChunkNode3398]++(raw19Word24Context3397.runTrees raw19RunJobs4))
def raw19ChunkNode3 : AssignmentTree 48 := raw19Word24Context3.node (raw19Word24Context3.runTrees raw19RunJobs3)
def raw19ChunkNode2 : AssignmentTree 48 := raw19Word24Context2.node ([raw19ChunkNode3]++(raw19Word24Context2.runTrees raw19RunJobs2))
def raw19ChunkNode1 : AssignmentTree 48 := raw19Word24Context1.node ([raw19ChunkNode2]++(raw19Word24Context1.runTrees raw19RunJobs1))
def raw19ChunkNode0 : AssignmentTree 48 := raw19Word24Context0.node ([raw19ChunkNode1]++([raw19ChunkNode3397]++(raw19Word24Context0.runTrees raw19RunJobs0)))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_root_eq : raw19ChunkNode0.assignment=raw19ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_children_0 : raw19Word24Context0.c raw19ChunkNode0.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_children_1 : raw19Word24Context1.c raw19ChunkNode1.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_children_2 : raw19Word24Context2.c raw19ChunkNode2.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_children_3 : raw19Word24Context3.c raw19ChunkNode3.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_children_3397 : raw19Word24Context3397.c raw19ChunkNode3397.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_children_3398 : raw19Word24Context3398.c raw19ChunkNode3398.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_chunk_children_3399 : raw19Word24Context3399.c raw19ChunkNode3399.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_run_checked_0 : ∀i : Fin 1,raw19Word24Context0.check (raw19RunJobs0 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_run_checked_1 : ∀i : Fin 17,raw19Word24Context1.check (raw19RunJobs1 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_run_checked_2 : ∀i : Fin 1,raw19Word24Context2.check (raw19RunJobs2 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_run_checked_3 : ∀i : Fin 32,raw19Word24Context3.check (raw19RunJobs3 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_run_checked_4 : ∀i : Fin 9,raw19Word24Context3397.check (raw19RunJobs4 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw19_run_checked_5 : ∀i : Fin 23,raw19Word24Context3399.check (raw19RunJobs5 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw19_chunk_evidence_3399 : raw19Word24Context3399.E raw19ChunkNode3399 :=
  PatternContext.step (ctx:=raw19Word24Context3399) raw19_chunk_children_3399 (raw19Word24Context3399.runEvidence raw19_run_checked_5)
theorem raw19_chunk_evidence_3398 : raw19Word24Context3398.E raw19ChunkNode3398 :=
  PatternContext.step (ctx:=raw19Word24Context3398) raw19_chunk_children_3398 (refinementEvidence_singleton raw19_chunk_evidence_3399)
theorem raw19_chunk_evidence_3397 : raw19Word24Context3397.E raw19ChunkNode3397 :=
  PatternContext.step (ctx:=raw19Word24Context3397) raw19_chunk_children_3397 (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3398) (raw19Word24Context3397.runEvidence raw19_run_checked_4))
theorem raw19_chunk_evidence_3 : raw19Word24Context3.E raw19ChunkNode3 :=
  PatternContext.step (ctx:=raw19Word24Context3) raw19_chunk_children_3 (raw19Word24Context3.runEvidence raw19_run_checked_3)
theorem raw19_chunk_evidence_2 : raw19Word24Context2.E raw19ChunkNode2 :=
  PatternContext.step (ctx:=raw19Word24Context2) raw19_chunk_children_2 (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3) (raw19Word24Context2.runEvidence raw19_run_checked_2))
theorem raw19_chunk_evidence_1 : raw19Word24Context1.E raw19ChunkNode1 :=
  PatternContext.step (ctx:=raw19Word24Context1) raw19_chunk_children_1 (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_2) (raw19Word24Context1.runEvidence raw19_run_checked_1))
theorem raw19_chunk_evidence_0 : raw19Word24Context0.E raw19ChunkNode0 :=
  PatternContext.step (ctx:=raw19Word24Context0) raw19_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw19_chunk_evidence_3397) (raw19Word24Context0.runEvidence raw19_run_checked_0)))
theorem raw19_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch19.target.vertexCount rawPatch19.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw19ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw19EdgeValues raw19ChunkTargets raw19ChunkPrune raw19ChunkSupport0 raw19ChunkPlan0 raw19ChunkNode0 := raw19_chunk_evidence_0
  rw [←raw19_edge_values] at hcert
  exact rawPatch_transition_of_parityArcEvidence avoid cover rawPatch19 rawPatch19_positive
    raw19FastOracle raw19CompactLengthOracle
    raw19_fast_oracle_valid raw19_compact_length_summary
    raw19ChunkTargets raw19ChunkSupport0 raw19ChunkPlan0 raw19ChunkNode0
    raw19_chunk_root_support raw19_chunk_root_eq raw19_chunk_plan_valid raw19_chunk_plan_faces hcert f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw19NextTargets : List NextTarget := raw19ChunkTargets
theorem raw19_transition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch19.target.vertexCount rawPatch19.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw19NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  raw19_chunked_transition avoid cover f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
abbrev raw20EdgeValues : List (ℕ×ℕ) := rawPatch20.target.edges
theorem raw20_edge_values : rawPatch20.target.edges=raw20EdgeValues := rfl
def raw20ChunkTargets : List NextTarget := []
def raw20ChunkPrune : PartialState (Fin 48) → Bool :=
  parityArcPrune (patchParityAnchor rawPatch20 rawPatch20_positive) raw20CompactLengthOracle
def raw20ChunkRoot : Fin 12 → Option (Fin 48) := patchRootAssignment rawPatch20 rawPatch20_positive
def raw20ChunkSupport0 : Finset (Fin 48) := {7,8,47}
def raw20ChunkSupport1 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,47}
def raw20ChunkSupport2 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,47}
def raw20ChunkSupport3 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,47}
def raw20ChunkSupport4 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,47}
def raw20ChunkSupport5 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,47}
def raw20ChunkSupport6 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,47}
def raw20ChunkSupport7 : Finset (Fin 48) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47}
def raw20ChunkFace0 : Fin 12 → Fin 48 := ![0,1,2,3,4,5,6,7,8,9,10,11]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_face0_eq :
    patchFaceFunction rawPatch20 rawPatch20_positive [0,1,2,3,4,5,6,7,8,9,10,11]=raw20ChunkFace0 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch20 rawPatch20_positive [0,1,2,3,4,5,6,7,8,9,10,11] i).val=(raw20ChunkFace0 i).val) i
def raw20ChunkRefFace0 : RefinementFace 48 :=
  ⟨{0,1,2,3,4,5,6,7,8,9,10,11},raw20ChunkSupport1,raw20ChunkFace0⟩
def raw20ChunkFace1 : Fin 12 → Fin 48 := ![0,1,2,12,13,14,15,16,17,18,19,20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_face1_eq :
    patchFaceFunction rawPatch20 rawPatch20_positive [0,1,2,12,13,14,15,16,17,18,19,20]=raw20ChunkFace1 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch20 rawPatch20_positive [0,1,2,12,13,14,15,16,17,18,19,20] i).val=(raw20ChunkFace1 i).val) i
def raw20ChunkRefFace1 : RefinementFace 48 :=
  ⟨{0,1,2,12,13,14,15,16,17,18,19,20},raw20ChunkSupport2,raw20ChunkFace1⟩
def raw20ChunkFace2 : Fin 12 → Fin 48 := ![0,1,21,22,23,24,25,7,8,9,10,11]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_face2_eq :
    patchFaceFunction rawPatch20 rawPatch20_positive [0,1,21,22,23,24,25,7,8,9,10,11]=raw20ChunkFace2 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch20 rawPatch20_positive [0,1,21,22,23,24,25,7,8,9,10,11] i).val=(raw20ChunkFace2 i).val) i
def raw20ChunkRefFace2 : RefinementFace 48 :=
  ⟨{0,1,7,8,9,10,11,21,22,23,24,25},raw20ChunkSupport3,raw20ChunkFace2⟩
def raw20ChunkFace3 : Fin 12 → Fin 48 := ![0,11,10,32,31,30,29,28,27,26,19,20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_face3_eq :
    patchFaceFunction rawPatch20 rawPatch20_positive [0,11,10,32,31,30,29,28,27,26,19,20]=raw20ChunkFace3 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch20 rawPatch20_positive [0,11,10,32,31,30,29,28,27,26,19,20] i).val=(raw20ChunkFace3 i).val) i
def raw20ChunkRefFace3 : RefinementFace 48 :=
  ⟨{0,10,11,19,20,26,27,28,29,30,31,32},raw20ChunkSupport4,raw20ChunkFace3⟩
def raw20ChunkFace4 : Fin 12 → Fin 48 := ![1,2,3,4,5,6,7,25,24,23,22,21]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_face4_eq :
    patchFaceFunction rawPatch20 rawPatch20_positive [1,2,3,4,5,6,7,25,24,23,22,21]=raw20ChunkFace4 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch20 rawPatch20_positive [1,2,3,4,5,6,7,25,24,23,22,21] i).val=(raw20ChunkFace4 i).val) i
def raw20ChunkRefFace4 : RefinementFace 48 :=
  ⟨{1,2,3,4,5,6,7,21,22,23,24,25},raw20ChunkSupport5,raw20ChunkFace4⟩
def raw20ChunkFace5 : Fin 12 → Fin 48 := ![2,3,40,39,38,37,36,35,34,33,13,12]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_face5_eq :
    patchFaceFunction rawPatch20 rawPatch20_positive [2,3,40,39,38,37,36,35,34,33,13,12]=raw20ChunkFace5 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch20 rawPatch20_positive [2,3,40,39,38,37,36,35,34,33,13,12] i).val=(raw20ChunkFace5 i).val) i
def raw20ChunkRefFace5 : RefinementFace 48 :=
  ⟨{2,3,12,13,33,34,35,36,37,38,39,40},raw20ChunkSupport6,raw20ChunkFace5⟩
def raw20ChunkFace6 : Fin 12 → Fin 48 := ![8,9,10,32,31,41,42,43,44,45,46,47]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_face6_eq :
    patchFaceFunction rawPatch20 rawPatch20_positive [8,9,10,32,31,41,42,43,44,45,46,47]=raw20ChunkFace6 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch20 rawPatch20_positive [8,9,10,32,31,41,42,43,44,45,46,47] i).val=(raw20ChunkFace6 i).val) i
def raw20ChunkRefFace6 : RefinementFace 48 :=
  ⟨{8,9,10,31,32,41,42,43,44,45,46,47},raw20ChunkSupport7,raw20ChunkFace6⟩
def raw20ChunkPlan7 : List (RefinementFace 48) := []
def raw20ChunkPlan6 : List (RefinementFace 48) := raw20ChunkRefFace6::raw20ChunkPlan7
def raw20ChunkPlan5 : List (RefinementFace 48) := raw20ChunkRefFace5::raw20ChunkPlan6
def raw20ChunkPlan4 : List (RefinementFace 48) := raw20ChunkRefFace4::raw20ChunkPlan5
def raw20ChunkPlan3 : List (RefinementFace 48) := raw20ChunkRefFace3::raw20ChunkPlan4
def raw20ChunkPlan2 : List (RefinementFace 48) := raw20ChunkRefFace2::raw20ChunkPlan3
def raw20ChunkPlan1 : List (RefinementFace 48) := raw20ChunkRefFace1::raw20ChunkPlan2
def raw20ChunkPlan0 : List (RefinementFace 48) := raw20ChunkRefFace0::raw20ChunkPlan1
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_root_support :
    raw20ChunkSupport0=assignmentSupport raw20ChunkRoot := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_plan_valid : SupportPlanValid raw20ChunkSupport0 raw20ChunkPlan0 := by
  decide +kernel
theorem raw20_chunk_plan_faces :
    raw20ChunkPlan0.map RefinementFace.face=patchFaceFunctions rawPatch20 rawPatch20_positive := by
  change [raw20ChunkFace0,raw20ChunkFace1,raw20ChunkFace2,raw20ChunkFace3,raw20ChunkFace4,raw20ChunkFace5,raw20ChunkFace6] = [patchFaceFunction rawPatch20 rawPatch20_positive [0,1,2,3,4,5,6,7,8,9,10,11],patchFaceFunction rawPatch20 rawPatch20_positive [0,1,2,12,13,14,15,16,17,18,19,20],patchFaceFunction rawPatch20 rawPatch20_positive [0,1,21,22,23,24,25,7,8,9,10,11],patchFaceFunction rawPatch20 rawPatch20_positive [0,11,10,32,31,30,29,28,27,26,19,20],patchFaceFunction rawPatch20 rawPatch20_positive [1,2,3,4,5,6,7,25,24,23,22,21],patchFaceFunction rawPatch20 rawPatch20_positive [2,3,40,39,38,37,36,35,34,33,13,12],patchFaceFunction rawPatch20 rawPatch20_positive [8,9,10,32,31,41,42,43,44,45,46,47]]
  simp only [raw20_chunk_face0_eq,raw20_chunk_face1_eq,raw20_chunk_face2_eq,raw20_chunk_face3_eq,raw20_chunk_face4_eq,raw20_chunk_face5_eq,raw20_chunk_face6_eq]
  rfl
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw20Word24Stage : HybridStage 48 := ⟨raw20EdgeValues,raw20ChunkTargets,cachedFoldLeaf (n:=48) raw20PooledWords raw20ChunkTargets raw20EdgeValues,(fun _ _ _ h => cachedFoldLeaf_sound raw20_pool_checked h),raw20ChunkPrune,9,(foldParityCandidates (cachedFoldLeaf raw20PooledWords raw20ChunkTargets raw20EdgeValues) (patchParityAnchor rawPatch20 rawPatch20_positive) raw20CompactLengthOracle),(foldParityCandidates_eq (cachedFoldLeaf raw20PooledWords raw20ChunkTargets raw20EdgeValues) (patchParityAnchor rawPatch20 rawPatch20_positive) raw20CompactLengthOracle)⟩
def raw20Word24Context0 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport0,raw20ChunkRefFace0,raw20ChunkPlan1,packedAssignment 0xfffffffffffffef207⟩
def raw20Word24Context1 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport1,raw20ChunkRefFace1,raw20ChunkPlan2,packedAssignment 0xfffffffffffffef207⟩
def raw20Word24Context2 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport2,raw20ChunkRefFace2,raw20ChunkPlan3,packedAssignment 0xfffffffffffffef207⟩
def raw20Word24Context23 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport3,raw20ChunkRefFace3,raw20ChunkPlan4,packedAssignment 0x67fffffffffffef207⟩
def raw20Word24Context24 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67fffffffffffef207⟩
def raw20Word24Context25 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67fffffffffffef207⟩
def raw20Word24Context342 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67fffffdc6fffef207⟩
def raw20Word24Context343 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67fffffdc6fffef207⟩
def raw20Word24Context832 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffdc77fffffef207⟩
def raw20Word24Context833 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffdc77fffffef207⟩
def raw20Word24Context949 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67f6dc77fffffef207⟩
def raw20Word24Context950 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67f6dc77fffffef207⟩
def raw20Word24Context1162 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffda6ffffffef207⟩
def raw20Word24Context1163 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffda6ffffffef207⟩
def raw20Word24Context1244 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67ffdc6ffffffef207⟩
def raw20Word24Context1245 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67ffdc6ffffffef207⟩
def raw20Word24Context1375 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67f6dcfffffffef207⟩
def raw20Word24Context1376 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67f6dcfffffffef207⟩
def raw20Word24Context1537 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x67f6dafffffffef207⟩
def raw20Word24Context1538 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x67f6dafffffffef207⟩
def raw20Word24Context2966 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport1,raw20ChunkRefFace1,raw20ChunkPlan2,packedAssignment 0x1bfffffffffffef207⟩
def raw20Word24Context2967 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport2,raw20ChunkRefFace2,raw20ChunkPlan3,packedAssignment 0x1bfffffffffffef207⟩
def raw20Word24Context2968 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport3,raw20ChunkRefFace3,raw20ChunkPlan4,packedAssignment 0x1bfffffffffffef207⟩
def raw20Word24Context2969 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bfffffffffffef207⟩
def raw20Word24Context2970 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bfffffffffffef207⟩
def raw20Word24Context3431 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bffdc77fffffef207⟩
def raw20Word24Context3432 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bffdc77fffffef207⟩
def raw20Word24Context3536 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bf6dc77fffffef207⟩
def raw20Word24Context3537 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bf6dc77fffffef207⟩
def raw20Word24Context3935 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bf6dcfffffffef207⟩
def raw20Word24Context3936 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bf6dcfffffffef207⟩
def raw20Word24Context4073 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport4,raw20ChunkRefFace4,raw20ChunkPlan5,packedAssignment 0x1bf6dafffffffef207⟩
def raw20Word24Context4074 : PatternContext 48 := ⟨raw20Word24Stage,raw20ChunkSupport5,raw20ChunkRefFace5,raw20ChunkPlan6,packedAssignment 0x1bf6dafffffffef207⟩
def raw20RunJobs0 : Fin 1 → List ℕ := ![[0x207]]
def raw20RunJobs1 : Fin 17 → List ℕ := ![[0x40d46a30381c2e3f1cb0,0x1b946a30381c2e3f1cfe,0x671d1f8fe9cbc5e0cc663f28bf],[0x704b25130744e1901,0xe531093f,0xe52f0940,0x1c0e0964b25128984c1d0e89c4e3142,0xe53a0943],[0xdc6e0000000000381c0e070b85cc463394b,0x562c0000000000381cc463294c],[0x82c15f8fc7ebf4c463214e,0xa62f53c9e150a89a4d214f,0x1349a4d0d81,0xe472390d82],[0x10aa10e871184,0x10483098d,0xe673098e,0x5eaf53c9e150a89a4d2190,0x4120d04831191],[0x582c0000000000381c763c2999,0x763c00000763c199a,0x763c099c,0x7239099d,0x63ccda6d311c3],[0x18f0c09c4,0xcc72390dcf,0xcc46230dd0,0x67b419ed011d2,0xe07109db,0xe07109dc,0x723909de,0xe07109df],[0x3fa010200001fd008121e7,0x1cce6730dea,0x8c46230deb,0x299565b2e1211,0x1209048241212],[0x27c46230e1d,0x27c1a0d0e1e,0x225190a20,0x60464325a2d11a29,0x46231188c46231a2c],[0x6041209048241a2d,0x83213289480a0601810040256ab15caf3e38],[0x341a0d068341a0d068341a0d068341a0d3e39],[0xa8542a151bcde6f8230584c32e5f,0xa8542a151bcde6f8230584c32e60],[0x6836040d068341a0d226b,0xc08241209048241e6e],[0x158ac562c160341a0d068341a0d068341a0d068341a0d068341a0d627a],[0xa58ac562c1604424542b0140c050300c0803022894524934950c86627b],[0x28140a0502f97c03024844ebea84290c863ead],[0x535fcfe80c04b45a2d168b45a08848f279653280a0602818f279018100604512884f239147e11098ebc]]
def raw20RunJobs2 : Fin 1 → List ℕ := ![[0x0]]
def raw20RunJobs3 : Fin 1 → List ℕ := ![[0x207]]
def raw20RunJobs4 : Fin 1 → List ℕ := ![[0x1c0e512900000070385c2ece6708040020c84ca2525d99]]
def raw20RunJobs5 : Fin 6 → List ℕ := ![[0x43a2a07038582c000001c0e020c84ca252559d],[0x1c0e13098000007038845c05030140c030200c080201008e8601717cc8647ddb],[0x845c05030140c030200c080201008e8601717e6b3855dc],[0x1118c01c0e160b0000007038845c05030140c030200c080201008e8601717d7ebf8dde],[0xe070984c00000381c0a0601810040232190c86459ea],[0xa06018100402128944a2539eb]]
def raw20RunJobs6 : Fin 5 → List ℕ := ![[0x42e6f390c00,0x2704b0,0x2704fe,0x2704bf,0x270501,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xfa7d0943,0xa06094b,0x9c4e094c,0xa06094e],[0xa06094f,0x4332095a,0x4330095b,0xa8560981,0xa8560982,0xfa7d0984,0x2212098d,0x743a098e,0x22120990,0xb85c0991,0x9c4e0999,0xa655099c],[0xa655099d,0xb85c09c3,0x2e1709c4,0xba5e09cf,0x402009d0,0xb85c09d2,0x743a09db,0x9e5009dc,0x9e5009de,0x2e1709df,0x743a09ea,0x402009eb],[0x2e170a11,0xe070a12,0x40200a1d,0x108840a1e,0x2e170a20,0x2271a0a29,0x40200a2c,0xe070a2d,0x1c0e070e5f,0xe60],[0x47908840e6b,0x1c0e070e6e,0x436291b0e7a,0xe7b,0xead,0xebc]]
def raw20RunJobs7 : Fin 2 → List ℕ := ![[0xa2520800,0x130415,0x19043c,0x20448,0x2e1709c4,0xe070a12,0x402009d0,0x5a2d0a1e,0x2e1709df,0x21f1609dc,0x402009eb,0xe070a2d,0xe070a5f],[0xa60,0xc2610a6b,0xe070a6e,0x221170a7a,0xa7b,0xaad,0xabc]]
def raw20RunJobs8 : Fin 2 → List ℕ := ![[0x4a250800,0xc504b0,0x2504fe,0xc604bf,0x250501,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xf87c0943,0xa06094b,0x984c094c,0xa06094e],[0xa06094f,0x4225095a,0x2c16095b,0x7a3d0981,0xf87c0984,0x2212098d,0x22120990,0x984c0999,0x2c16099c,0xa13,0xa3a]]
def raw20RunJobs9 : Fin 2 → List ℕ := ![[0xb2590800,0xc504b0,0x2704fe,0xc604bf,0x270501,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xf47a0943,0xa06094b,0x944a094c,0xa06094e],[0xa06094f,0x42ab095a,0x2c16095b,0x7a3d0981,0xf47a0984,0x2212098d,0x22120990,0x944a0999,0x2c16099c]]
def raw20RunJobs10 : Fin 2 → List ℕ := ![[0x26d340800,0xcc04b0,0x2604fe,0xcd04bf,0x7e0501,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xa06094b,0xa06094e,0xa06094f,0x4c26095a],[0x2613095b,0x32190981,0x2212098d,0x22120990,0x2613099c,0xa13]]
def raw20RunJobs11 : Fin 2 → List ℕ := ![[0x4a250800,0x2504b0,0x2604fe,0x2504bf,0x7e0501,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xa06094b,0xa06094e,0xa06094f,0x4c26095a],[0x2613095b,0x32190981,0x2212098d,0x22120990,0x2613099c,0xa13,0xa3a]]
def raw20RunJobs12 : Fin 3 → List ℕ := ![[0xb2590800,0x12704b0,0xa904fe,0x12804bf,0x11c0501,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xf67b0943,0xa06094b,0x964b094c,0xa06094e],[0xa06094f,0x152a9095a,0xc261095b,0x188c40981,0x5a2d0982,0xf67b0984,0x2212098d,0x7038098e,0x22120990,0xb65b0991,0x964b0999,0xc261099c],[0x5a2d099d,0xb65b09c3,0xba5e09cf,0xb65b09d2,0x703809db,0x9e5009de,0x703809ea]]
def raw20RunJobs13 : Fin 2 → List ℕ := ![[0xb2590800,0x12b04b0,0x12904fe,0x12c04bf,0x12a0501,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xa06094b,0xa06094e,0xa06094f,0x42ab095a],[0x42ab095b,0xa8560981,0xa8560982,0x2212098d,0x22120990,0xa655099c,0xa655099d,0xba5e09cf,0x9e5009de]]
def raw20RunJobs14 : Fin 8 → List ℕ := ![[0x2063f08b0,0xdc3f08fe,0x1982c16185e0cc663f20bf,0x6a462291c6e491901,0xe53b093f,0xe4aa0940],[0x1a8d48c46229148e471b8dc92493142,0x20d060943,0x371b8c463114b,0x158b0c463114c,0xc463094e],[0x9048094f,0x12090480d81,0xd86c360d82,0x83c1d0e871184,0x154aa098d,0x10483098e,0x90480990,0x160b0763c1199],[0x1d8f0763c119a,0x763c099c,0x6c36099d,0xcc6c360dcf,0xcc44220dd0,0xe07109db,0xe07109dc,0x6c3609de],[0x160b059fd008119e7,0x1fd00810dea,0x8844220deb,0x27c44220e1d,0x27c180c0e1e,0x60464325a4d21a29],[0x44221108844221a2c,0x83213289480a0601810040256ab15caf3e38],[0x30180c06030180c06030180c06030180c3e39,0x6032040c06030180c226b],[0x158ac562c16030180c06030180c06030180c06030180c06030180c627a]]
def raw20RunJobs15 : Fin 5 → List ℕ := ![[0x7c3e020c84ca2521d99,0x1f0f87c3e020c84d96cb259c,0x20c84c7c3e159d],[0x845c05030140c030200c080201008e8601717d80c04ddb],[0x845c05030140c030200c080201008e8601717d0a854ddc],[0xf87c05030140c030200c0802010087c601f17c7c3e4dde],[0xa0601810040256ab15caf29ea,0xa060181004020c060301829eb]]
def raw20RunJobs16 : Fin 2 → List ℕ := ![[0x13098442411090643213098984c05030140c050300c08030200c080201008fccd133310a858629],[0x13098442411090643213098984c05030140c050300c08030200c080201008fc18130603018862c]]
def raw20RunJobs17 : Fin 3 → List ℕ := ![[0x4827b3c0c00,0x2704b0,0x2704fe,0x2704bf,0x270501,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x14ea70943,0xa06094b,0x9249094c,0xa06094e],[0xa06094f,0x42a8095a,0x42a8095b,0xa8560981,0xa8560982,0x14ea70984,0x142a10985,0x2212098d,0x6e37098e,0x22120990,0x92490999,0xa655099c],[0xa655099d,0x142a109c6,0xba5e09cf,0x3e1f09d0,0x6e3709db,0x9e5009de,0x6e3709ea,0x3e1f09eb,0x3e1f0a1d,0x3e1f0a2c]]
def raw20RunJobs18 : Fin 2 → List ℕ := ![[0x30180800,0x1804b0,0x1804fe,0x1804bf,0x180501,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x14aa50943,0xa06094b,0x8e47094c,0xa06094e],[0xa06094f,0x3018095a,0x2c16095b,0x7a3d0981,0x14aa50984,0x2212098d,0x22120990,0x8e470999,0x2c16099c]]
def raw20RunJobs19 : Fin 2 → List ℕ := ![[0x160b0800,0xb04b0,0xb04fe,0xb04bf,0xb0501,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x148a40943,0xa06094b,0x8a45094c,0xa06094e],[0xa06094f,0x160b095a,0x2c16095b,0x7a3d0981,0x148a40984,0x2212098d,0x22120990,0x8a450999,0x2c16099c]]
def raw20RunJobs20 : Fin 3 → List ℕ := ![[0x160b0800,0xb04b0,0xb04fe,0xb04bf,0xb0501,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0x14ca60943,0xa06094b,0x8c46094c,0xa06094e],[0xa06094f,0x160b095a,0x160b095b,0x160b0981,0x5a2d0982,0x14ca60984,0x2212098d,0x6a35098e,0x22120990,0x8c460999,0x160b099c,0x5a2d099d],[0xba5e09cf,0x6a3509db,0x9e5009de,0x6a3509ea]]
def raw20RunJobs21 : Fin 2 → List ℕ := ![[0x160b0800,0xb04b0,0xb04fe,0xb04bf,0xb0501,0x204bc,0x204cb,0x2050d,0x604093f,0x6040940,0x6040942,0xa06094b,0xa06094e,0xa06094f,0x160b095a],[0x160b095b,0x160b0981,0x160b0982,0x2212098d,0x22120990,0x160b099c,0x160b099d,0xba5e09cf,0x9e5009de]]
def raw20ChunkNode4074 : AssignmentTree 48 := raw20Word24Context4074.node (raw20Word24Context4074.runTrees raw20RunJobs21)
def raw20ChunkNode4073 : AssignmentTree 48 := raw20Word24Context4073.node [raw20ChunkNode4074]
def raw20ChunkNode3936 : AssignmentTree 48 := raw20Word24Context3936.node (raw20Word24Context3936.runTrees raw20RunJobs20)
def raw20ChunkNode3935 : AssignmentTree 48 := raw20Word24Context3935.node [raw20ChunkNode3936]
def raw20ChunkNode3537 : AssignmentTree 48 := raw20Word24Context3537.node (raw20Word24Context3537.runTrees raw20RunJobs19)
def raw20ChunkNode3536 : AssignmentTree 48 := raw20Word24Context3536.node [raw20ChunkNode3537]
def raw20ChunkNode3432 : AssignmentTree 48 := raw20Word24Context3432.node (raw20Word24Context3432.runTrees raw20RunJobs18)
def raw20ChunkNode3431 : AssignmentTree 48 := raw20Word24Context3431.node [raw20ChunkNode3432]
def raw20ChunkNode2970 : AssignmentTree 48 := raw20Word24Context2970.node (raw20Word24Context2970.runTrees raw20RunJobs17)
def raw20ChunkNode2969 : AssignmentTree 48 := raw20Word24Context2969.node [raw20ChunkNode2970]
def raw20ChunkNode2968 : AssignmentTree 48 := raw20Word24Context2968.node (([raw20ChunkNode2969]++((raw20Word24Context2968.runTrees raw20RunJobs15)++[raw20ChunkNode3431]))++(([raw20ChunkNode3536]++(raw20Word24Context2968.runTrees raw20RunJobs16))++([raw20ChunkNode3935]++[raw20ChunkNode4073])))
def raw20ChunkNode2967 : AssignmentTree 48 := raw20Word24Context2967.node [raw20ChunkNode2968]
def raw20ChunkNode2966 : AssignmentTree 48 := raw20Word24Context2966.node ([raw20ChunkNode2967]++(raw20Word24Context2966.runTrees raw20RunJobs14))
def raw20ChunkNode1538 : AssignmentTree 48 := raw20Word24Context1538.node (raw20Word24Context1538.runTrees raw20RunJobs13)
def raw20ChunkNode1537 : AssignmentTree 48 := raw20Word24Context1537.node [raw20ChunkNode1538]
def raw20ChunkNode1376 : AssignmentTree 48 := raw20Word24Context1376.node (raw20Word24Context1376.runTrees raw20RunJobs12)
def raw20ChunkNode1375 : AssignmentTree 48 := raw20Word24Context1375.node [raw20ChunkNode1376]
def raw20ChunkNode1245 : AssignmentTree 48 := raw20Word24Context1245.node (raw20Word24Context1245.runTrees raw20RunJobs11)
def raw20ChunkNode1244 : AssignmentTree 48 := raw20Word24Context1244.node [raw20ChunkNode1245]
def raw20ChunkNode1163 : AssignmentTree 48 := raw20Word24Context1163.node (raw20Word24Context1163.runTrees raw20RunJobs10)
def raw20ChunkNode1162 : AssignmentTree 48 := raw20Word24Context1162.node [raw20ChunkNode1163]
def raw20ChunkNode950 : AssignmentTree 48 := raw20Word24Context950.node (raw20Word24Context950.runTrees raw20RunJobs9)
def raw20ChunkNode949 : AssignmentTree 48 := raw20Word24Context949.node [raw20ChunkNode950]
def raw20ChunkNode833 : AssignmentTree 48 := raw20Word24Context833.node (raw20Word24Context833.runTrees raw20RunJobs8)
def raw20ChunkNode832 : AssignmentTree 48 := raw20Word24Context832.node [raw20ChunkNode833]
def raw20ChunkNode343 : AssignmentTree 48 := raw20Word24Context343.node (raw20Word24Context343.runTrees raw20RunJobs7)
def raw20ChunkNode342 : AssignmentTree 48 := raw20Word24Context342.node [raw20ChunkNode343]
def raw20ChunkNode25 : AssignmentTree 48 := raw20Word24Context25.node (raw20Word24Context25.runTrees raw20RunJobs6)
def raw20ChunkNode24 : AssignmentTree 48 := raw20Word24Context24.node [raw20ChunkNode25]
def raw20ChunkNode23 : AssignmentTree 48 := raw20Word24Context23.node ((([raw20ChunkNode24]++(raw20Word24Context23.runTrees raw20RunJobs4))++([raw20ChunkNode342]++((raw20Word24Context23.runTrees raw20RunJobs5)++[raw20ChunkNode832])))++(([raw20ChunkNode949]++[raw20ChunkNode1162])++([raw20ChunkNode1244]++([raw20ChunkNode1375]++[raw20ChunkNode1537]))))
def raw20ChunkNode2 : AssignmentTree 48 := raw20Word24Context2.node ((raw20Word24Context2.runTrees raw20RunJobs2)++([raw20ChunkNode23]++(raw20Word24Context2.runTrees raw20RunJobs3)))
def raw20ChunkNode1 : AssignmentTree 48 := raw20Word24Context1.node ([raw20ChunkNode2]++(raw20Word24Context1.runTrees raw20RunJobs1))
def raw20ChunkNode0 : AssignmentTree 48 := raw20Word24Context0.node ([raw20ChunkNode1]++([raw20ChunkNode2966]++(raw20Word24Context0.runTrees raw20RunJobs0)))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_root_eq : raw20ChunkNode0.assignment=raw20ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_0 : raw20Word24Context0.c raw20ChunkNode0.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_1 : raw20Word24Context1.c raw20ChunkNode1.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_2 : raw20Word24Context2.c raw20ChunkNode2.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_23 : raw20Word24Context23.c raw20ChunkNode23.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_24 : raw20Word24Context24.c raw20ChunkNode24.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_25 : raw20Word24Context25.c raw20ChunkNode25.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_342 : raw20Word24Context342.c raw20ChunkNode342.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_343 : raw20Word24Context343.c raw20ChunkNode343.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_832 : raw20Word24Context832.c raw20ChunkNode832.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_833 : raw20Word24Context833.c raw20ChunkNode833.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_949 : raw20Word24Context949.c raw20ChunkNode949.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_950 : raw20Word24Context950.c raw20ChunkNode950.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_1162 : raw20Word24Context1162.c raw20ChunkNode1162.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_1163 : raw20Word24Context1163.c raw20ChunkNode1163.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_1244 : raw20Word24Context1244.c raw20ChunkNode1244.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_1245 : raw20Word24Context1245.c raw20ChunkNode1245.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_1375 : raw20Word24Context1375.c raw20ChunkNode1375.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_1376 : raw20Word24Context1376.c raw20ChunkNode1376.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_1537 : raw20Word24Context1537.c raw20ChunkNode1537.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_1538 : raw20Word24Context1538.c raw20ChunkNode1538.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_2966 : raw20Word24Context2966.c raw20ChunkNode2966.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_2967 : raw20Word24Context2967.c raw20ChunkNode2967.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_2968 : raw20Word24Context2968.c raw20ChunkNode2968.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_2969 : raw20Word24Context2969.c raw20ChunkNode2969.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_2970 : raw20Word24Context2970.c raw20ChunkNode2970.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_3431 : raw20Word24Context3431.c raw20ChunkNode3431.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_3432 : raw20Word24Context3432.c raw20ChunkNode3432.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_3536 : raw20Word24Context3536.c raw20ChunkNode3536.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_3537 : raw20Word24Context3537.c raw20ChunkNode3537.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_3935 : raw20Word24Context3935.c raw20ChunkNode3935.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_3936 : raw20Word24Context3936.c raw20ChunkNode3936.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_4073 : raw20Word24Context4073.c raw20ChunkNode4073.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_chunk_children_4074 : raw20Word24Context4074.c raw20ChunkNode4074.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_0 : ∀i : Fin 1,raw20Word24Context0.check (raw20RunJobs0 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_1 : ∀i : Fin 17,raw20Word24Context1.check (raw20RunJobs1 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_2 : ∀i : Fin 1,raw20Word24Context2.check (raw20RunJobs2 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_3 : ∀i : Fin 1,raw20Word24Context2.check (raw20RunJobs3 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_4 : ∀i : Fin 1,raw20Word24Context23.check (raw20RunJobs4 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_5 : ∀i : Fin 6,raw20Word24Context23.check (raw20RunJobs5 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_6 : ∀i : Fin 5,raw20Word24Context25.check (raw20RunJobs6 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_7 : ∀i : Fin 2,raw20Word24Context343.check (raw20RunJobs7 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_8 : ∀i : Fin 2,raw20Word24Context833.check (raw20RunJobs8 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_9 : ∀i : Fin 2,raw20Word24Context950.check (raw20RunJobs9 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_10 : ∀i : Fin 2,raw20Word24Context1163.check (raw20RunJobs10 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_11 : ∀i : Fin 2,raw20Word24Context1245.check (raw20RunJobs11 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_12 : ∀i : Fin 3,raw20Word24Context1376.check (raw20RunJobs12 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_13 : ∀i : Fin 2,raw20Word24Context1538.check (raw20RunJobs13 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_14 : ∀i : Fin 8,raw20Word24Context2966.check (raw20RunJobs14 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_15 : ∀i : Fin 5,raw20Word24Context2968.check (raw20RunJobs15 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_16 : ∀i : Fin 2,raw20Word24Context2968.check (raw20RunJobs16 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_17 : ∀i : Fin 3,raw20Word24Context2970.check (raw20RunJobs17 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_18 : ∀i : Fin 2,raw20Word24Context3432.check (raw20RunJobs18 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_19 : ∀i : Fin 2,raw20Word24Context3537.check (raw20RunJobs19 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_20 : ∀i : Fin 3,raw20Word24Context3936.check (raw20RunJobs20 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw20_run_checked_21 : ∀i : Fin 2,raw20Word24Context4074.check (raw20RunJobs21 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw20_chunk_evidence_4074 : raw20Word24Context4074.E raw20ChunkNode4074 :=
  PatternContext.step (ctx:=raw20Word24Context4074) raw20_chunk_children_4074 (raw20Word24Context4074.runEvidence raw20_run_checked_21)
theorem raw20_chunk_evidence_4073 : raw20Word24Context4073.E raw20ChunkNode4073 :=
  PatternContext.step (ctx:=raw20Word24Context4073) raw20_chunk_children_4073 (refinementEvidence_singleton raw20_chunk_evidence_4074)
theorem raw20_chunk_evidence_3936 : raw20Word24Context3936.E raw20ChunkNode3936 :=
  PatternContext.step (ctx:=raw20Word24Context3936) raw20_chunk_children_3936 (raw20Word24Context3936.runEvidence raw20_run_checked_20)
theorem raw20_chunk_evidence_3935 : raw20Word24Context3935.E raw20ChunkNode3935 :=
  PatternContext.step (ctx:=raw20Word24Context3935) raw20_chunk_children_3935 (refinementEvidence_singleton raw20_chunk_evidence_3936)
theorem raw20_chunk_evidence_3537 : raw20Word24Context3537.E raw20ChunkNode3537 :=
  PatternContext.step (ctx:=raw20Word24Context3537) raw20_chunk_children_3537 (raw20Word24Context3537.runEvidence raw20_run_checked_19)
theorem raw20_chunk_evidence_3536 : raw20Word24Context3536.E raw20ChunkNode3536 :=
  PatternContext.step (ctx:=raw20Word24Context3536) raw20_chunk_children_3536 (refinementEvidence_singleton raw20_chunk_evidence_3537)
theorem raw20_chunk_evidence_3432 : raw20Word24Context3432.E raw20ChunkNode3432 :=
  PatternContext.step (ctx:=raw20Word24Context3432) raw20_chunk_children_3432 (raw20Word24Context3432.runEvidence raw20_run_checked_18)
theorem raw20_chunk_evidence_3431 : raw20Word24Context3431.E raw20ChunkNode3431 :=
  PatternContext.step (ctx:=raw20Word24Context3431) raw20_chunk_children_3431 (refinementEvidence_singleton raw20_chunk_evidence_3432)
theorem raw20_chunk_evidence_2970 : raw20Word24Context2970.E raw20ChunkNode2970 :=
  PatternContext.step (ctx:=raw20Word24Context2970) raw20_chunk_children_2970 (raw20Word24Context2970.runEvidence raw20_run_checked_17)
theorem raw20_chunk_evidence_2969 : raw20Word24Context2969.E raw20ChunkNode2969 :=
  PatternContext.step (ctx:=raw20Word24Context2969) raw20_chunk_children_2969 (refinementEvidence_singleton raw20_chunk_evidence_2970)
theorem raw20_chunk_evidence_2968 : raw20Word24Context2968.E raw20ChunkNode2968 :=
  PatternContext.step (ctx:=raw20Word24Context2968) raw20_chunk_children_2968 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2969) (refinementEvidence_append (raw20Word24Context2968.runEvidence raw20_run_checked_15) (refinementEvidence_singleton raw20_chunk_evidence_3431))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3536) (raw20Word24Context2968.runEvidence raw20_run_checked_16)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_3935) (refinementEvidence_singleton raw20_chunk_evidence_4073))))
theorem raw20_chunk_evidence_2967 : raw20Word24Context2967.E raw20ChunkNode2967 :=
  PatternContext.step (ctx:=raw20Word24Context2967) raw20_chunk_children_2967 (refinementEvidence_singleton raw20_chunk_evidence_2968)
theorem raw20_chunk_evidence_2966 : raw20Word24Context2966.E raw20ChunkNode2966 :=
  PatternContext.step (ctx:=raw20Word24Context2966) raw20_chunk_children_2966 (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2967) (raw20Word24Context2966.runEvidence raw20_run_checked_14))
theorem raw20_chunk_evidence_1538 : raw20Word24Context1538.E raw20ChunkNode1538 :=
  PatternContext.step (ctx:=raw20Word24Context1538) raw20_chunk_children_1538 (raw20Word24Context1538.runEvidence raw20_run_checked_13)
theorem raw20_chunk_evidence_1537 : raw20Word24Context1537.E raw20ChunkNode1537 :=
  PatternContext.step (ctx:=raw20Word24Context1537) raw20_chunk_children_1537 (refinementEvidence_singleton raw20_chunk_evidence_1538)
theorem raw20_chunk_evidence_1376 : raw20Word24Context1376.E raw20ChunkNode1376 :=
  PatternContext.step (ctx:=raw20Word24Context1376) raw20_chunk_children_1376 (raw20Word24Context1376.runEvidence raw20_run_checked_12)
theorem raw20_chunk_evidence_1375 : raw20Word24Context1375.E raw20ChunkNode1375 :=
  PatternContext.step (ctx:=raw20Word24Context1375) raw20_chunk_children_1375 (refinementEvidence_singleton raw20_chunk_evidence_1376)
theorem raw20_chunk_evidence_1245 : raw20Word24Context1245.E raw20ChunkNode1245 :=
  PatternContext.step (ctx:=raw20Word24Context1245) raw20_chunk_children_1245 (raw20Word24Context1245.runEvidence raw20_run_checked_11)
theorem raw20_chunk_evidence_1244 : raw20Word24Context1244.E raw20ChunkNode1244 :=
  PatternContext.step (ctx:=raw20Word24Context1244) raw20_chunk_children_1244 (refinementEvidence_singleton raw20_chunk_evidence_1245)
theorem raw20_chunk_evidence_1163 : raw20Word24Context1163.E raw20ChunkNode1163 :=
  PatternContext.step (ctx:=raw20Word24Context1163) raw20_chunk_children_1163 (raw20Word24Context1163.runEvidence raw20_run_checked_10)
theorem raw20_chunk_evidence_1162 : raw20Word24Context1162.E raw20ChunkNode1162 :=
  PatternContext.step (ctx:=raw20Word24Context1162) raw20_chunk_children_1162 (refinementEvidence_singleton raw20_chunk_evidence_1163)
theorem raw20_chunk_evidence_950 : raw20Word24Context950.E raw20ChunkNode950 :=
  PatternContext.step (ctx:=raw20Word24Context950) raw20_chunk_children_950 (raw20Word24Context950.runEvidence raw20_run_checked_9)
theorem raw20_chunk_evidence_949 : raw20Word24Context949.E raw20ChunkNode949 :=
  PatternContext.step (ctx:=raw20Word24Context949) raw20_chunk_children_949 (refinementEvidence_singleton raw20_chunk_evidence_950)
theorem raw20_chunk_evidence_833 : raw20Word24Context833.E raw20ChunkNode833 :=
  PatternContext.step (ctx:=raw20Word24Context833) raw20_chunk_children_833 (raw20Word24Context833.runEvidence raw20_run_checked_8)
theorem raw20_chunk_evidence_832 : raw20Word24Context832.E raw20ChunkNode832 :=
  PatternContext.step (ctx:=raw20Word24Context832) raw20_chunk_children_832 (refinementEvidence_singleton raw20_chunk_evidence_833)
theorem raw20_chunk_evidence_343 : raw20Word24Context343.E raw20ChunkNode343 :=
  PatternContext.step (ctx:=raw20Word24Context343) raw20_chunk_children_343 (raw20Word24Context343.runEvidence raw20_run_checked_7)
theorem raw20_chunk_evidence_342 : raw20Word24Context342.E raw20ChunkNode342 :=
  PatternContext.step (ctx:=raw20Word24Context342) raw20_chunk_children_342 (refinementEvidence_singleton raw20_chunk_evidence_343)
theorem raw20_chunk_evidence_25 : raw20Word24Context25.E raw20ChunkNode25 :=
  PatternContext.step (ctx:=raw20Word24Context25) raw20_chunk_children_25 (raw20Word24Context25.runEvidence raw20_run_checked_6)
theorem raw20_chunk_evidence_24 : raw20Word24Context24.E raw20ChunkNode24 :=
  PatternContext.step (ctx:=raw20Word24Context24) raw20_chunk_children_24 (refinementEvidence_singleton raw20_chunk_evidence_25)
theorem raw20_chunk_evidence_23 : raw20Word24Context23.E raw20ChunkNode23 :=
  PatternContext.step (ctx:=raw20Word24Context23) raw20_chunk_children_23 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_24) (raw20Word24Context23.runEvidence raw20_run_checked_4)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_342) (refinementEvidence_append (raw20Word24Context23.runEvidence raw20_run_checked_5) (refinementEvidence_singleton raw20_chunk_evidence_832)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_949) (refinementEvidence_singleton raw20_chunk_evidence_1162)) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1244) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1375) (refinementEvidence_singleton raw20_chunk_evidence_1537)))))
theorem raw20_chunk_evidence_2 : raw20Word24Context2.E raw20ChunkNode2 :=
  PatternContext.step (ctx:=raw20Word24Context2) raw20_chunk_children_2 (refinementEvidence_append (raw20Word24Context2.runEvidence raw20_run_checked_2) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_23) (raw20Word24Context2.runEvidence raw20_run_checked_3)))
theorem raw20_chunk_evidence_1 : raw20Word24Context1.E raw20ChunkNode1 :=
  PatternContext.step (ctx:=raw20Word24Context1) raw20_chunk_children_1 (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2) (raw20Word24Context1.runEvidence raw20_run_checked_1))
theorem raw20_chunk_evidence_0 : raw20Word24Context0.E raw20ChunkNode0 :=
  PatternContext.step (ctx:=raw20Word24Context0) raw20_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw20_chunk_evidence_2966) (raw20Word24Context0.runEvidence raw20_run_checked_0)))
theorem raw20_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch20.target.vertexCount rawPatch20.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw20ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw20EdgeValues raw20ChunkTargets raw20ChunkPrune raw20ChunkSupport0 raw20ChunkPlan0 raw20ChunkNode0 := raw20_chunk_evidence_0
  rw [←raw20_edge_values] at hcert
  exact rawPatch_transition_of_parityArcEvidence avoid cover rawPatch20 rawPatch20_positive
    raw20FastOracle raw20CompactLengthOracle
    raw20_fast_oracle_valid raw20_compact_length_summary
    raw20ChunkTargets raw20ChunkSupport0 raw20ChunkPlan0 raw20ChunkNode0
    raw20_chunk_root_support raw20_chunk_root_eq raw20_chunk_plan_valid raw20_chunk_plan_faces hcert f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw20NextTargets : List NextTarget := raw20ChunkTargets
theorem raw20_transition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch20.target.vertexCount rawPatch20.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw20NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  raw20_chunked_transition avoid cover f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
abbrev raw21EdgeValues : List (ℕ×ℕ) := rawPatch21.target.edges
theorem raw21_edge_values : rawPatch21.target.edges=raw21EdgeValues := rfl
def raw21ChunkTargets : List NextTarget := []
def raw21ChunkPrune : PartialState (Fin 51) → Bool :=
  parityArcPrune (patchParityAnchor rawPatch21 rawPatch21_positive) raw21CompactLengthOracle
def raw21ChunkRoot : Fin 12 → Option (Fin 51) := patchRootAssignment rawPatch21 rawPatch21_positive
def raw21ChunkSupport0 : Finset (Fin 51) := {4,5,43}
def raw21ChunkSupport1 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,43}
def raw21ChunkSupport2 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,43}
def raw21ChunkSupport3 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,43}
def raw21ChunkSupport4 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,43}
def raw21ChunkSupport5 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,43}
def raw21ChunkSupport6 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,43}
def raw21ChunkSupport7 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,43}
def raw21ChunkSupport8 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43}
def raw21ChunkSupport9 : Finset (Fin 51) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50}
def raw21ChunkFace0 : Fin 12 → Fin 51 := ![0,1,2,3,4,5,6,7,8,9,10,11]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_face0_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [0,1,2,3,4,5,6,7,8,9,10,11]=raw21ChunkFace0 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [0,1,2,3,4,5,6,7,8,9,10,11] i).val=(raw21ChunkFace0 i).val) i
def raw21ChunkRefFace0 : RefinementFace 51 :=
  ⟨{0,1,2,3,4,5,6,7,8,9,10,11},raw21ChunkSupport1,raw21ChunkFace0⟩
def raw21ChunkFace1 : Fin 12 → Fin 51 := ![0,1,2,12,13,14,15,16,17,18,19,20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_face1_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [0,1,2,12,13,14,15,16,17,18,19,20]=raw21ChunkFace1 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [0,1,2,12,13,14,15,16,17,18,19,20] i).val=(raw21ChunkFace1 i).val) i
def raw21ChunkRefFace1 : RefinementFace 51 :=
  ⟨{0,1,2,12,13,14,15,16,17,18,19,20},raw21ChunkSupport2,raw21ChunkFace1⟩
def raw21ChunkFace2 : Fin 12 → Fin 51 := ![0,1,21,22,23,24,25,7,8,9,10,11]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_face2_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [0,1,21,22,23,24,25,7,8,9,10,11]=raw21ChunkFace2 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [0,1,21,22,23,24,25,7,8,9,10,11] i).val=(raw21ChunkFace2 i).val) i
def raw21ChunkRefFace2 : RefinementFace 51 :=
  ⟨{0,1,7,8,9,10,11,21,22,23,24,25},raw21ChunkSupport3,raw21ChunkFace2⟩
def raw21ChunkFace3 : Fin 12 → Fin 51 := ![0,1,21,26,27,28,29,16,17,18,19,20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_face3_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [0,1,21,26,27,28,29,16,17,18,19,20]=raw21ChunkFace3 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [0,1,21,26,27,28,29,16,17,18,19,20] i).val=(raw21ChunkFace3 i).val) i
def raw21ChunkRefFace3 : RefinementFace 51 :=
  ⟨{0,1,16,17,18,19,20,21,26,27,28,29},raw21ChunkSupport4,raw21ChunkFace3⟩
def raw21ChunkFace4 : Fin 12 → Fin 51 := ![0,11,10,36,35,34,33,32,31,30,19,20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_face4_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [0,11,10,36,35,34,33,32,31,30,19,20]=raw21ChunkFace4 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [0,11,10,36,35,34,33,32,31,30,19,20] i).val=(raw21ChunkFace4 i).val) i
def raw21ChunkRefFace4 : RefinementFace 51 :=
  ⟨{0,10,11,19,20,30,31,32,33,34,35,36},raw21ChunkSupport5,raw21ChunkFace4⟩
def raw21ChunkFace5 : Fin 12 → Fin 51 := ![1,2,3,4,5,6,7,25,24,23,22,21]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_face5_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [1,2,3,4,5,6,7,25,24,23,22,21]=raw21ChunkFace5 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [1,2,3,4,5,6,7,25,24,23,22,21] i).val=(raw21ChunkFace5 i).val) i
def raw21ChunkRefFace5 : RefinementFace 51 :=
  ⟨{1,2,3,4,5,6,7,21,22,23,24,25},raw21ChunkSupport6,raw21ChunkFace5⟩
def raw21ChunkFace6 : Fin 12 → Fin 51 := ![1,2,12,13,14,15,16,29,28,27,26,21]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_face6_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [1,2,12,13,14,15,16,29,28,27,26,21]=raw21ChunkFace6 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [1,2,12,13,14,15,16,29,28,27,26,21] i).val=(raw21ChunkFace6 i).val) i
def raw21ChunkRefFace6 : RefinementFace 51 :=
  ⟨{1,2,12,13,14,15,16,21,26,27,28,29},raw21ChunkSupport7,raw21ChunkFace6⟩
def raw21ChunkFace7 : Fin 12 → Fin 51 := ![2,3,4,43,42,41,40,39,38,37,13,12]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_face7_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [2,3,4,43,42,41,40,39,38,37,13,12]=raw21ChunkFace7 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [2,3,4,43,42,41,40,39,38,37,13,12] i).val=(raw21ChunkFace7 i).val) i
def raw21ChunkRefFace7 : RefinementFace 51 :=
  ⟨{2,3,4,12,13,37,38,39,40,41,42,43},raw21ChunkSupport8,raw21ChunkFace7⟩
def raw21ChunkFace8 : Fin 12 → Fin 51 := ![21,22,23,50,49,48,47,46,45,44,27,26]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_face8_eq :
    patchFaceFunction rawPatch21 rawPatch21_positive [21,22,23,50,49,48,47,46,45,44,27,26]=raw21ChunkFace8 := by
  funext i
  apply Fin.ext
  exact (by decide +kernel : ∀i : Fin 12,
    (patchFaceFunction rawPatch21 rawPatch21_positive [21,22,23,50,49,48,47,46,45,44,27,26] i).val=(raw21ChunkFace8 i).val) i
def raw21ChunkRefFace8 : RefinementFace 51 :=
  ⟨{21,22,23,26,27,44,45,46,47,48,49,50},raw21ChunkSupport9,raw21ChunkFace8⟩
def raw21ChunkPlan9 : List (RefinementFace 51) := []
def raw21ChunkPlan8 : List (RefinementFace 51) := raw21ChunkRefFace8::raw21ChunkPlan9
def raw21ChunkPlan7 : List (RefinementFace 51) := raw21ChunkRefFace7::raw21ChunkPlan8
def raw21ChunkPlan6 : List (RefinementFace 51) := raw21ChunkRefFace6::raw21ChunkPlan7
def raw21ChunkPlan5 : List (RefinementFace 51) := raw21ChunkRefFace5::raw21ChunkPlan6
def raw21ChunkPlan4 : List (RefinementFace 51) := raw21ChunkRefFace4::raw21ChunkPlan5
def raw21ChunkPlan3 : List (RefinementFace 51) := raw21ChunkRefFace3::raw21ChunkPlan4
def raw21ChunkPlan2 : List (RefinementFace 51) := raw21ChunkRefFace2::raw21ChunkPlan3
def raw21ChunkPlan1 : List (RefinementFace 51) := raw21ChunkRefFace1::raw21ChunkPlan2
def raw21ChunkPlan0 : List (RefinementFace 51) := raw21ChunkRefFace0::raw21ChunkPlan1
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_root_support :
    raw21ChunkSupport0=assignmentSupport raw21ChunkRoot := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_plan_valid : SupportPlanValid raw21ChunkSupport0 raw21ChunkPlan0 := by
  decide +kernel
theorem raw21_chunk_plan_faces :
    raw21ChunkPlan0.map RefinementFace.face=patchFaceFunctions rawPatch21 rawPatch21_positive := by
  change [raw21ChunkFace0,raw21ChunkFace1,raw21ChunkFace2,raw21ChunkFace3,raw21ChunkFace4,raw21ChunkFace5,raw21ChunkFace6,raw21ChunkFace7,raw21ChunkFace8] = [patchFaceFunction rawPatch21 rawPatch21_positive [0,1,2,3,4,5,6,7,8,9,10,11],patchFaceFunction rawPatch21 rawPatch21_positive [0,1,2,12,13,14,15,16,17,18,19,20],patchFaceFunction rawPatch21 rawPatch21_positive [0,1,21,22,23,24,25,7,8,9,10,11],patchFaceFunction rawPatch21 rawPatch21_positive [0,1,21,26,27,28,29,16,17,18,19,20],patchFaceFunction rawPatch21 rawPatch21_positive [0,11,10,36,35,34,33,32,31,30,19,20],patchFaceFunction rawPatch21 rawPatch21_positive [1,2,3,4,5,6,7,25,24,23,22,21],patchFaceFunction rawPatch21 rawPatch21_positive [1,2,12,13,14,15,16,29,28,27,26,21],patchFaceFunction rawPatch21 rawPatch21_positive [2,3,4,43,42,41,40,39,38,37,13,12],patchFaceFunction rawPatch21 rawPatch21_positive [21,22,23,50,49,48,47,46,45,44,27,26]]
  simp only [raw21_chunk_face0_eq,raw21_chunk_face1_eq,raw21_chunk_face2_eq,raw21_chunk_face3_eq,raw21_chunk_face4_eq,raw21_chunk_face5_eq,raw21_chunk_face6_eq,raw21_chunk_face7_eq,raw21_chunk_face8_eq]
  rfl
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw21Word24Stage : HybridStage 51 := ⟨raw21EdgeValues,raw21ChunkTargets,cachedFoldLeaf (n:=51) raw21PooledWords raw21ChunkTargets raw21EdgeValues,(fun _ _ _ h => cachedFoldLeaf_sound raw21_pool_checked h),raw21ChunkPrune,10,(foldParityCandidates (cachedFoldLeaf raw21PooledWords raw21ChunkTargets raw21EdgeValues) (patchParityAnchor rawPatch21 rawPatch21_positive) raw21CompactLengthOracle),(foldParityCandidates_eq (cachedFoldLeaf raw21PooledWords raw21ChunkTargets raw21EdgeValues) (patchParityAnchor rawPatch21 rawPatch21_positive) raw21CompactLengthOracle)⟩
def raw21Word24Context0 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport0,raw21ChunkRefFace0,raw21ChunkPlan1,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context1 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport1,raw21ChunkRefFace1,raw21ChunkPlan2,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context2 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport2,raw21ChunkRefFace2,raw21ChunkPlan3,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context3 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport3,raw21ChunkRefFace3,raw21ChunkPlan4,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context4 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport4,raw21ChunkRefFace4,raw21ChunkPlan5,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context5 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context6 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context7 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context8 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0xfffffffffffffeb105⟩
def raw21Word24Context86 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0xffffffffffffaab105⟩
def raw21Word24Context169 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xffffffffffe086b105⟩
def raw21Word24Context170 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xffffffffffe086b105⟩
def raw21Word24Context171 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xffffffffffe086b105⟩
def raw21Word24Context172 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0xffffffffffe086b105⟩
def raw21Word24Context271 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xffffffffffe286b105⟩
def raw21Word24Context272 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xffffffffffe286b105⟩
def raw21Word24Context273 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xffffffffffe286b105⟩
def raw21Word24Context274 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0xffffffffffe286b105⟩
def raw21Word24Context373 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfffffffff862feb105⟩
def raw21Word24Context374 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfffffffff862feb105⟩
def raw21Word24Context375 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfffffffff862feb105⟩
def raw21Word24Context517 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfffffffff8e2feb105⟩
def raw21Word24Context518 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfffffffff8e2feb105⟩
def raw21Word24Context519 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfffffffff8e2feb105⟩
def raw21Word24Context859 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfffffffff7e0feb105⟩
def raw21Word24Context860 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfffffffff7e0feb105⟩
def raw21Word24Context861 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfffffffff7e0feb105⟩
def raw21Word24Context957 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfffffffff860feb105⟩
def raw21Word24Context958 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfffffffff860feb105⟩
def raw21Word24Context959 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfffffffff860feb105⟩
def raw21Word24Context2469 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xffffe087fffffeb105⟩
def raw21Word24Context2470 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xffffe087fffffeb105⟩
def raw21Word24Context2471 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xffffe087fffffeb105⟩
def raw21Word24Context2528 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfff7e087fffffeb105⟩
def raw21Word24Context2529 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfff7e087fffffeb105⟩
def raw21Word24Context2530 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfff7e087fffffeb105⟩
def raw21Word24Context2583 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xffffe287fffffeb105⟩
def raw21Word24Context2584 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xffffe287fffffeb105⟩
def raw21Word24Context2585 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xffffe287fffffeb105⟩
def raw21Word24Context2909 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfff862fffffffeb105⟩
def raw21Word24Context2910 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfff862fffffffeb105⟩
def raw21Word24Context2911 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfff862fffffffeb105⟩
def raw21Word24Context2998 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfe0862fffffffeb105⟩
def raw21Word24Context2999 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfe0862fffffffeb105⟩
def raw21Word24Context3000 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfe0862fffffffeb105⟩
def raw21Word24Context3180 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfff7e0fffffffeb105⟩
def raw21Word24Context3181 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfff7e0fffffffeb105⟩
def raw21Word24Context3182 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfff7e0fffffffeb105⟩
def raw21Word24Context3269 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfff860fffffffeb105⟩
def raw21Word24Context3270 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfff860fffffffeb105⟩
def raw21Word24Context3271 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfff860fffffffeb105⟩
def raw21Word24Context3519 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfe087ffffffffeb105⟩
def raw21Word24Context3520 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfe087ffffffffeb105⟩
def raw21Word24Context3521 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfe087ffffffffeb105⟩
def raw21Word24Context3522 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0xfe087ffffffffeb105⟩
def raw21Word24Context3585 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0xfe087fffffffaab105⟩
def raw21Word24Context3646 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0xfe07fffffffffeb105⟩
def raw21Word24Context3647 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0xfe07fffffffffeb105⟩
def raw21Word24Context3648 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0xfe07fffffffffeb105⟩
def raw21Word24Context3649 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0xfe07fffffffffeb105⟩
def raw21Word24Context3705 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0xfe07ffffffffaab105⟩
def raw21Word24Context4517 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport1,raw21ChunkRefFace1,raw21ChunkPlan2,packedAssignment 0x1bfffffffffffeb105⟩
def raw21Word24Context4518 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport2,raw21ChunkRefFace2,raw21ChunkPlan3,packedAssignment 0x1bfffffffffffeb105⟩
def raw21Word24Context4519 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport3,raw21ChunkRefFace3,raw21ChunkPlan4,packedAssignment 0x1bfffffffffffeb105⟩
def raw21Word24Context4520 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport4,raw21ChunkRefFace4,raw21ChunkPlan5,packedAssignment 0x1bfffffffffffeb105⟩
def raw21Word24Context4521 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0x1bfffffffffffeb105⟩
def raw21Word24Context4522 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0x1bfffffffffffeb105⟩
def raw21Word24Context4523 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0x1bfffffffffffeb105⟩
def raw21Word24Context4524 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport8,raw21ChunkRefFace8,raw21ChunkPlan9,packedAssignment 0x1bfffffffffffeb105⟩
def raw21Word24Context5789 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport5,raw21ChunkRefFace5,raw21ChunkPlan6,packedAssignment 0x1bf7e0fffffffeb105⟩
def raw21Word24Context5790 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport6,raw21ChunkRefFace6,raw21ChunkPlan7,packedAssignment 0x1bf7e0fffffffeb105⟩
def raw21Word24Context5791 : PatternContext 51 := ⟨raw21Word24Stage,raw21ChunkSupport7,raw21ChunkRefFace7,raw21ChunkPlan8,packedAssignment 0x1bf7e0fffffffeb105⟩
def raw21RunJobs0 : Fin 1 → List ℕ := ![[0x23a]]
def raw21RunJobs1 : Fin 6 → List ℕ := ![[0x8be2f0a82a0a82a188621886206c1b541503999,0xc03188623681e199a,0x2b4ad099c,0x310c4099d],[0x791e409db,0x1dc,0x310c409de,0xc0300cb32ccda0781e21e7,0xb379deb0dea,0x1eb],[0x40902408c7330cd360d134cd92a1d,0x40100400c7330cd360d134cd92a1e],[0xfc3f0fc3f0fc3f1a29,0x8c2308c2308c231a2c,0x98a3288272c4b20e43f0fc3f0fc3f3238],[0x98a3288272c4b20e42208822088223239,0x40501405a16f1db1a6b],[0x2a0a82a0a82a0a8ac2b0ac8c2318d0220882208822088220882208822088220882208822767a]]
def raw21RunJobs2 : Fin 1 → List ℕ := ![[0x211,0x212,0x25f]]
def raw21RunJobs3 : Fin 4 → List ℕ := ![[0x14056adca6adcad28731cdf2d244310ee33990,0x14050ac630ac631991,0xad2b4ad0dcf],[0x2bcb0318c62bcaf2c0b021d2,0x902409024090240902409024090243211],[0x3823040231bc231b82308c2308c233212,0x902409024090241a20],[0x7c8cc7c1f34b1f07c1f00e08d0340c1008d0310c2310c231cc433c02310c738b8f08c823765f]]
def raw21RunJobs4 : Fin 1 → List ℕ := ![[0x3e8fe3e104431083f110429164511e4191a4392047124449224a1184992a60fe]]
def raw21RunJobs5 : Fin 1 → List ℕ := ![[0x3ecff3e505435093f51142d174551f41d1b43d214752544d234a51949d2b6101]]
def raw21RunJobs6 : Fin 1 → List ℕ := ![[0x1d87a1d07d214811e08920c8d22c911fc8f21c93110761e8741f48520478224832348b2447f23c8724c448940]]
def raw21RunJobs7 : Fin 1 → List ℕ := ![[0x401004010040100401004010b301bb4c2b06edb3802b381f55143]]
def raw21RunJobs8 : Fin 1 → List ℕ := ![[0x380e0380e0380e0380e0380eb2c1b0b02b06c2c0b02b0b02c514c]]
def raw21RunJobs9 : Fin 24 → List ℕ := ![[0x1dc7b1d47e218821e48a2108e230922009022094114771ec751f88620879228842388c248802408825045894f],[0x1dc7b1d47e218821e48a2108e230922009022094114771ec751f88620879228842388c248802408825045114459181],[0x15c5b1585c1785d1685f0605716c561705e1745a17c18060185182],[0x1204812048120481204812048124491244912449124491267d9d8495984],[0x1d87a1d07d214811e08920c8d22c911fc8f21c93110761e8741f48520478224832348b2447f23c8724c4411044918d],[0x5281b0a4290a0287954a06c290a4280a03c0b9e5418e],[0x1dc7b1d47e218821e48a2108e230922009022094114771ec751f88620879228842388c248802408825045114459190],[0x52c1b0ec3b0e83abb94b06c3b0ec3a0e83c0baea4191],[0x98260982609826098260982609c2709c2709c2709c2709ca3288275999],[0x1d87a1d07d214811e08920c8d22c911fc8f21c93110761e8741f48520478224832348b2447f23c8724c4411044919c],[0x15c5b1585c1785d1685f0605716c561705e1745a17c1806018519d],[0x1ac6b1ac6b1ac6bb0ac31ad4b06c3b0ec3a0e8e0380bab4af051c3],[0x154590280a028551640a0280a0280a31c4],[0x15c5b1585c1785d1685f06018060180605716c561705e1745a17c180601806018060180601879cf],[0x15058024090240902454160090240902409024090240949d0],[0x1a4691a4691a4698f63891e421a46a1a86a1a86a1aa89a1293a3a7ea06779e86a69d2],[0xdc370dc370dc37324c832cca0dc380e0380e0380e0d5350d7358d0348ce33c3869db],[0xdcc9320cb328370e0d5350d7358d0348ce33c3841dc],[0x15c5b1585c1785d1685f06018060180605716c561705e1745a17c180601806018060180601879de],[0x154590280a0280a028551640a0280a0280a0280a0280a49df],[0xe4390e4390e4392c4b20e54a06c290a4280a1e97a9e8799ec51ea],[0x15058024090245416009024090240931eb],[0x154590280a0280a0280a0280a0280a028551640a0280a0280a0280a0280a0280a0280a0280a7a11],[0xec3a0ec3a0e83d5254c0ec3d0f43b0e83b0e83a0f5495303b0f54cb3d49b343d6a12]]
def raw21RunJobs10 : Fin 3 → List ℕ := ![[0x3681e0781e0781e0781e0781e0781e3681e0781e0781e0781e0781e0781e0781e0781e7229],[0x1505802409024090240902409024090245416009024090240902409024090240902409024097a2c],[0xa4280a4280a03d290a50a43d0f4290a0290a0280f4a4294290f4a578ca47743d6a2d]]
def raw21RunJobs11 : Fin 2 → List ℕ := ![[0xc0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c038a7a],[0x1405014050140501405014050140501405014050140501405014050140501405014050140501405014058a7b]]
def raw21RunJobs12 : Fin 1 → List ℕ := ![[0x1b06ed40ac1bb56ed1c57]]
def raw21RunJobs13 : Fin 3 → List ℕ := ![[0x2f10400,0xba04b0,0x15104fe,0xba04bf,0x1520501,0x2e8053f,0xa70540,0x1520542,0x2e90543,0x151054b,0x155054c,0x155054e,0xa8054f,0xa80581,0x640582,0x2dd0584,0xa7058d,0x1f3058e,0xa80590,0x2eb0591,0x2dc0599,0xa7059c,0x64059d,0x1f405c3],[0x4f05c4,0x6405cf,0x4e05d0,0x2de05d2,0x1f105db,0x6305dc,0x6405de,0x4f05df,0x2e405ea,0x4e05eb,0x4f0611,0xe50612,0x4e061d,0x2b061e,0x4f0620,0x630629,0x4e062c,0xe5062d,0x2e0065f,0x1b0660,0x2b066b,0x2df066e,0x2b067a,0x1b067b],[0x1b06ad,0x1b06bc]]
def raw21RunJobs14 : Fin 2 → List ℕ := ![[0x2ef0400,0xe204f2,0xa70409,0x1520501,0xe2043c,0x15104fe,0xe10415,0xe1050d,0xa80448,0xa80581,0x640582,0x2d70584,0xa7058d,0x1f3058e,0xa80590,0x1f40591,0x2d60599,0xa7059c,0x64059d,0x2e205c3,0x4f05c4,0x6405cf,0x4e05d0,0x2d805d2],[0x1f005db,0x6305dc,0x6405de,0x4f05df,0x2e105ea,0x4e05eb,0x4f0611,0xe50612,0x4e061d,0x2b061e,0x4f0620,0x630629,0x4e062c,0xe5062d,0x2da065f,0x1b0660,0x2b066b,0x2d9066e,0x2b067a,0x1b067b,0x1b06ad,0x1b06bc]]
def raw21RunJobs15 : Fin 2 → List ℕ := ![[0x3e0400,0xb80445,0xb8044b,0xb8043c,0x6c0409,0x6c0457,0x6c0448,0x6c048a,0x6e0415,0x6e040c,0x6e044e,0x3e05c3,0x3e05c4,0xb605cf,0xb605d0,0xb605d2,0x7005db,0x7005dc,0x7005de,0x7005df,0x3e05ea,0x3e05eb,0x1e00611,0x1e00612],[0xb4061d,0xb4061e,0xb40620,0xdd0629,0xdd062c,0xdd062d,0x1de065f,0x1de0660,0x14e066b,0x14e066e,0x2b067a,0x1b067b,0x1b06ad,0x1b06bc]]
def raw21RunJobs16 : Fin 2 → List ℕ := ![[0x3e0400,0xb90445,0xb9044b,0xb9043c,0x6d0409,0x6d0457,0x6d0448,0x6d048a,0x6f0415,0x6f040c,0x6f044e,0x3e05c3,0x3e05c4,0xb705cf,0xb705d0,0xb705d2,0x7105db,0x7105dc,0x7105de,0x7105df,0x3e05ea,0x3e05eb,0x1e10611,0x1e10612],[0xb5061d,0xb5061e,0xb50620,0xde0629,0xde062c,0xde062d,0x1df065f,0x1df0660,0x14f066b,0x14f066e,0x2b067a,0x1b067b,0x1b06ad,0x1b06bc]]
def raw21RunJobs17 : Fin 2 → List ℕ := ![[0x6c1b06c2b298a6370dcb944e18c4a1284ab984f7b9ee0b82e0b82e0f03c0f1ed7b6e77000],[0x4010040100401004010040100401004010040100401004010040100401004010040107056]]
def raw21RunJobs18 : Fin 2 → List ℕ := ![[0x3ecff3e505435093f51142d174551f41d1b43d214752544d234a51949d2b6000],[0x3ecff3e505435093f51142d174551f41d1b43d214752544d234a51949d2b6056]]
def raw21RunJobs19 : Fin 2 → List ℕ := ![[0x3e8fe3e104431083f110429164511e4191a4392047124449224a1184992a6000],[0x3e8fe3e104431083f110429164511e4191a4392047124449224a1184992a6056]]
def raw21RunJobs20 : Fin 2 → List ℕ := ![[0x6c1b06c2b298a6370dc0b02c18c4a1284a0b02c0b02c0b82e0b82e0f03c0f02c0b02c7000],[0x380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e7056]]
def raw21RunJobs21 : Fin 2 → List ℕ := ![[0x54160090240902409024090240902409024090240902409024095400],[0x5416009024090240902409024090240902409024094456]]
def raw21RunJobs22 : Fin 2 → List ℕ := ![[0x300c0300c0300c0300c0300c0300c0300c0300c0300c034c00],[0x300c0300c0300c0300c0300c0300c0300c033c56]]
def raw21RunJobs23 : Fin 2 → List ℕ := ![[0x551640a0280a0280a0280a0280a0280a0280a0280a0280a0280a5400],[0x551640a0280a0280a0280a0280a0280a0280a0280a4456]]
def raw21RunJobs24 : Fin 3 → List ℕ := ![[0x1d575dd6765d8769cc735cb741d1739cf751d274dc4715c270dc8725c671dc0705be6fddc7400],[0x1b66e1b76e9b96edad6b9ac6c5b26bdb06d5b36d1a5699a3691a96a9a76a1bd6456],[0x1a20457]]
def raw21RunJobs25 : Fin 3 → List ℕ := ![[0x1d575dd6765d8769cc735cb741d1739cf751d274dc4715c270dc8725c671dc0705be6fddc7400],[0x1b66e1b76e9b96edad6b9ac6c5b26bdb06d5b36d1a5699a3691a96a9a76a1bd6456],[0x1a20457]]
def raw21RunJobs26 : Fin 3 → List ℕ := ![[0x300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c037400],[0x300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c036456],[0x30457]]
def raw21RunJobs27 : Fin 3 → List ℕ := ![[0x2acac6afadeb4ae69aa7298a8aa4a7aa0aaaa6aa28aa3285a1e94a5a8fa467fa0a789eec07400],[0x260996639ae689b64e9424c95a5894a5497a5a9723e902398ee4892a43916746456],[0x2360457]]
def raw21RunJobs28 : Fin 1 → List ℕ := ![[0x50457]]
def raw21RunJobs29 : Fin 2 → List ℕ := ![[0x50400,0x504b0,0x504fe,0x504bf,0x50501,0x5053f,0x50540,0x50542,0x50543,0x5054b,0x5054c,0x5054e,0x5054f,0x50581,0x50582,0x50584,0x5058d,0x5058e,0x50590,0x50591,0x50599,0x5059c,0x5059d,0x505c3],[0x505c4,0x505cf,0x505d0,0x505d2,0x505db,0x505dc,0x505de,0x505df,0x505ea,0x505eb,0x50611,0x5061d,0x50620,0x50629,0x5062c]]
def raw21RunJobs30 : Fin 2 → List ℕ := ![[0x50400,0x504f2,0x50409,0x50501,0x5043c,0x504fe,0x50415,0x5050d,0x50448,0x50581,0x50582,0x50584,0x5058d,0x5058e,0x50590,0x50591,0x50599,0x5059c,0x5059d,0x505c3,0x505c4,0x505cf,0x505d0,0x505d2],[0x505db,0x505dc,0x505de,0x505df,0x505ea,0x505eb,0x50611,0x5061d,0x50620,0x50629,0x5062c]]
def raw21RunJobs31 : Fin 1 → List ℕ := ![[0x2370457]]
def raw21RunJobs32 : Fin 2 → List ℕ := ![[0x2c10400,0x27c04b0,0x27904fe,0x28304bf,0x2800501,0x292053f,0x2900540,0x2970542,0x2950543,0x288054b,0x286054c,0x28d054e,0x28b054f,0x2a90581,0x2a70582,0x2ab0584,0x2a1058d,0x29f058e,0x2a50590,0x2a30591,0x2990599,0x29d059c,0x29b059d,0x2bb05c3],[0x2ba05c4,0x2b605cf,0x2b505d0,0x2b805d2,0x2b005db,0x2b305de,0x2b205df,0x2ae05ea,0x2ad05eb,0x2bf0611,0x2bd061d,0x2be0620,0x2bc062c]]
def raw21RunJobs33 : Fin 2 → List ℕ := ![[0x2750400,0x24604f2,0x2440409,0x24b0501,0x249043c,0x23c04fe,0x23a0415,0x241050d,0x23f0448,0x25d0581,0x25b0582,0x25f0584,0x255058d,0x253058e,0x2590590,0x2570591,0x24d0599,0x251059c,0x24f059d,0x26f05c3,0x26e05c4,0x26a05cf,0x26905d0,0x26c05d2],[0x26405db,0x26705de,0x26605df,0x26205ea,0x26105eb,0x2730611,0x271061d,0x2720620,0x270062c]]
def raw21RunJobs34 : Fin 5 → List ℕ := ![[0xa82a18ac91199,0x100418950119a,0x2b8ae099c,0x314c5099d,0x36cdb09db,0x1dc,0x314c509de,0x1004010b379deb19e7],[0xb336cdb0dea,0x1eb,0x4b92e4b8c7330cd360d134cd92a1d,0x4b12c4b0c7330cd360d134cd92a1e],[0x535ef5354db39ef1a29,0x7c1f07c1f07c1f1a2c,0x98a3288272c4b20e5e97a9e8799ec3238],[0x98a328827080200802008020080203239,0x4b52d4b5a16f1db1a6b],[0x2a0a82a0a82a0a8ac2b0ac8c2318d0200802008020080200802008020080200802008020767a]]
def raw21RunJobs35 : Fin 1 → List ℕ := ![[0x211,0x212,0x25f]]
def raw21RunJobs36 : Fin 4 → List ℕ := ![[0x1cde210de21190,0x141f2140e41191,0xae2b8ae0dcf,0x318c62bcaf2c0b019d2],[0x942509425094250942509425094253211,0x7c1f07c1f07c1f07c1f07c1f07c1f3212],[0x942509425094251a20],[0x958cc952574c254952541f07d2f4bc1f07d2f10c1f10c1f1cc433c01f10c738b8f08c81f765f]]
def raw21RunJobs37 : Fin 28 → List ℕ := ![[0x2d05382f374b42d02f12c701c0702d8b61b86e1b86c1b06c3dcb82e03e5cb0],[0x4c1344e9384c93e509365013c5114630fe],[0x2d153c2f378b52d42f12c711c4712dcb71bc6f1bc6d1b46d3dcb92e43e5cbf],[0x4c5354ed394cd3f50d375053d515473101],[0x4010040100401004010040100401004010140a60bce41284a0bc4b0b82e0b83c0f1f5713f],[0x2589a2789c260a0118962689e27098280463940],[0x4c5354ed394cd3f50d375053d515474c5354ed394cd3f50d375053d515476142],[0x3d4f43d99f3d4f43d9a02143],[0x4c1344e9384c93e509365013c511464c1344e9384c93e509365013c51146614b],[0x380e0380eb1ec6b22ca214c],[0x380e0380e0380e0380e0380e0380e0380e0b0a60bc2c1284a0bc4b0b82e0b83c0f02c714e],[0x25c9b27c9d264a111c9726c9f2749928447394f],[0x25c9b27c9d264a111c9726c9f274992844711c474181,0x180610646018419064192182],[0x3d4f43d9a03d4f43d99f67da02984],[0x2589a2789c260a0118962689e270982804611846418d,0x5204d5204d1344d198e],[0x25c9b27c9d264a111c9726c9f274992844711c474190],[0x98260982609c2709ca3288272999],[0x2589a2789c260a0118962689e270982804611846419c,0x18061064601841906419219d],[0x18061064190641906460184190641906419064190641949cf],[0x2c0b02c0b02c0b02c0b02c0b02c0b02c0b39d0],[0xdcc9320cb328370e0d5350d7358d0348ce33c3841db],[0x324c832cca0dcd5350d7358d0348ce33c3839dc],[0x18061064190641906460184190641906419064190641949de],[0xe4b12c8395204d1344d1344d29ea,0x2c0b02c0b02c0b02c0b21eb],[0x2c0b02c0b3cc0b02c0b02c0b3cc0b02c0b02c0b02c0b02cf302c0b02c0b02cf302c0b02c0b02c0b02c0b8a1d],[0x1004010043c40401004010043c404010040100401004010f10100401004010f1010040100401004010048a1e],[0xa4280a4280a0e1290a50a4e238c290a0290a02838ca42942938ca578ca4774e36a29],[0x2c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b6a2c]]
def raw21RunJobs38 : Fin 1 → List ℕ := ![[0x1004010040100401004010040100401004010040100401004010040100401004010040100401004010048a7a]]
def raw21RunJobs39 : Fin 2 → List ℕ := ![[0x501402f390500bc2f12c657c04b0bc65194a937caa12ca98d4652a8aa384df54cf7550a938af27c56],[0xb12c50857]]
def raw21RunJobs40 : Fin 2 → List ℕ := ![[0x2f30400,0xba04b0,0x15304fe,0xba04bf,0x1540501,0x2ec053f,0xa90540,0x1540542,0x2350543,0x153054b,0xdf054c,0x155054e,0xaa054f,0xaa0581,0x650582,0xf70584,0xa9058d,0x4b058e,0xaa0590,0xdf0599,0xa9059c,0x65059d,0x6505cf,0x2f05d0],[0x4b05db,0x1f105dc,0x6505de,0x4b05ea,0x2f05eb,0x2f061d,0x50061e,0xe40629,0x2f062c,0x50066b,0x50067a]]
def raw21RunJobs41 : Fin 2 → List ℕ := ![[0x1004010040100401004010043c8040100401004010f2010040100401004010046800],[0x1004010040100401004010043c8040100401004010f201004010045856,0x40457]]
def raw21ChunkNode5791 : AssignmentTree 51 := raw21Word24Context5791.node (raw21Word24Context5791.runTrees raw21RunJobs41)
def raw21ChunkNode5790 : AssignmentTree 51 := raw21Word24Context5790.node [raw21ChunkNode5791]
def raw21ChunkNode5789 : AssignmentTree 51 := raw21Word24Context5789.node [raw21ChunkNode5790]
def raw21ChunkNode4524 : AssignmentTree 51 := raw21Word24Context4524.node (raw21Word24Context4524.runTrees raw21RunJobs40)
def raw21ChunkNode4523 : AssignmentTree 51 := raw21Word24Context4523.node ([raw21ChunkNode4524]++(raw21Word24Context4523.runTrees raw21RunJobs39))
def raw21ChunkNode4522 : AssignmentTree 51 := raw21Word24Context4522.node [raw21ChunkNode4523]
def raw21ChunkNode4521 : AssignmentTree 51 := raw21Word24Context4521.node [raw21ChunkNode4522]
def raw21ChunkNode4520 : AssignmentTree 51 := raw21Word24Context4520.node (([raw21ChunkNode4521]++(raw21Word24Context4520.runTrees raw21RunJobs37))++([raw21ChunkNode5789]++(raw21Word24Context4520.runTrees raw21RunJobs38)))
def raw21ChunkNode4519 : AssignmentTree 51 := raw21Word24Context4519.node ([raw21ChunkNode4520]++(raw21Word24Context4519.runTrees raw21RunJobs36))
def raw21ChunkNode4518 : AssignmentTree 51 := raw21Word24Context4518.node ([raw21ChunkNode4519]++(raw21Word24Context4518.runTrees raw21RunJobs35))
def raw21ChunkNode4517 : AssignmentTree 51 := raw21Word24Context4517.node ([raw21ChunkNode4518]++(raw21Word24Context4517.runTrees raw21RunJobs34))
def raw21ChunkNode3705 : AssignmentTree 51 := raw21Word24Context3705.node (raw21Word24Context3705.runTrees raw21RunJobs33)
def raw21ChunkNode3649 : AssignmentTree 51 := raw21Word24Context3649.node (raw21Word24Context3649.runTrees raw21RunJobs32)
def raw21ChunkNode3648 : AssignmentTree 51 := raw21Word24Context3648.node ([raw21ChunkNode3649]++([raw21ChunkNode3705]++(raw21Word24Context3648.runTrees raw21RunJobs31)))
def raw21ChunkNode3647 : AssignmentTree 51 := raw21Word24Context3647.node [raw21ChunkNode3648]
def raw21ChunkNode3646 : AssignmentTree 51 := raw21Word24Context3646.node [raw21ChunkNode3647]
def raw21ChunkNode3585 : AssignmentTree 51 := raw21Word24Context3585.node (raw21Word24Context3585.runTrees raw21RunJobs30)
def raw21ChunkNode3522 : AssignmentTree 51 := raw21Word24Context3522.node (raw21Word24Context3522.runTrees raw21RunJobs29)
def raw21ChunkNode3521 : AssignmentTree 51 := raw21Word24Context3521.node ([raw21ChunkNode3522]++([raw21ChunkNode3585]++(raw21Word24Context3521.runTrees raw21RunJobs28)))
def raw21ChunkNode3520 : AssignmentTree 51 := raw21Word24Context3520.node [raw21ChunkNode3521]
def raw21ChunkNode3519 : AssignmentTree 51 := raw21Word24Context3519.node [raw21ChunkNode3520]
def raw21ChunkNode3271 : AssignmentTree 51 := raw21Word24Context3271.node (raw21Word24Context3271.runTrees raw21RunJobs27)
def raw21ChunkNode3270 : AssignmentTree 51 := raw21Word24Context3270.node [raw21ChunkNode3271]
def raw21ChunkNode3269 : AssignmentTree 51 := raw21Word24Context3269.node [raw21ChunkNode3270]
def raw21ChunkNode3182 : AssignmentTree 51 := raw21Word24Context3182.node (raw21Word24Context3182.runTrees raw21RunJobs26)
def raw21ChunkNode3181 : AssignmentTree 51 := raw21Word24Context3181.node [raw21ChunkNode3182]
def raw21ChunkNode3180 : AssignmentTree 51 := raw21Word24Context3180.node [raw21ChunkNode3181]
def raw21ChunkNode3000 : AssignmentTree 51 := raw21Word24Context3000.node (raw21Word24Context3000.runTrees raw21RunJobs25)
def raw21ChunkNode2999 : AssignmentTree 51 := raw21Word24Context2999.node [raw21ChunkNode3000]
def raw21ChunkNode2998 : AssignmentTree 51 := raw21Word24Context2998.node [raw21ChunkNode2999]
def raw21ChunkNode2911 : AssignmentTree 51 := raw21Word24Context2911.node (raw21Word24Context2911.runTrees raw21RunJobs24)
def raw21ChunkNode2910 : AssignmentTree 51 := raw21Word24Context2910.node [raw21ChunkNode2911]
def raw21ChunkNode2909 : AssignmentTree 51 := raw21Word24Context2909.node [raw21ChunkNode2910]
def raw21ChunkNode2585 : AssignmentTree 51 := raw21Word24Context2585.node (raw21Word24Context2585.runTrees raw21RunJobs23)
def raw21ChunkNode2584 : AssignmentTree 51 := raw21Word24Context2584.node [raw21ChunkNode2585]
def raw21ChunkNode2583 : AssignmentTree 51 := raw21Word24Context2583.node [raw21ChunkNode2584]
def raw21ChunkNode2530 : AssignmentTree 51 := raw21Word24Context2530.node (raw21Word24Context2530.runTrees raw21RunJobs22)
def raw21ChunkNode2529 : AssignmentTree 51 := raw21Word24Context2529.node [raw21ChunkNode2530]
def raw21ChunkNode2528 : AssignmentTree 51 := raw21Word24Context2528.node [raw21ChunkNode2529]
def raw21ChunkNode2471 : AssignmentTree 51 := raw21Word24Context2471.node (raw21Word24Context2471.runTrees raw21RunJobs21)
def raw21ChunkNode2470 : AssignmentTree 51 := raw21Word24Context2470.node [raw21ChunkNode2471]
def raw21ChunkNode2469 : AssignmentTree 51 := raw21Word24Context2469.node [raw21ChunkNode2470]
def raw21ChunkNode959 : AssignmentTree 51 := raw21Word24Context959.node (raw21Word24Context959.runTrees raw21RunJobs20)
def raw21ChunkNode958 : AssignmentTree 51 := raw21Word24Context958.node [raw21ChunkNode959]
def raw21ChunkNode957 : AssignmentTree 51 := raw21Word24Context957.node [raw21ChunkNode958]
def raw21ChunkNode861 : AssignmentTree 51 := raw21Word24Context861.node (raw21Word24Context861.runTrees raw21RunJobs19)
def raw21ChunkNode860 : AssignmentTree 51 := raw21Word24Context860.node [raw21ChunkNode861]
def raw21ChunkNode859 : AssignmentTree 51 := raw21Word24Context859.node [raw21ChunkNode860]
def raw21ChunkNode519 : AssignmentTree 51 := raw21Word24Context519.node (raw21Word24Context519.runTrees raw21RunJobs18)
def raw21ChunkNode518 : AssignmentTree 51 := raw21Word24Context518.node [raw21ChunkNode519]
def raw21ChunkNode517 : AssignmentTree 51 := raw21Word24Context517.node [raw21ChunkNode518]
def raw21ChunkNode375 : AssignmentTree 51 := raw21Word24Context375.node (raw21Word24Context375.runTrees raw21RunJobs17)
def raw21ChunkNode374 : AssignmentTree 51 := raw21Word24Context374.node [raw21ChunkNode375]
def raw21ChunkNode373 : AssignmentTree 51 := raw21Word24Context373.node [raw21ChunkNode374]
def raw21ChunkNode274 : AssignmentTree 51 := raw21Word24Context274.node (raw21Word24Context274.runTrees raw21RunJobs16)
def raw21ChunkNode273 : AssignmentTree 51 := raw21Word24Context273.node [raw21ChunkNode274]
def raw21ChunkNode272 : AssignmentTree 51 := raw21Word24Context272.node [raw21ChunkNode273]
def raw21ChunkNode271 : AssignmentTree 51 := raw21Word24Context271.node [raw21ChunkNode272]
def raw21ChunkNode172 : AssignmentTree 51 := raw21Word24Context172.node (raw21Word24Context172.runTrees raw21RunJobs15)
def raw21ChunkNode171 : AssignmentTree 51 := raw21Word24Context171.node [raw21ChunkNode172]
def raw21ChunkNode170 : AssignmentTree 51 := raw21Word24Context170.node [raw21ChunkNode171]
def raw21ChunkNode169 : AssignmentTree 51 := raw21Word24Context169.node [raw21ChunkNode170]
def raw21ChunkNode86 : AssignmentTree 51 := raw21Word24Context86.node (raw21Word24Context86.runTrees raw21RunJobs14)
def raw21ChunkNode8 : AssignmentTree 51 := raw21Word24Context8.node (raw21Word24Context8.runTrees raw21RunJobs13)
def raw21ChunkNode7 : AssignmentTree 51 := raw21Word24Context7.node ([raw21ChunkNode8]++([raw21ChunkNode86]++(raw21Word24Context7.runTrees raw21RunJobs12)))
def raw21ChunkNode6 : AssignmentTree 51 := raw21Word24Context6.node [raw21ChunkNode7]
def raw21ChunkNode5 : AssignmentTree 51 := raw21Word24Context5.node [raw21ChunkNode6]
def raw21ChunkNode4 : AssignmentTree 51 := raw21Word24Context4.node (((([raw21ChunkNode5]++([raw21ChunkNode169]++(raw21Word24Context4.runTrees raw21RunJobs4)))++([raw21ChunkNode271]++((raw21Word24Context4.runTrees raw21RunJobs5)++[raw21ChunkNode373])))++(((raw21Word24Context4.runTrees raw21RunJobs6)++([raw21ChunkNode517]++(raw21Word24Context4.runTrees raw21RunJobs7)))++([raw21ChunkNode859]++((raw21Word24Context4.runTrees raw21RunJobs8)++[raw21ChunkNode957]))))++((((raw21Word24Context4.runTrees raw21RunJobs9)++([raw21ChunkNode2469]++[raw21ChunkNode2528]))++([raw21ChunkNode2583]++((raw21Word24Context4.runTrees raw21RunJobs10)++[raw21ChunkNode2909])))++(([raw21ChunkNode2998]++([raw21ChunkNode3180]++[raw21ChunkNode3269]))++((raw21Word24Context4.runTrees raw21RunJobs11)++([raw21ChunkNode3519]++[raw21ChunkNode3646])))))
def raw21ChunkNode3 : AssignmentTree 51 := raw21Word24Context3.node ([raw21ChunkNode4]++(raw21Word24Context3.runTrees raw21RunJobs3))
def raw21ChunkNode2 : AssignmentTree 51 := raw21Word24Context2.node ([raw21ChunkNode3]++(raw21Word24Context2.runTrees raw21RunJobs2))
def raw21ChunkNode1 : AssignmentTree 51 := raw21Word24Context1.node ([raw21ChunkNode2]++(raw21Word24Context1.runTrees raw21RunJobs1))
def raw21ChunkNode0 : AssignmentTree 51 := raw21Word24Context0.node ([raw21ChunkNode1]++([raw21ChunkNode4517]++(raw21Word24Context0.runTrees raw21RunJobs0)))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_root_eq : raw21ChunkNode0.assignment=raw21ChunkRoot := by
  apply assignmentEqBool_sound
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_0 : raw21Word24Context0.c raw21ChunkNode0.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_1 : raw21Word24Context1.c raw21ChunkNode1.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_2 : raw21Word24Context2.c raw21ChunkNode2.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3 : raw21Word24Context3.c raw21ChunkNode3.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_4 : raw21Word24Context4.c raw21ChunkNode4.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_5 : raw21Word24Context5.c raw21ChunkNode5.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_6 : raw21Word24Context6.c raw21ChunkNode6.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_7 : raw21Word24Context7.c raw21ChunkNode7.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_8 : raw21Word24Context8.c raw21ChunkNode8.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_86 : raw21Word24Context86.c raw21ChunkNode86.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_169 : raw21Word24Context169.c raw21ChunkNode169.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_170 : raw21Word24Context170.c raw21ChunkNode170.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_171 : raw21Word24Context171.c raw21ChunkNode171.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_172 : raw21Word24Context172.c raw21ChunkNode172.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_271 : raw21Word24Context271.c raw21ChunkNode271.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_272 : raw21Word24Context272.c raw21ChunkNode272.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_273 : raw21Word24Context273.c raw21ChunkNode273.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_274 : raw21Word24Context274.c raw21ChunkNode274.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_373 : raw21Word24Context373.c raw21ChunkNode373.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_374 : raw21Word24Context374.c raw21ChunkNode374.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_375 : raw21Word24Context375.c raw21ChunkNode375.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_517 : raw21Word24Context517.c raw21ChunkNode517.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_518 : raw21Word24Context518.c raw21ChunkNode518.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_519 : raw21Word24Context519.c raw21ChunkNode519.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_859 : raw21Word24Context859.c raw21ChunkNode859.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_860 : raw21Word24Context860.c raw21ChunkNode860.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_861 : raw21Word24Context861.c raw21ChunkNode861.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_957 : raw21Word24Context957.c raw21ChunkNode957.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_958 : raw21Word24Context958.c raw21ChunkNode958.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_959 : raw21Word24Context959.c raw21ChunkNode959.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_2469 : raw21Word24Context2469.c raw21ChunkNode2469.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_2470 : raw21Word24Context2470.c raw21ChunkNode2470.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_2471 : raw21Word24Context2471.c raw21ChunkNode2471.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_2528 : raw21Word24Context2528.c raw21ChunkNode2528.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_2529 : raw21Word24Context2529.c raw21ChunkNode2529.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_2530 : raw21Word24Context2530.c raw21ChunkNode2530.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_2583 : raw21Word24Context2583.c raw21ChunkNode2583.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_2584 : raw21Word24Context2584.c raw21ChunkNode2584.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_2585 : raw21Word24Context2585.c raw21ChunkNode2585.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_2909 : raw21Word24Context2909.c raw21ChunkNode2909.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_2910 : raw21Word24Context2910.c raw21ChunkNode2910.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_2911 : raw21Word24Context2911.c raw21ChunkNode2911.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_2998 : raw21Word24Context2998.c raw21ChunkNode2998.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_2999 : raw21Word24Context2999.c raw21ChunkNode2999.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3000 : raw21Word24Context3000.c raw21ChunkNode3000.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3180 : raw21Word24Context3180.c raw21ChunkNode3180.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3181 : raw21Word24Context3181.c raw21ChunkNode3181.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3182 : raw21Word24Context3182.c raw21ChunkNode3182.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3269 : raw21Word24Context3269.c raw21ChunkNode3269.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3270 : raw21Word24Context3270.c raw21ChunkNode3270.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3271 : raw21Word24Context3271.c raw21ChunkNode3271.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3519 : raw21Word24Context3519.c raw21ChunkNode3519.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3520 : raw21Word24Context3520.c raw21ChunkNode3520.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3521 : raw21Word24Context3521.c raw21ChunkNode3521.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3522 : raw21Word24Context3522.c raw21ChunkNode3522.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3585 : raw21Word24Context3585.c raw21ChunkNode3585.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3646 : raw21Word24Context3646.c raw21ChunkNode3646.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3647 : raw21Word24Context3647.c raw21ChunkNode3647.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3648 : raw21Word24Context3648.c raw21ChunkNode3648.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3649 : raw21Word24Context3649.c raw21ChunkNode3649.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_3705 : raw21Word24Context3705.c raw21ChunkNode3705.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_4517 : raw21Word24Context4517.c raw21ChunkNode4517.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_4518 : raw21Word24Context4518.c raw21ChunkNode4518.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_4519 : raw21Word24Context4519.c raw21ChunkNode4519.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_4520 : raw21Word24Context4520.c raw21ChunkNode4520.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_4521 : raw21Word24Context4521.c raw21ChunkNode4521.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_4522 : raw21Word24Context4522.c raw21ChunkNode4522.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_4523 : raw21Word24Context4523.c raw21ChunkNode4523.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_4524 : raw21Word24Context4524.c raw21ChunkNode4524.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_5789 : raw21Word24Context5789.c raw21ChunkNode5789.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_5790 : raw21Word24Context5790.c raw21ChunkNode5790.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_chunk_children_5791 : raw21Word24Context5791.c raw21ChunkNode5791.children=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_0 : ∀i : Fin 1,raw21Word24Context0.check (raw21RunJobs0 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_1 : ∀i : Fin 6,raw21Word24Context1.check (raw21RunJobs1 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_2 : ∀i : Fin 1,raw21Word24Context2.check (raw21RunJobs2 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_3 : ∀i : Fin 4,raw21Word24Context3.check (raw21RunJobs3 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_4 : ∀i : Fin 1,raw21Word24Context4.check (raw21RunJobs4 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_5 : ∀i : Fin 1,raw21Word24Context4.check (raw21RunJobs5 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_6 : ∀i : Fin 1,raw21Word24Context4.check (raw21RunJobs6 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_7 : ∀i : Fin 1,raw21Word24Context4.check (raw21RunJobs7 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_8 : ∀i : Fin 1,raw21Word24Context4.check (raw21RunJobs8 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_9 : ∀i : Fin 24,raw21Word24Context4.check (raw21RunJobs9 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_10 : ∀i : Fin 3,raw21Word24Context4.check (raw21RunJobs10 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_11 : ∀i : Fin 2,raw21Word24Context4.check (raw21RunJobs11 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_12 : ∀i : Fin 1,raw21Word24Context7.check (raw21RunJobs12 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_13 : ∀i : Fin 3,raw21Word24Context8.check (raw21RunJobs13 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_14 : ∀i : Fin 2,raw21Word24Context86.check (raw21RunJobs14 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_15 : ∀i : Fin 2,raw21Word24Context172.check (raw21RunJobs15 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_16 : ∀i : Fin 2,raw21Word24Context274.check (raw21RunJobs16 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_17 : ∀i : Fin 2,raw21Word24Context375.check (raw21RunJobs17 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_18 : ∀i : Fin 2,raw21Word24Context519.check (raw21RunJobs18 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_19 : ∀i : Fin 2,raw21Word24Context861.check (raw21RunJobs19 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_20 : ∀i : Fin 2,raw21Word24Context959.check (raw21RunJobs20 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_21 : ∀i : Fin 2,raw21Word24Context2471.check (raw21RunJobs21 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_22 : ∀i : Fin 2,raw21Word24Context2530.check (raw21RunJobs22 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_23 : ∀i : Fin 2,raw21Word24Context2585.check (raw21RunJobs23 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_24 : ∀i : Fin 3,raw21Word24Context2911.check (raw21RunJobs24 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_25 : ∀i : Fin 3,raw21Word24Context3000.check (raw21RunJobs25 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_26 : ∀i : Fin 3,raw21Word24Context3182.check (raw21RunJobs26 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_27 : ∀i : Fin 3,raw21Word24Context3271.check (raw21RunJobs27 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_28 : ∀i : Fin 1,raw21Word24Context3521.check (raw21RunJobs28 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_29 : ∀i : Fin 2,raw21Word24Context3522.check (raw21RunJobs29 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_30 : ∀i : Fin 2,raw21Word24Context3585.check (raw21RunJobs30 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_31 : ∀i : Fin 1,raw21Word24Context3648.check (raw21RunJobs31 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_32 : ∀i : Fin 2,raw21Word24Context3649.check (raw21RunJobs32 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_33 : ∀i : Fin 2,raw21Word24Context3705.check (raw21RunJobs33 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_34 : ∀i : Fin 5,raw21Word24Context4517.check (raw21RunJobs34 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_35 : ∀i : Fin 1,raw21Word24Context4518.check (raw21RunJobs35 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_36 : ∀i : Fin 4,raw21Word24Context4519.check (raw21RunJobs36 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_37 : ∀i : Fin 28,raw21Word24Context4520.check (raw21RunJobs37 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_38 : ∀i : Fin 1,raw21Word24Context4520.check (raw21RunJobs38 i)=true := by
  intro i
  fin_cases i
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_39 : ∀i : Fin 2,raw21Word24Context4523.check (raw21RunJobs39 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_40 : ∀i : Fin 2,raw21Word24Context4524.check (raw21RunJobs40 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem raw21_run_checked_41 : ∀i : Fin 2,raw21Word24Context5791.check (raw21RunJobs41 i)=true := by
  intro i
  fin_cases i <;> decide +kernel
theorem raw21_chunk_evidence_5791 : raw21Word24Context5791.E raw21ChunkNode5791 :=
  PatternContext.step (ctx:=raw21Word24Context5791) raw21_chunk_children_5791 (raw21Word24Context5791.runEvidence raw21_run_checked_41)
theorem raw21_chunk_evidence_5790 : raw21Word24Context5790.E raw21ChunkNode5790 :=
  PatternContext.step (ctx:=raw21Word24Context5790) raw21_chunk_children_5790 (refinementEvidence_singleton raw21_chunk_evidence_5791)
theorem raw21_chunk_evidence_5789 : raw21Word24Context5789.E raw21ChunkNode5789 :=
  PatternContext.step (ctx:=raw21Word24Context5789) raw21_chunk_children_5789 (refinementEvidence_singleton raw21_chunk_evidence_5790)
theorem raw21_chunk_evidence_4524 : raw21Word24Context4524.E raw21ChunkNode4524 :=
  PatternContext.step (ctx:=raw21Word24Context4524) raw21_chunk_children_4524 (raw21Word24Context4524.runEvidence raw21_run_checked_40)
theorem raw21_chunk_evidence_4523 : raw21Word24Context4523.E raw21ChunkNode4523 :=
  PatternContext.step (ctx:=raw21Word24Context4523) raw21_chunk_children_4523 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4524) (raw21Word24Context4523.runEvidence raw21_run_checked_39))
theorem raw21_chunk_evidence_4522 : raw21Word24Context4522.E raw21ChunkNode4522 :=
  PatternContext.step (ctx:=raw21Word24Context4522) raw21_chunk_children_4522 (refinementEvidence_singleton raw21_chunk_evidence_4523)
theorem raw21_chunk_evidence_4521 : raw21Word24Context4521.E raw21ChunkNode4521 :=
  PatternContext.step (ctx:=raw21Word24Context4521) raw21_chunk_children_4521 (refinementEvidence_singleton raw21_chunk_evidence_4522)
theorem raw21_chunk_evidence_4520 : raw21Word24Context4520.E raw21ChunkNode4520 :=
  PatternContext.step (ctx:=raw21Word24Context4520) raw21_chunk_children_4520 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4521) (raw21Word24Context4520.runEvidence raw21_run_checked_37)) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_5789) (raw21Word24Context4520.runEvidence raw21_run_checked_38)))
theorem raw21_chunk_evidence_4519 : raw21Word24Context4519.E raw21ChunkNode4519 :=
  PatternContext.step (ctx:=raw21Word24Context4519) raw21_chunk_children_4519 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4520) (raw21Word24Context4519.runEvidence raw21_run_checked_36))
theorem raw21_chunk_evidence_4518 : raw21Word24Context4518.E raw21ChunkNode4518 :=
  PatternContext.step (ctx:=raw21Word24Context4518) raw21_chunk_children_4518 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4519) (raw21Word24Context4518.runEvidence raw21_run_checked_35))
theorem raw21_chunk_evidence_4517 : raw21Word24Context4517.E raw21ChunkNode4517 :=
  PatternContext.step (ctx:=raw21Word24Context4517) raw21_chunk_children_4517 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4518) (raw21Word24Context4517.runEvidence raw21_run_checked_34))
theorem raw21_chunk_evidence_3705 : raw21Word24Context3705.E raw21ChunkNode3705 :=
  PatternContext.step (ctx:=raw21Word24Context3705) raw21_chunk_children_3705 (raw21Word24Context3705.runEvidence raw21_run_checked_33)
theorem raw21_chunk_evidence_3649 : raw21Word24Context3649.E raw21ChunkNode3649 :=
  PatternContext.step (ctx:=raw21Word24Context3649) raw21_chunk_children_3649 (raw21Word24Context3649.runEvidence raw21_run_checked_32)
theorem raw21_chunk_evidence_3648 : raw21Word24Context3648.E raw21ChunkNode3648 :=
  PatternContext.step (ctx:=raw21Word24Context3648) raw21_chunk_children_3648 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3649) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3705) (raw21Word24Context3648.runEvidence raw21_run_checked_31)))
theorem raw21_chunk_evidence_3647 : raw21Word24Context3647.E raw21ChunkNode3647 :=
  PatternContext.step (ctx:=raw21Word24Context3647) raw21_chunk_children_3647 (refinementEvidence_singleton raw21_chunk_evidence_3648)
theorem raw21_chunk_evidence_3646 : raw21Word24Context3646.E raw21ChunkNode3646 :=
  PatternContext.step (ctx:=raw21Word24Context3646) raw21_chunk_children_3646 (refinementEvidence_singleton raw21_chunk_evidence_3647)
theorem raw21_chunk_evidence_3585 : raw21Word24Context3585.E raw21ChunkNode3585 :=
  PatternContext.step (ctx:=raw21Word24Context3585) raw21_chunk_children_3585 (raw21Word24Context3585.runEvidence raw21_run_checked_30)
theorem raw21_chunk_evidence_3522 : raw21Word24Context3522.E raw21ChunkNode3522 :=
  PatternContext.step (ctx:=raw21Word24Context3522) raw21_chunk_children_3522 (raw21Word24Context3522.runEvidence raw21_run_checked_29)
theorem raw21_chunk_evidence_3521 : raw21Word24Context3521.E raw21ChunkNode3521 :=
  PatternContext.step (ctx:=raw21Word24Context3521) raw21_chunk_children_3521 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3522) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3585) (raw21Word24Context3521.runEvidence raw21_run_checked_28)))
theorem raw21_chunk_evidence_3520 : raw21Word24Context3520.E raw21ChunkNode3520 :=
  PatternContext.step (ctx:=raw21Word24Context3520) raw21_chunk_children_3520 (refinementEvidence_singleton raw21_chunk_evidence_3521)
theorem raw21_chunk_evidence_3519 : raw21Word24Context3519.E raw21ChunkNode3519 :=
  PatternContext.step (ctx:=raw21Word24Context3519) raw21_chunk_children_3519 (refinementEvidence_singleton raw21_chunk_evidence_3520)
theorem raw21_chunk_evidence_3271 : raw21Word24Context3271.E raw21ChunkNode3271 :=
  PatternContext.step (ctx:=raw21Word24Context3271) raw21_chunk_children_3271 (raw21Word24Context3271.runEvidence raw21_run_checked_27)
theorem raw21_chunk_evidence_3270 : raw21Word24Context3270.E raw21ChunkNode3270 :=
  PatternContext.step (ctx:=raw21Word24Context3270) raw21_chunk_children_3270 (refinementEvidence_singleton raw21_chunk_evidence_3271)
theorem raw21_chunk_evidence_3269 : raw21Word24Context3269.E raw21ChunkNode3269 :=
  PatternContext.step (ctx:=raw21Word24Context3269) raw21_chunk_children_3269 (refinementEvidence_singleton raw21_chunk_evidence_3270)
theorem raw21_chunk_evidence_3182 : raw21Word24Context3182.E raw21ChunkNode3182 :=
  PatternContext.step (ctx:=raw21Word24Context3182) raw21_chunk_children_3182 (raw21Word24Context3182.runEvidence raw21_run_checked_26)
theorem raw21_chunk_evidence_3181 : raw21Word24Context3181.E raw21ChunkNode3181 :=
  PatternContext.step (ctx:=raw21Word24Context3181) raw21_chunk_children_3181 (refinementEvidence_singleton raw21_chunk_evidence_3182)
theorem raw21_chunk_evidence_3180 : raw21Word24Context3180.E raw21ChunkNode3180 :=
  PatternContext.step (ctx:=raw21Word24Context3180) raw21_chunk_children_3180 (refinementEvidence_singleton raw21_chunk_evidence_3181)
theorem raw21_chunk_evidence_3000 : raw21Word24Context3000.E raw21ChunkNode3000 :=
  PatternContext.step (ctx:=raw21Word24Context3000) raw21_chunk_children_3000 (raw21Word24Context3000.runEvidence raw21_run_checked_25)
theorem raw21_chunk_evidence_2999 : raw21Word24Context2999.E raw21ChunkNode2999 :=
  PatternContext.step (ctx:=raw21Word24Context2999) raw21_chunk_children_2999 (refinementEvidence_singleton raw21_chunk_evidence_3000)
theorem raw21_chunk_evidence_2998 : raw21Word24Context2998.E raw21ChunkNode2998 :=
  PatternContext.step (ctx:=raw21Word24Context2998) raw21_chunk_children_2998 (refinementEvidence_singleton raw21_chunk_evidence_2999)
theorem raw21_chunk_evidence_2911 : raw21Word24Context2911.E raw21ChunkNode2911 :=
  PatternContext.step (ctx:=raw21Word24Context2911) raw21_chunk_children_2911 (raw21Word24Context2911.runEvidence raw21_run_checked_24)
theorem raw21_chunk_evidence_2910 : raw21Word24Context2910.E raw21ChunkNode2910 :=
  PatternContext.step (ctx:=raw21Word24Context2910) raw21_chunk_children_2910 (refinementEvidence_singleton raw21_chunk_evidence_2911)
theorem raw21_chunk_evidence_2909 : raw21Word24Context2909.E raw21ChunkNode2909 :=
  PatternContext.step (ctx:=raw21Word24Context2909) raw21_chunk_children_2909 (refinementEvidence_singleton raw21_chunk_evidence_2910)
theorem raw21_chunk_evidence_2585 : raw21Word24Context2585.E raw21ChunkNode2585 :=
  PatternContext.step (ctx:=raw21Word24Context2585) raw21_chunk_children_2585 (raw21Word24Context2585.runEvidence raw21_run_checked_23)
theorem raw21_chunk_evidence_2584 : raw21Word24Context2584.E raw21ChunkNode2584 :=
  PatternContext.step (ctx:=raw21Word24Context2584) raw21_chunk_children_2584 (refinementEvidence_singleton raw21_chunk_evidence_2585)
theorem raw21_chunk_evidence_2583 : raw21Word24Context2583.E raw21ChunkNode2583 :=
  PatternContext.step (ctx:=raw21Word24Context2583) raw21_chunk_children_2583 (refinementEvidence_singleton raw21_chunk_evidence_2584)
theorem raw21_chunk_evidence_2530 : raw21Word24Context2530.E raw21ChunkNode2530 :=
  PatternContext.step (ctx:=raw21Word24Context2530) raw21_chunk_children_2530 (raw21Word24Context2530.runEvidence raw21_run_checked_22)
theorem raw21_chunk_evidence_2529 : raw21Word24Context2529.E raw21ChunkNode2529 :=
  PatternContext.step (ctx:=raw21Word24Context2529) raw21_chunk_children_2529 (refinementEvidence_singleton raw21_chunk_evidence_2530)
theorem raw21_chunk_evidence_2528 : raw21Word24Context2528.E raw21ChunkNode2528 :=
  PatternContext.step (ctx:=raw21Word24Context2528) raw21_chunk_children_2528 (refinementEvidence_singleton raw21_chunk_evidence_2529)
theorem raw21_chunk_evidence_2471 : raw21Word24Context2471.E raw21ChunkNode2471 :=
  PatternContext.step (ctx:=raw21Word24Context2471) raw21_chunk_children_2471 (raw21Word24Context2471.runEvidence raw21_run_checked_21)
theorem raw21_chunk_evidence_2470 : raw21Word24Context2470.E raw21ChunkNode2470 :=
  PatternContext.step (ctx:=raw21Word24Context2470) raw21_chunk_children_2470 (refinementEvidence_singleton raw21_chunk_evidence_2471)
theorem raw21_chunk_evidence_2469 : raw21Word24Context2469.E raw21ChunkNode2469 :=
  PatternContext.step (ctx:=raw21Word24Context2469) raw21_chunk_children_2469 (refinementEvidence_singleton raw21_chunk_evidence_2470)
theorem raw21_chunk_evidence_959 : raw21Word24Context959.E raw21ChunkNode959 :=
  PatternContext.step (ctx:=raw21Word24Context959) raw21_chunk_children_959 (raw21Word24Context959.runEvidence raw21_run_checked_20)
theorem raw21_chunk_evidence_958 : raw21Word24Context958.E raw21ChunkNode958 :=
  PatternContext.step (ctx:=raw21Word24Context958) raw21_chunk_children_958 (refinementEvidence_singleton raw21_chunk_evidence_959)
theorem raw21_chunk_evidence_957 : raw21Word24Context957.E raw21ChunkNode957 :=
  PatternContext.step (ctx:=raw21Word24Context957) raw21_chunk_children_957 (refinementEvidence_singleton raw21_chunk_evidence_958)
theorem raw21_chunk_evidence_861 : raw21Word24Context861.E raw21ChunkNode861 :=
  PatternContext.step (ctx:=raw21Word24Context861) raw21_chunk_children_861 (raw21Word24Context861.runEvidence raw21_run_checked_19)
theorem raw21_chunk_evidence_860 : raw21Word24Context860.E raw21ChunkNode860 :=
  PatternContext.step (ctx:=raw21Word24Context860) raw21_chunk_children_860 (refinementEvidence_singleton raw21_chunk_evidence_861)
theorem raw21_chunk_evidence_859 : raw21Word24Context859.E raw21ChunkNode859 :=
  PatternContext.step (ctx:=raw21Word24Context859) raw21_chunk_children_859 (refinementEvidence_singleton raw21_chunk_evidence_860)
theorem raw21_chunk_evidence_519 : raw21Word24Context519.E raw21ChunkNode519 :=
  PatternContext.step (ctx:=raw21Word24Context519) raw21_chunk_children_519 (raw21Word24Context519.runEvidence raw21_run_checked_18)
theorem raw21_chunk_evidence_518 : raw21Word24Context518.E raw21ChunkNode518 :=
  PatternContext.step (ctx:=raw21Word24Context518) raw21_chunk_children_518 (refinementEvidence_singleton raw21_chunk_evidence_519)
theorem raw21_chunk_evidence_517 : raw21Word24Context517.E raw21ChunkNode517 :=
  PatternContext.step (ctx:=raw21Word24Context517) raw21_chunk_children_517 (refinementEvidence_singleton raw21_chunk_evidence_518)
theorem raw21_chunk_evidence_375 : raw21Word24Context375.E raw21ChunkNode375 :=
  PatternContext.step (ctx:=raw21Word24Context375) raw21_chunk_children_375 (raw21Word24Context375.runEvidence raw21_run_checked_17)
theorem raw21_chunk_evidence_374 : raw21Word24Context374.E raw21ChunkNode374 :=
  PatternContext.step (ctx:=raw21Word24Context374) raw21_chunk_children_374 (refinementEvidence_singleton raw21_chunk_evidence_375)
theorem raw21_chunk_evidence_373 : raw21Word24Context373.E raw21ChunkNode373 :=
  PatternContext.step (ctx:=raw21Word24Context373) raw21_chunk_children_373 (refinementEvidence_singleton raw21_chunk_evidence_374)
theorem raw21_chunk_evidence_274 : raw21Word24Context274.E raw21ChunkNode274 :=
  PatternContext.step (ctx:=raw21Word24Context274) raw21_chunk_children_274 (raw21Word24Context274.runEvidence raw21_run_checked_16)
theorem raw21_chunk_evidence_273 : raw21Word24Context273.E raw21ChunkNode273 :=
  PatternContext.step (ctx:=raw21Word24Context273) raw21_chunk_children_273 (refinementEvidence_singleton raw21_chunk_evidence_274)
theorem raw21_chunk_evidence_272 : raw21Word24Context272.E raw21ChunkNode272 :=
  PatternContext.step (ctx:=raw21Word24Context272) raw21_chunk_children_272 (refinementEvidence_singleton raw21_chunk_evidence_273)
theorem raw21_chunk_evidence_271 : raw21Word24Context271.E raw21ChunkNode271 :=
  PatternContext.step (ctx:=raw21Word24Context271) raw21_chunk_children_271 (refinementEvidence_singleton raw21_chunk_evidence_272)
theorem raw21_chunk_evidence_172 : raw21Word24Context172.E raw21ChunkNode172 :=
  PatternContext.step (ctx:=raw21Word24Context172) raw21_chunk_children_172 (raw21Word24Context172.runEvidence raw21_run_checked_15)
theorem raw21_chunk_evidence_171 : raw21Word24Context171.E raw21ChunkNode171 :=
  PatternContext.step (ctx:=raw21Word24Context171) raw21_chunk_children_171 (refinementEvidence_singleton raw21_chunk_evidence_172)
theorem raw21_chunk_evidence_170 : raw21Word24Context170.E raw21ChunkNode170 :=
  PatternContext.step (ctx:=raw21Word24Context170) raw21_chunk_children_170 (refinementEvidence_singleton raw21_chunk_evidence_171)
theorem raw21_chunk_evidence_169 : raw21Word24Context169.E raw21ChunkNode169 :=
  PatternContext.step (ctx:=raw21Word24Context169) raw21_chunk_children_169 (refinementEvidence_singleton raw21_chunk_evidence_170)
theorem raw21_chunk_evidence_86 : raw21Word24Context86.E raw21ChunkNode86 :=
  PatternContext.step (ctx:=raw21Word24Context86) raw21_chunk_children_86 (raw21Word24Context86.runEvidence raw21_run_checked_14)
theorem raw21_chunk_evidence_8 : raw21Word24Context8.E raw21ChunkNode8 :=
  PatternContext.step (ctx:=raw21Word24Context8) raw21_chunk_children_8 (raw21Word24Context8.runEvidence raw21_run_checked_13)
theorem raw21_chunk_evidence_7 : raw21Word24Context7.E raw21ChunkNode7 :=
  PatternContext.step (ctx:=raw21Word24Context7) raw21_chunk_children_7 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_8) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_86) (raw21Word24Context7.runEvidence raw21_run_checked_12)))
theorem raw21_chunk_evidence_6 : raw21Word24Context6.E raw21ChunkNode6 :=
  PatternContext.step (ctx:=raw21Word24Context6) raw21_chunk_children_6 (refinementEvidence_singleton raw21_chunk_evidence_7)
theorem raw21_chunk_evidence_5 : raw21Word24Context5.E raw21ChunkNode5 :=
  PatternContext.step (ctx:=raw21Word24Context5) raw21_chunk_children_5 (refinementEvidence_singleton raw21_chunk_evidence_6)
theorem raw21_chunk_evidence_4 : raw21Word24Context4.E raw21ChunkNode4 :=
  PatternContext.step (ctx:=raw21Word24Context4) raw21_chunk_children_4 (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_5) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_169) (raw21Word24Context4.runEvidence raw21_run_checked_4))) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_271) (refinementEvidence_append (raw21Word24Context4.runEvidence raw21_run_checked_5) (refinementEvidence_singleton raw21_chunk_evidence_373)))) (refinementEvidence_append (refinementEvidence_append (raw21Word24Context4.runEvidence raw21_run_checked_6) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_517) (raw21Word24Context4.runEvidence raw21_run_checked_7))) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_859) (refinementEvidence_append (raw21Word24Context4.runEvidence raw21_run_checked_8) (refinementEvidence_singleton raw21_chunk_evidence_957))))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_append (raw21Word24Context4.runEvidence raw21_run_checked_9) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2469) (refinementEvidence_singleton raw21_chunk_evidence_2528))) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2583) (refinementEvidence_append (raw21Word24Context4.runEvidence raw21_run_checked_10) (refinementEvidence_singleton raw21_chunk_evidence_2909)))) (refinementEvidence_append (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2998) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3180) (refinementEvidence_singleton raw21_chunk_evidence_3269))) (refinementEvidence_append (raw21Word24Context4.runEvidence raw21_run_checked_11) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3519) (refinementEvidence_singleton raw21_chunk_evidence_3646))))))
theorem raw21_chunk_evidence_3 : raw21Word24Context3.E raw21ChunkNode3 :=
  PatternContext.step (ctx:=raw21Word24Context3) raw21_chunk_children_3 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4) (raw21Word24Context3.runEvidence raw21_run_checked_3))
theorem raw21_chunk_evidence_2 : raw21Word24Context2.E raw21ChunkNode2 :=
  PatternContext.step (ctx:=raw21Word24Context2) raw21_chunk_children_2 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_3) (raw21Word24Context2.runEvidence raw21_run_checked_2))
theorem raw21_chunk_evidence_1 : raw21Word24Context1.E raw21ChunkNode1 :=
  PatternContext.step (ctx:=raw21Word24Context1) raw21_chunk_children_1 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_2) (raw21Word24Context1.runEvidence raw21_run_checked_1))
theorem raw21_chunk_evidence_0 : raw21Word24Context0.E raw21ChunkNode0 :=
  PatternContext.step (ctx:=raw21Word24Context0) raw21_chunk_children_0 (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_1) (refinementEvidence_append (refinementEvidence_singleton raw21_chunk_evidence_4517) (raw21Word24Context0.runEvidence raw21_run_checked_0)))
theorem raw21_chunked_transition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch21.target.vertexCount rawPatch21.target.edges).Copy G) :
    ∃ index : ℕ,∃ target : NextTarget,raw21ChunkTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hcert : RefinementEvidence raw21EdgeValues raw21ChunkTargets raw21ChunkPrune raw21ChunkSupport0 raw21ChunkPlan0 raw21ChunkNode0 := raw21_chunk_evidence_0
  rw [←raw21_edge_values] at hcert
  exact rawPatch_transition_of_parityArcEvidence avoid cover rawPatch21 rawPatch21_positive
    raw21FastOracle raw21CompactLengthOracle
    raw21_fast_oracle_valid raw21_compact_length_summary
    raw21ChunkTargets raw21ChunkSupport0 raw21ChunkPlan0 raw21ChunkNode0
    raw21_chunk_root_support raw21_chunk_root_eq raw21_chunk_plan_valid raw21_chunk_plan_faces hcert f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def raw21NextTargets : List NextTarget := raw21ChunkTargets
theorem raw21_transition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch21.target.vertexCount rawPatch21.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw21NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  raw21_chunked_transition avoid cover f
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
theorem initial_unpruned_patch_transition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (hcover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (targets : List NextTarget) (input : List Char)
    (checked : checkStates targets p.target.edges
      (enumerateStates (fun _ => true)
        (assignmentSupport (patchRootAssignment p hp))
        (patchRootAssignment p hp) (patchFaceFunctions p hp)) input=some [])
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨E,contact,hc,hm,hpatterns,_⟩ := rawPatch_extend_at_turn
    avoid.degree avoid.girth avoid.no16 avoid.noTheta3 avoid.noTheta5 hcover p hp f
  have hmem := unpruned_enumeration_complete contact (patchFaceFunctions p hp)
    (patchFaceFunctions_injective p hp) hpatterns
    (assignmentSupport (patchRootAssignment p hp)) (patchRootAssignment p hp) hm
    (patchFaceFunctions_cover p hp)
  exact next_of_checked_actual_contact checked avoid hp.2.1 f E hc hmem
theorem initial_triple_to_seed {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (hcover : FullTurnCoverage G)
    (target : NextTarget) (ht : target∈initialTripleTargets)
    (f : (natEdgeGraph target.vertexCount target.edges).Copy G) :
    ∃ (index : ℕ) (seed : NextTarget), initialRawSeedTargets[index]?=some seed ∧
      (natEdgeGraph seed.vertexCount seed.edges) ⊑ G := by
  simp only [initialTripleTargets,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact initial_unpruned_patch_transition avoid hcover initialTriple2
      initialTriple2_positive initialRawSeedTargets initialD2Stream.toList initialD2_checked f
  · exact initial_unpruned_patch_transition avoid hcover initialTriple6
      initialTriple6_positive initialRawSeedTargets initialD6Stream.toList initialD6_checked f
theorem initialThetaTwo_to_raw_seed {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (hcover : FullTurnCoverage G)
    (hdeg : ∀ v, G.degree v=3)
    (htheta : DodecagonTheta.CleanTheta G 2) :
    ∃ (index : ℕ) (seed : NextTarget), initialRawSeedTargets[index]?=some seed ∧
      (natEdgeGraph seed.vertexCount seed.edges) ⊑ G := by
  obtain ⟨f,E,contact,hc,_,_,hmem⟩ := initialThetaTwo_enumerated_extension
    hdeg avoid.girth htheta avoid.no16 avoid.noTheta3 avoid.noTheta5 hcover
  obtain ⟨index,target,ht,⟨g⟩⟩ := next_of_checked_actual_contact initialC_checked avoid
    (by decide : ∀ e∈initialThetaTwoEdges, e.1<22 ∧ e.2<22 ∧ e.1≠e.2) f E hc hmem
  exact initial_triple_to_seed avoid hcover target (List.mem_of_getElem? ht) g
theorem initialThetaTwo_excluded_of_seed_closures {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (hcover : FullTurnCoverage G)
    (hdeg : ∀ v, G.degree v=3)
    (hseeds : ClosesTargets G initialRawSeedTargets) :
    ¬ DodecagonTheta.CleanTheta G 2 := by
  intro htheta
  obtain ⟨index,seed,ht,hcopy⟩ := initialThetaTwo_to_raw_seed avoid hcover hdeg htheta
  exact hseeds index seed ht hcopy
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
def rawCatalogue : Fin 22 → NextTarget :=
  ![rawPatch0.target,rawPatch1.target,rawPatch2.target,rawPatch3.target,
    rawPatch4.target,rawPatch5.target,rawPatch6.target,rawPatch7.target,
    rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,
    rawPatch12.target,rawPatch13.target,rawPatch14.target,rawPatch15.target,
    rawPatch16.target,rawPatch17.target,rawPatch18.target,rawPatch19.target,
    rawPatch20.target,rawPatch21.target]
def rawNextIndices (i : Fin 22) : List (Fin 22) :=
  if i.val<8 then [8,9,10,11,12,13]
  else if i.val<14 then [14,15,16,17,18]
  else if i.val<19 then [19,20,21]
  else []
def rawNextTargets (i : Fin 22) : List NextTarget := (rawNextIndices i).map rawCatalogue
def rawSeedIndices : List (Fin 22) := [0,1,2,3,4,5,6,7]
theorem rawNextIndices_ascending :
    ∀ i j : Fin 22, j∈rawNextIndices i → i.val<j.val := by decide
theorem initialRawSeedTargets_eq_catalogue :
    initialRawSeedTargets=rawSeedIndices.map rawCatalogue := by rfl
theorem raw_catalogue_excluded {V : Type*} {G : SimpleGraph V}
    (localClose : ∀ i : Fin 22, ClosesTargets G (rawNextTargets i) →
      ¬ (natEdgeGraph (rawCatalogue i).vertexCount (rawCatalogue i).edges) ⊑ G) :
    ∀ i : Fin 22, ¬ (natEdgeGraph (rawCatalogue i).vertexCount (rawCatalogue i).edges) ⊑ G :=
  catalogue_excluded_of_local_closures rawCatalogue rawNextIndices rawNextIndices_ascending localClose
theorem raw_seeds_closed {V : Type*} {G : SimpleGraph V}
    (closed : ∀ i : Fin 22,
      ¬ (natEdgeGraph (rawCatalogue i).vertexCount (rawCatalogue i).edges) ⊑ G) :
    ClosesTargets G initialRawSeedTargets := by
  rw [initialRawSeedTargets_eq_catalogue]
  exact catalogue_targets_closed rawCatalogue closed rawSeedIndices
theorem thetaTwo_excluded_of_raw_local_closures {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (hcover : FullTurnCoverage G)
    (hdeg : ∀ v, G.degree v=3)
    (localClose : ∀ i : Fin 22, ClosesTargets G (rawNextTargets i) →
      ¬ (natEdgeGraph (rawCatalogue i).vertexCount (rawCatalogue i).edges) ⊑ G) :
    ¬ DodecagonTheta.CleanTheta G 2 :=
  initialThetaTwo_excluded_of_seed_closures avoid hcover hdeg
    (raw_seeds_closed (raw_catalogue_excluded localClose))
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
theorem theta_two_redundancy_from_checked_stages {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (h16 : ¬ cycleGraph 16 ⊑ G)
    (hcover : FullTurnCoverage G)
    (stages : AvoidsWitnesses G → FullTurnCoverage G →
      ∀ i : Fin 22, ClosesTargets G (rawNextTargets i) →
        ¬ (natEdgeGraph (rawCatalogue i).vertexCount (rawCatalogue i).edges) ⊑ G)
    (htheta : DodecagonTheta.CleanTheta G 2) :
    DodecagonTheta.CleanTheta G 3 ∨ DodecagonTheta.CleanTheta G 5 ∨ cycleGraph 32 ⊑ G := by
  classical
  by_cases h3 : DodecagonTheta.CleanTheta G 3
  · exact Or.inl h3
  · by_cases h5 : DodecagonTheta.CleanTheta G 5
    · exact Or.inr (Or.inl h5)
    · by_cases h32 : cycleGraph 32 ⊑ G
      · exact Or.inr (Or.inr h32)
      · have avoid : AvoidsWitnesses G :=
          ⟨fun v => (hdeg v).le,hmin,hbip,h16,h32,h3,h5⟩
        exact False.elim
          (thetaTwo_excluded_of_raw_local_closures avoid hcover hdeg (stages avoid hcover) htheta)
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
theorem all_raw_checked_local_closures {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G) :
    ∀ i : Fin 22, ClosesTargets G (rawNextTargets i) →
      ¬ (natEdgeGraph (rawCatalogue i).vertexCount (rawCatalogue i).edges) ⊑ G := by
  intro i
  fin_cases i
  · exact closure_of_local_transition rawPatch0.target.vertexCount rawPatch0.target.edges raw0NextTargets (raw0_transition avoid cover)
  · exact closure_of_local_transition rawPatch1.target.vertexCount rawPatch1.target.edges raw1NextTargets (raw1_transition avoid cover)
  · exact closure_of_local_transition rawPatch2.target.vertexCount rawPatch2.target.edges raw2NextTargets (raw2_transition avoid cover)
  · exact closure_of_local_transition rawPatch3.target.vertexCount rawPatch3.target.edges raw3NextTargets (raw3_transition avoid cover)
  · exact closure_of_local_transition rawPatch4.target.vertexCount rawPatch4.target.edges raw4NextTargets (raw4_transition avoid cover)
  · exact closure_of_local_transition rawPatch5.target.vertexCount rawPatch5.target.edges raw5NextTargets (raw5_transition avoid cover)
  · exact closure_of_local_transition rawPatch6.target.vertexCount rawPatch6.target.edges raw6NextTargets (raw6_transition avoid cover)
  · exact closure_of_local_transition rawPatch7.target.vertexCount rawPatch7.target.edges raw7NextTargets (raw7_transition avoid cover)
  · exact closure_of_local_transition rawPatch8.target.vertexCount rawPatch8.target.edges raw8NextTargets (raw8_transition avoid cover)
  · exact closure_of_local_transition rawPatch9.target.vertexCount rawPatch9.target.edges raw9NextTargets (raw9_transition avoid cover)
  · exact closure_of_local_transition rawPatch10.target.vertexCount rawPatch10.target.edges raw10NextTargets (raw10_transition avoid cover)
  · exact closure_of_local_transition rawPatch11.target.vertexCount rawPatch11.target.edges raw11NextTargets (raw11_transition avoid cover)
  · exact closure_of_local_transition rawPatch12.target.vertexCount rawPatch12.target.edges raw12NextTargets (raw12_transition avoid cover)
  · exact closure_of_local_transition rawPatch13.target.vertexCount rawPatch13.target.edges raw13NextTargets (raw13_transition avoid cover)
  · exact closure_of_local_transition rawPatch14.target.vertexCount rawPatch14.target.edges raw14NextTargets (raw14_transition avoid cover)
  · exact closure_of_local_transition rawPatch15.target.vertexCount rawPatch15.target.edges raw15NextTargets (raw15_transition avoid cover)
  · exact closure_of_local_transition rawPatch16.target.vertexCount rawPatch16.target.edges raw16NextTargets (raw16_transition avoid cover)
  · exact closure_of_local_transition rawPatch17.target.vertexCount rawPatch17.target.edges raw17NextTargets (raw17_transition avoid cover)
  · exact closure_of_local_transition rawPatch18.target.vertexCount rawPatch18.target.edges raw18NextTargets (raw18_transition avoid cover)
  · exact closure_of_local_transition rawPatch19.target.vertexCount rawPatch19.target.edges raw19NextTargets (raw19_transition avoid cover)
  · exact closure_of_local_transition rawPatch20.target.vertexCount rawPatch20.target.edges raw20NextTargets (raw20_transition avoid cover)
  · exact closure_of_local_transition rawPatch21.target.vertexCount rawPatch21.target.edges raw21NextTargets (raw21_transition avoid cover)
end FullTurnCertificate
namespace FullTurnCertificate
open SimpleGraph
theorem theta_two_redundancy {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (h16 : ¬ cycleGraph 16 ⊑ G)
    (hcover : FullTurnCoverage G)
    (htheta : DodecagonTheta.CleanTheta G 2) :
    DodecagonTheta.CleanTheta G 3 ∨ DodecagonTheta.CleanTheta G 5 ∨ cycleGraph 32 ⊑ G :=
  theta_two_redundancy_from_checked_stages hdeg hmin hbip h16 hcover
    all_raw_checked_local_closures htheta
theorem pure_theta_two_coverage_statement : PureThetaTwoCoverageStatement := by
  intro V G _ _ hdeg hbip h4 h6 h8 h10 h16 hcover htheta h3 h5
  have hmin := girth_twelve_of_bipartite_and_four_exclusions hbip h4 h6 h8 h10
  rcases theta_two_redundancy hdeg hmin hbip h16 hcover htheta with h | h | h
  · exact False.elim (h3 h)
  · exact False.elim (h5 h)
  · exact h
end FullTurnCertificate
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2.H2 := FullTurnCertificate.pure_theta_two_coverage_statement
