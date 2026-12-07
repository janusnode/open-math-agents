import FullTurnPatchBridge
import ThetaSixNoFourth

/-! Universal finite-pattern completeness for one new shortest dodecagon.
Under the contradictory no-theta3/5 and no-C16 assumptions, every old C12
has either no contact or one exactly aligned path of one, two, or six edges. -/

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

/-- This is the complete search domain for contacts with one old C12. -/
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

/-- Complete exact oriented contact pattern for two distinct shortest C12s.
The empty case is present, and no arbitrary restriction is placed on contacts
away from the selected turn. -/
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

/-- The actual finite contact record simultaneously satisfies one of the 865
complete patterns for EACH displayed old C12. -/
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

#print axioms overlapPattern_card
#print axioms oriented_overlap_exists
#print axioms exactContacts_overlapPattern
end FullTurnCertificate
