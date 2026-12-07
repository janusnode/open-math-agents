import FullTurnContactIntervals

/-! A requested covered turn in an arbitrary ambient graph produces an exact
finite extension and simultaneous finite patterns for every old C12. -/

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

/-- A complete universal-to-finite extension step.  The family may include
all mixed C12s discovered inside the old patch.  Every one of its contacts
is represented simultaneously; vertices on no such contact remain old if
they belong anywhere to the old patch. -/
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

#print axioms extend_at_turn
end FullTurnCertificate
