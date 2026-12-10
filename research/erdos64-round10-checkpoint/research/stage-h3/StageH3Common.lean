import OddActualRow

/-! Lightweight counterexample context and actual-copy closure, copied from checked Janus round9. -/
namespace StageH3
open SimpleGraph Function OddContact

structure Context {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  avoid : AvoidsBadWitnesses G
  matching : ThetaThreeMatching.HasMate G
  degree : ∀ v, G.degree v = 3
  transitive : ∀ x y, ∃ g : G ≃g G, g x = y
  missing : ¬∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
    ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w

def NoTargetCopy {V : Type*} (G : SimpleGraph V) (t : NextTarget) : Prop :=
  ¬Nonempty ((OddContact.natEdgeGraph t.vertexCount t.edges).Copy G)

def ClosedList {V : Type*} (G : SimpleGraph V) (L : List NextTarget) : Prop :=
  ∀ target ∈ L, NoTargetCopy G target

theorem closedList_cons {V : Type*} {G : SimpleGraph V} {t : NextTarget} {L : List NextTarget}
    (ht : NoTargetCopy G t) (hL : ClosedList G L) : ClosedList G (t::L) := by
  intro target hm
  rcases List.mem_cons.mp hm with he | he
  · subst target
    exact ht
  · exact hL target he

theorem close_from_next_suffix {V : Type*} {G : SimpleGraph V}
    (source : NextTarget) (L : List NextTarget)
    (next : ∀ _f : (OddContact.natEdgeGraph source.vertexCount source.edges).Copy G,
      ∃ (index : ℕ) (target : NextTarget), L[index]? = some target ∧
        (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G)
    (closed : ClosedList G L) : NoTargetCopy G source := by
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := next f
  exact closed target (List.mem_of_getElem? ht) hcopy

theorem context_of_counterexample {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hbip : G.IsBipartite)
    (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (h16 : ¬cycleGraph 16 ⊑ G) (h32 : ¬cycleGraph 32 ⊑ G)
    (htriple : ∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e)
    (hmissing : ¬∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ c : (cycleGraph 12).Copy G, c 0 = u ∧ c 1 = v ∧ c 2 = w) : Context G := by
  have hmin := ThetaTripleMissing.cycle_length_ge_twelve hbip h4 h6 h8 h10
  have htheta : DodecagonTheta.CleanTheta G 5 := by
    rcases ThetaTripleMissing.triple_missing_data G hdeg hvt hbip h4 h6 h8 h10
        htriple hmissing with h | h
    · exact h
    · exact False.elim (h32 h)
  exact {
    avoid := {
      degree := fun v => (hdeg v).le
      girth := hmin
      bipartite := hbip
      no16 := h16
      no32 := h32 }
    matching := ThetaFiveMissingMatching.hasMate_of_theta_five_missing
      G hdeg hvt hmin hmissing htheta
    degree := hdeg
    transitive := hvt
    missing := hmissing }


#print axioms context_of_counterexample
end StageH3
