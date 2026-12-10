import StageH2Target
import Prefix12ActualTransitionFast
import RowInstance01
import RowInstance02

/-! Janus round9's first three actual-graph rows, staged without later row data.
The canonical matching is derived from the original graph hypotheses. -/
namespace StageH2
open SimpleGraph Function OddContact
open ThetaFiveMissing.RowTargets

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

theorem first_three_closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (h3 : ClosedList G (targets.drop 3)) :
    NoTargetCopy G target0 ∧ NoTargetCopy G target1 ∧ NoTargetCopy G target2 := by
  have c2 : NoTargetCopy G target2 :=
    close_from_next_suffix target2 (targets.drop 3)
      (ThetaFiveMissing.RowInstance02.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive) h3
  have h2 : ClosedList G (targets.drop 2) := by
    change ClosedList G (target2 :: targets.drop 3)
    exact closedList_cons c2 h3
  have c1 : NoTargetCopy G target1 :=
    close_from_next_suffix target1 (targets.drop 2)
      (ThetaFiveMissing.RowInstance01.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive) h2
  have h1 : ClosedList G (targets.drop 1) := by
    change ClosedList G (target1 :: targets.drop 2)
    exact closedList_cons c1 h2
  have c0 : NoTargetCopy G target0 :=
    close_from_next_suffix target0 (targets.drop 1)
      (OddContact.Prefix12ActualFast.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive) h1
  exact ⟨c0,c1,c2⟩

def pair (t : NextTarget) : ℕ × List (ℕ × ℕ) := (t.vertexCount,t.edges)

theorem raw_h2 : RawH2 := by
  intro V G _ _ hdeg hvt hbip h4 h6 h8 h10 h16 htriple hmissing h32 hlate
  have ctx := context_of_counterexample G hdeg hvt hbip h4 h6 h8 h10 h16 h32 htriple hmissing
  have h3 : ClosedList G (targets.drop 3) := by
    intro target ht
    have hm : pair target ∈ (targets.map pair).drop 3 := by
      change pair target ∈ (targets.drop 3).map pair
      exact List.mem_map.mpr ⟨target,ht,rfl⟩
    exact hlate (pair target) hm
  obtain ⟨c0,c1,c2⟩ := first_three_closed ctx h3
  change ∀ model ∈ [pair target0,pair target1,pair target2],
    ¬Nonempty ((SimpleGraph.fromRel (fun u v : Fin model.1 => (u.val,v.val) ∈ model.2)).Copy G)
  intro model hm
  simp only [List.mem_cons,List.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact c0
  · exact c1
  · exact c2

#print axioms context_of_counterexample
#print axioms first_three_closed
#print axioms raw_h2
end StageH2
