import FirstTurnRow
namespace ThetaThreeFirstTurn
open SimpleGraph OddContact
theorem first_turn_normalization {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v=3)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G)
    (h6 : ¬cycleGraph 6 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h10 : ¬cycleGraph 10 ⊑ G) (h16 : ¬cycleGraph 16 ⊑ G)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y)
    (h5 : ¬CleanThetaData G 5) (hthree : CleanThetaData G 3) :
    cycleGraph 32 ⊑ G ∨ ∃ (index : ℕ) (target : NextTarget),
      Targets.targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  classical
  by_cases h32 : cycleGraph 32 ⊑ G
  · exact Or.inl h32
  · obtain ⟨f⟩ := source_copy_of_clean hdeg hbip h4 h6 h8 h10 hthree
    have avoid : AvoidsBadWitnesses G := {
      degree := fun v => (hdeg v).le
      girth := ThetaThreeSeed20.girth_twelve_of_forbidden hbip h4 h6 h8 h10
      bipartite := hbip
      no16 := h16
      no32 := h32
    }
    exact Or.inr (row.next_copy avoid h5 hturn f)
#print axioms first_turn_normalization
end ThetaThreeFirstTurn
