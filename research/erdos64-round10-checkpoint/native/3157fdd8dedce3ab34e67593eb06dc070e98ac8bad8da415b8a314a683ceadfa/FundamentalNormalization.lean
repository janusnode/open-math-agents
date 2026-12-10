import CodedModels
import CodedH1ThreeGoal
namespace ThetaThreeFirstTurnCoded
open SimpleGraph OddContact
theorem fundamental_normalization {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v=3)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G)
    (h6 : ¬cycleGraph 6 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h10 : ¬cycleGraph 10 ⊑ G) (h16 : ¬cycleGraph 16 ⊑ G)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y)
    (h5 : ¬CleanThetaData G 5) (hthree : CleanThetaData G 3) :
    cycleGraph 32 ⊑ G ∨ ∃ p∈originals, (model p.1 p.2) ⊑ G := by
  rcases coded_normalization hdeg hbip h4 h6 h8 h10 h16 hturn h5 hthree with hc | ⟨p,hp,hcopy⟩
  · exact Or.inl hc
  · have split : p∈originals ∨ p∈mirrors := by
      change p∈(originals++mirrors) at hp
      exact List.mem_append.mp hp
    rcases split with hp | hp
    · exact Or.inr ⟨p,hp,hcopy⟩
    · exact Or.inr (mirror_transport.mpr ⟨p,hp,hcopy⟩)
theorem solution_three : GoalThree := by
  intro V G _ _ hdeg hbip h4 h6 h8 h10 h16 hturn h5 hthree
  exact fundamental_normalization hdeg hbip h4 h6 h8 h10 h16 hturn h5 hthree
#print axioms solution_three
end ThetaThreeFirstTurnCoded
