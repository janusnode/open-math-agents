import ThetaThreeFreshPorts
import OldOrFresh
namespace ThetaThreeFirstTurn
open SimpleGraph
def sourceEdges : List (ℕ × ℕ) := ThetaThreeSeed20.edges++[(1,20)]
abbrev sourceGraph := OddContact.natEdgeGraph 21 sourceEdges
theorem source_copy_of_clean {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v=3)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G)
    (h6 : ¬cycleGraph 6 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h10 : ¬cycleGraph 10 ⊑ G)
    (hthree : OddContact.CleanThetaData G 3) : Nonempty (sourceGraph.Copy G) := by
  obtain ⟨f⟩ := ThetaThreeSeed20.copy_of_clean_theta_three hthree
  obtain ⟨w,hadj,hout⟩ := ThetaThreeSeed20.fresh_at_one hdeg
    (ThetaThreeSeed20.girth_twelve_of_forbidden hbip h4 h6 h8 h10) f
  have bounds : ∀ e∈ThetaThreeSeed20.edges, e.1<20 ∧ e.2<20 := by decide
  exact ⟨OldOrFresh.freshStarCopy ThetaThreeSeed20.edges bounds f 1 w hadj hout⟩
#print axioms source_copy_of_clean
end ThetaThreeFirstTurn
