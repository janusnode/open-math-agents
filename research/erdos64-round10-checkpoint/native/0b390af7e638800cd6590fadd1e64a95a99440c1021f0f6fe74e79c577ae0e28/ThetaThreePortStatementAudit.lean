import ThetaThreeFreshPorts
import ThetaThreeCore

/-! Check the actual R9 clean-theta3 definition against the new literal
statement. The retained canonical covered-theta3 branch has all these premises.
No K4 assumption or conclusion occurs. -/
namespace ThetaThreeSeed20
open SimpleGraph

theorem seed20_of_named_clean_theta_three {V : Type} {G : SimpleGraph V}
    (hthree : ThetaThreeCore.CleanTheta G 3) : Nonempty (graph.Copy G) :=
  copy_of_clean_theta_three hthree

theorem ports_of_named_clean_theta_three {V : Type} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v=3)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G)
    (h6 : ¬cycleGraph 6 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h10 : ¬cycleGraph 10 ⊑ G) (hthree : ThetaThreeCore.CleanTheta G 3) :
    Nonempty (twoDanglingPortsGraph.Copy G) :=
  dangling_ports_of_clean_theta_three hdeg hbip h4 h6 h8 h10 hthree

#print axioms seed20_of_named_clean_theta_three
#print axioms ports_of_named_clean_theta_three
end ThetaThreeSeed20
