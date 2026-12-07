import InitialThetaTwoPatch

open SimpleGraph FullTurnCertificate
open Fin.NatCast

/-! The expected premise and conclusion are written independently of the
CleanTheta and FullTurnCoverage abbreviations in the implementation. -/
example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (htheta : ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2) ∧
      (∀ i : Fin 12, i.val≤2 → A i=B i))
    (hcover : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y) :
    ∃ f : initialThetaTwoGraph.Copy G, ∃ C : (cycleGraph 12).Copy G,
      C 0=f 0 ∧ C 1=f 1 ∧ C 2=f 21 ∧ C 11=f 11 :=
  initialThetaTwo_normalized G hdeg hmin htheta hcover

example : initialThetaTwoEdges =
    [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,0),
     (0,1),(1,2),(2,12),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),
     (19,20),(20,0),(1,21)] := by decide

example : ∀ u : Fin 22, initialSwap (initialSwap u)=u := by decide

#print axioms FullTurnCertificate.initialThetaTwo_normalized
