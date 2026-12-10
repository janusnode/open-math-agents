import CoveredEvidenceRowClosure
import C3SourceGraph
import C3Row00
import C3Evidence01
import C3Evidence02
import C3Evidence03
import C3Evidence04
import C3Evidence05
import C3Evidence06
import C3Evidence07
import C3Evidence08
import C3Evidence09

/-! Exact finite backward closure for the single false/true 30-vertex model.
All imported finite evidence modules must be checked before this theorem is
available. There are no geometric case assumptions beyond the raw statement. -/
namespace CoveredThetaThree
open SimpleGraph CoveredContact OddContact

theorem no_source {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (avoid : AvoidsBadWitnesses G)
    (h5 : ¬CleanThetaData G 5)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y) :
    ¬(natEdgeGraph 30 C3Targets.edges00) ⊑ G := by
  have s10 : ClosedList G (C3Targets.targets.drop 10) := by
    change ClosedList G []
    exact closedList_nil
  have h09 : ¬(natEdgeGraph 41 C3Targets.edges09) ⊑ G :=
    C3Evidence09.row.close avoid h5 hturn s10
  have s09 : ClosedList G (C3Targets.targets.drop 9) := by
    change ClosedList G (⟨41,C3Targets.edges09⟩::C3Targets.targets.drop 10)
    exact closedList_cons h09 s10
  have h08 : ¬(natEdgeGraph 42 C3Targets.edges08) ⊑ G :=
    C3Evidence08.row.close avoid h5 hturn s09
  have s08 : ClosedList G (C3Targets.targets.drop 8) := by
    change ClosedList G (⟨42,C3Targets.edges08⟩::C3Targets.targets.drop 9)
    exact closedList_cons h08 s09
  have h07 : ¬(natEdgeGraph 40 C3Targets.edges07) ⊑ G :=
    C3Evidence07.row.close avoid h5 hturn s08
  have s07 : ClosedList G (C3Targets.targets.drop 7) := by
    change ClosedList G (⟨40,C3Targets.edges07⟩::C3Targets.targets.drop 8)
    exact closedList_cons h07 s08
  have h06 : ¬(natEdgeGraph 42 C3Targets.edges06) ⊑ G :=
    C3Evidence06.row.close avoid h5 hturn s07
  have s06 : ClosedList G (C3Targets.targets.drop 6) := by
    change ClosedList G (⟨42,C3Targets.edges06⟩::C3Targets.targets.drop 7)
    exact closedList_cons h06 s07
  have h05 : ¬(natEdgeGraph 43 C3Targets.edges05) ⊑ G :=
    C3Evidence05.row.close avoid h5 hturn s06
  have s05 : ClosedList G (C3Targets.targets.drop 5) := by
    change ClosedList G (⟨43,C3Targets.edges05⟩::C3Targets.targets.drop 6)
    exact closedList_cons h05 s06
  have h04 : ¬(natEdgeGraph 35 C3Targets.edges04) ⊑ G :=
    C3Evidence04.row.close avoid h5 hturn s05
  have s04 : ClosedList G (C3Targets.targets.drop 4) := by
    change ClosedList G (⟨35,C3Targets.edges04⟩::C3Targets.targets.drop 5)
    exact closedList_cons h04 s05
  have h03 : ¬(natEdgeGraph 36 C3Targets.edges03) ⊑ G :=
    C3Evidence03.row.close avoid h5 hturn s04
  have s03 : ClosedList G (C3Targets.targets.drop 3) := by
    change ClosedList G (⟨36,C3Targets.edges03⟩::C3Targets.targets.drop 4)
    exact closedList_cons h03 s04
  have h02 : ¬(natEdgeGraph 35 C3Targets.edges02) ⊑ G :=
    C3Evidence02.row.close avoid h5 hturn s03
  have s02 : ClosedList G (C3Targets.targets.drop 2) := by
    change ClosedList G (⟨35,C3Targets.edges02⟩::C3Targets.targets.drop 3)
    exact closedList_cons h02 s03
  have h01 : ¬(natEdgeGraph 38 C3Targets.edges01) ⊑ G :=
    C3Evidence01.row.close avoid h5 hturn s02
  have s01 : ClosedList G (C3Targets.targets.drop 1) := by
    change ClosedList G (⟨38,C3Targets.edges01⟩::C3Targets.targets.drop 2)
    exact closedList_cons h01 s02
  exact C3Row00.row.close avoid h5 hturn s01

/-- The explicit 30-vertex graph forces C32 under the exact geometric hypotheses
used by the finite proof; no vertex transitivity or matching is required. -/
theorem source_forces_C32 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hgirth : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hbip : G.IsBipartite) (h16 : ¬cycleGraph 16 ⊑ G)
    (h5 : ¬CleanThetaData G 5)
    (hturn : ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ E : (cycleGraph 12).Copy G, E 0=x ∧ E 1=v ∧ E 2=y)
    (f : (natEdgeGraph 30 C3Targets.edges00).Copy G) : cycleGraph 32 ⊑ G := by
  classical
  by_contra h32
  have avoid : AvoidsBadWitnesses G := {
    degree := hdeg
    girth := hgirth
    bipartite := hbip
    no16 := h16
    no32 := h32
  }
  exact no_source avoid h5 hturn ⟨f⟩

theorem retained_false_true_forces_C32 {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ThetaThreeCore.GoodG G)
    (h5 : ¬ThetaThreeCore.CleanTheta G 5)
    (hturn : ThetaThreeCore.FullTurns G)
    (f : (ThetaThreeCore.k4NextGraph false true).Copy G) : cycleGraph 32 ⊑ G := by
  classical
  by_contra h32
  have avoid : AvoidsBadWitnesses G := {
    degree := fun v => (hG.hdeg v).le
    girth := fun v q hq => hG.girth12 q hq
    bipartite := hG.hbip
    no16 := hG.h16
    no32 := h32
  }
  exact no_source avoid h5 hturn ⟨sourceCopy f⟩

#print axioms source_forces_C32
#print axioms no_source
#print axioms retained_false_true_forces_C32
end CoveredThetaThree
