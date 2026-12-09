import K4FourTransition
/-!
Complete faithful one-step theorem from an actual saturated22-vertex theta3
K4 copy to C32 or one of four explicit30/31-vertex graph copies. The four
resulting models are not claimed excluded. No theta3 absence is assumed.
-/
namespace ThetaThreeCore
open SimpleGraph Function Fin.NatCast

lemma GoodG.neighbor_in_triple {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : GoodG G) (u a b c w : V)
    (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c) (hw : G.Adj u w)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : w=a ∨ w=b ∨ w=c := by
  by_cases hwa : w=a
  · exact Or.inl hwa
  by_cases hwb : w=b
  · exact Or.inr (Or.inl hwb)
  by_cases hwc : w=c
  · exact Or.inr (Or.inr hwc)
  exact False.elim (hG.no_four_distinct_nbrs ha hb hc hw hab hac (fun h => hwa h.symm) hbc (fun h => hwb h.symm) (fun h => hwc h.symm))

/-- Actual-graph transition, with all four explicit next-model alternatives.
It makes no induced-copy or fresh-neighbor assumption and excludes no theta3. -/
theorem k4_covered_four_transition {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : GoodG G) (h5 : ¬ CleanTheta G 5)
    (hturn : FullTurns G) (f : k4Graph.Copy G) :
    cycleGraph 32 ⊑ G ∨ ∃ branch hit : Bool,
      Nonempty ((k4NextGraph branch hit).Copy G) := by
  obtain ⟨F,E,_,h0,h1,h2⟩ := k4_extend_cycle hG hturn f
  have hAdj : G.Adj (F 0) (E 11) := by
    rw [←h0]
    exact cycle12_adj_pred E 0
  have hcases : E 11 = F 1 ∨ E 11 = F 11 ∨ E 11 = F 19 :=
    hG.neighbor_in_triple (F 0) (F 1) (F 11) (F 19) (E 11)
      (F.toHom.map_rel' (by decide)) (F.toHom.map_rel' (by decide))
      (F.toHom.map_rel' (by decide)) hAdj
      (fun h => (by decide : (1 : Fin 23) ≠ 11) (F.injective h))
      (fun h => (by decide : (1 : Fin 23) ≠ 19) (F.injective h))
      (fun h => (by decide : (11 : Fin 23) ≠ 19) (F.injective h))
  rcases hcases with h | h | h
  · have hh : (11 : Fin 12) = 1 := E.injective (h.trans h1.symm)
    exact False.elim ((by decide : (11 : Fin 12) ≠ 1) hh)
  · let K := reparam E 11 false
    have hK0 : K 0 = F 11 := by change E 11 = F 11; exact h
    have hK1 : K 1 = F 0 := by change E 0 = F 0; exact h0
    have hK2 : K 2 = F 1 := by change E 1 = F 1; exact h1
    have hK3 : K 3 = F 22 := by change E 2 = F 22; exact h2
    rcases k4_branch11_transition hG h5 F K hK0 hK1 hK2 hK3 with hs | ⟨hit,hcopy⟩
    · exact Or.inl hs
    · exact Or.inr ⟨false,hit,hcopy⟩
  · let K := reparam E 11 false
    have hK0 : K 0 = F 19 := by change E 11 = F 19; exact h
    have hK1 : K 1 = F 0 := by change E 0 = F 0; exact h0
    have hK2 : K 2 = F 1 := by change E 1 = F 1; exact h1
    have hK3 : K 3 = F 22 := by change E 2 = F 22; exact h2
    rcases k4_branch19_transition hG h5 F K hK0 hK1 hK2 hK3 with hs | ⟨hit,hcopy⟩
    · exact Or.inl hs
    · exact Or.inr ⟨true,hit,hcopy⟩

#print axioms k4_covered_four_transition
end ThetaThreeCore
