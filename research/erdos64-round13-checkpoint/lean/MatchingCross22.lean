import ZigBase

/-! The crossing condition follows from a transitive action on the
oriented nonmatching edges, even when the two ends of a matching edge
cannot be moved independently. -/
open SimpleGraph Function
namespace TwentyTwo.Ports
variable {V : Type} {G : SimpleGraph V} {M : V → V} [Fintype V] [DecidableRel G.Adj]

theorem Action.cross (S : Action G M) : Zig.Crosses G M := by
  intro a h e
  have lef : G.Adj (a 0) (a 21) := (h.step 21).symm
  have rig : G.Adj (a 1) (a 2) := h.step 1
  have ne : a 21 ≠ M (a 0) := by rw [← e]; exact h.inj.ne (by decide)
  have nr : a 2 ≠ M (a 1) := by rw [e,S.inv];exact h.inj.ne (by decide)
  obtain ⟨u,hu,un,up⟩ := fourth S.hd (S.ma _) lef ne.symm
  obtain ⟨v,hv,vn,vp⟩ := fourth S.hd (S.ma _) rig nr.symm
  obtain ⟨f,f0,f9⟩ := S.nt _ _ _ _ lef ne hu un.symm
  have f1 : f (a 1) = a 1 := by rw [e,← S.equiv,f0]
  by_cases n : a 2 = f (a 2)
  · obtain ⟨g,g1,g2⟩ := S.nt _ _ _ _ rig nr hv vn.symm
    have g0 : g (a 0) = a 0 := by
      have e' : a 0=M (a 1) := by rw [e,S.inv]
      rw [e',← S.equiv,g1]
    by_cases m : a 21 = g (a 21)
    · exact ⟨g ∘ (f ∘ a),(h.map f).map g,by simp [f0,g0],by simp [f1,g1],
        fun z => up (g.injective (m.symm.trans z) |>.trans f9),by simp [← n,g2,vp]⟩
    exact ⟨g ∘ a,h.map g,g0,g1,m,fun z => vp (z.trans g2)⟩
  exact ⟨f ∘ a,h.map f,f0,f1,fun z => up (z.trans f9),n⟩
end TwentyTwo.Ports
