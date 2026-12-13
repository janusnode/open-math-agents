import G22Fixed
open SimpleGraph Function
open Fin.NatCast

/- Adapted from the matching-action lemmas for girth fourteen. -/
namespace TwentyTwo.Ports
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- The three local actions, by their orbit sizes on the neighbors. -/
theorem cases (hd : ∀ x, G.degree x=3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x=y) (hg : Girth G) (x0 : V) :
    Labelled G ∨ (∃ M, Action G M) ∨ ArcTrans G := by
  by_cases hf : Fixed G
  · exact .inl (labelled hd ht x0 hf)
  right
  unfold Fixed at hf
  push Not at hf
  obtain ⟨x,u,adj,f,fx,fu⟩ := hf
  have adj' : G.Adj x (f u) := by rwa [← fx,f.map_rel_iff]
  obtain ⟨m,am,um,vm⟩ := fourth hd adj adj' fu.symm
  choose g eg using ht x
  let M := fun y => g y m
  let R := fun y v => ∃ h : G ≃g G, h x=y ∧ h u=v
  have alt (y v) (a : G.Adj y v) : R y v ∨ M y=v := by
    have z : G.Adj x ((g y).symm v) := by rw [← (g y).map_rel_iff];simpa [eg]
    rcases three hd adj adj' am z fu.symm um vm with e|e|e
    · exact .inl ⟨g y,eg y,by rw [← e];simp⟩
    · exact .inl ⟨f.trans (g y), by simp [fx,eg],by
        change g y (f u) = v
        rw [← e];simp⟩
    · exact .inr (by unfold M;rw [← e];simp)
  have act (y v) (r : R y v) (h : G ≃g G) : R (h y) (h v) := by
    obtain ⟨j,rfl,rfl⟩ := r
    exact ⟨j.trans h,rfl,rfl⟩
  have compose (y v z w) (r : R y v) (t : R z w) : ∃ h : G ≃g G, h y=z ∧ h v=w := by
    obtain ⟨i,rfl,rfl⟩ := r
    obtain ⟨j,rfl,rfl⟩ := t
    exact ⟨i.symm.trans j,by simp,by simp⟩
  by_cases rm : R x m
  · right
    have total (y v) (a : G.Adj y v) : R y v := by
      rcases alt y v a with h|rfl
      · exact h
      · have h := act _ _ rm (g y)
        rwa [eg] at h
    exact fun y v z w a b => compose _ _ _ _ (total _ _ a) (total _ _ b)
  left
  have ma (y : V) : G.Adj y (M y) := by
    have e := (g y).map_rel_iff.mpr am
    rwa [eg] at e
  have no (y : V) : ¬ R y (M y) := by
    intro h
    apply rm
    have e := act _ _ h (g y).symm
    have z : (g y).symm y=x := by apply (g y).injective;simp [eg]
    simpa [M,z] using e
  have eq (h : G ≃g G) (y : V) : M (h y)=h (M y) := by
    apply (alt _ _ (h.map_rel_iff.mpr (ma y))).resolve_left
    intro q
    exact no y (by simpa using act _ _ q h.symm)
  have many (y v z w) (a : G.Adj y v) (hn : v ≠ M y) (b : G.Adj z w) (kn : w ≠ M z) :
      ∃ h : G ≃g G, h y=z ∧ h v=w :=
    compose _ _ _ _ ((alt _ _ a).resolve_right hn.symm) ((alt _ _ b).resolve_right kn.symm)
  have surj : Surjective M := by
    intro y
    obtain ⟨h,he⟩ := ht (M x) y
    exact ⟨h x,(eq h x).trans he⟩
  have inj : Injective M := Finite.injective_iff_surjective.mpr surj
  refine ⟨M,hd,hg,ma,?_,eq,many⟩
  intro y
  by_contra h
  obtain ⟨w,hw,nw,yw⟩ := fourth hd (ma (M y)) (ma y).symm h
  obtain ⟨g,gm,gy⟩ := many _ _ _ _ (ma y).symm (Ne.symm h) hw nw.symm
  exact yw (inj (by rw [← gy,eq,gm]))

end TwentyTwo.Ports
