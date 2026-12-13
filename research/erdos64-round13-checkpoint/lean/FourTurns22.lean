import Paired22
/-! With three self-inverse labels the same crossing conclusion holds
if one shortest cycle already displays both choices on both sides
of a matching edge, in every combination. -/
open SimpleGraph Function
open Fin.NatCast
namespace TwentyTwo.Labels
variable {V : Type} {G : SimpleGraph V} {f : Letter → V → V} {a : Ring V} {l : Line}

def FourTurns (l : Line) := ∀ u v : Letter, u ≠ 0 → v ≠ 0 →
  ∃ i : Index, l (i-1) = u ∧ l i = 0 ∧ l (i+1) = v

instance (l : Line) : Decidable (FourTurns l) := by unfold FourTurns; infer_instance

lemma Face.crossTurns (A : Face G false f a l) (turns : FourTurns l) : Zig.Crosses G (f 0) := by
  intro c g e
  have diff (x y : V) : ∃ u : Letter, u ≠ 0 ∧ y ≠ f u x := by
    by_cases h : y=f 1 x
    · exact ⟨2,by decide,by rw [h]; exact (A.U.inj x).ne (by decide)⟩
    exact ⟨1,by decide,h⟩
  obtain ⟨u,hu,nu⟩ := diff (c 0) (c 21)
  obtain ⟨v,hv,nv⟩ := diff (c 1) (c 2)
  obtain ⟨i,ui,zi,vi⟩ := turns u v hu hv
  obtain ⟨h,h0,comm⟩ := A.U.trans (a i) (c 0)
  have h1 : h (a (i+1))=c 1 := by rw [← A.step,zi,comm,h0,e]
  refine ⟨h ∘ atIndex a i,(A.good.atIndex i).map h,by simp [atIndex,h0],
    by simpa [atIndex,add_comm] using h1,?_,?_⟩
  · have t := A.U.inv (l (i-1)) (a (i-1))
    rw [A.step,sub_add_cancel,ui] at t
    change f u (a i)=a (i-1) at t
    change c 21 ≠ h (a (21+i))
    rw [show 21+i=i-1 from (by decide : ∀ i : Index, 21+i=i-1) i,← t,comm,h0]
    exact nu
  · change c 2 ≠ h (a (2+i))
    rw [show 2+i=i+1+1 from (by decide : ∀ i : Index, 2+i=i+1+1) i,← A.step (i+1),vi,comm,h1]
    exact nv

theorem Face.four [Fintype V] [DecidableRel G.Adj] (A : Face G false f a l)
    (turns : FourTurns l) (_hd : ∀ x, G.degree x=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) (alt : Zig.Alternates G (f 0)) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G :=
  Zig.alternating hg (A.U.inv 0) (A.crossTurns turns) alt odd A.good
end TwentyTwo.Labels
#print axioms TwentyTwo.Labels.Face.four
