import DialSeed
import DialTree
/-!
# The graph consequence of excluding all minimal frame words
-/
open SimpleGraph
namespace Twenty.Dial

theorem conclusion {V F : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {d : Mode} {π : F → V} {R T : Op F} {H : Phase → Op F}
    (hd : ∀ t, G.degree t=3) (hg : Girth G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (ex : ∃ c, Good G c) (S : Frame G d π R T H) (onto : Function.Surjective π)
    (good : Solved d) : cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G ∨ cycleGraph 128 ⊑ G := by
  by_contra hn
  obtain ⟨c,hc⟩ := ex
  obtain ⟨w,n,h,e⟩ := S.seed hd onto hc
  obtain ⟨x,_⟩ := onto (c 0)
  exact good w n h ⟨V,F,G,π,R,T,H,x,S,hg,odd,fun z => hn (.inl z),
    fun z => hn (.inr (.inl z)),fun z => hn (.inr (.inr z)),e⟩

end Twenty.Dial
#print axioms Twenty.Dial.conclusion
