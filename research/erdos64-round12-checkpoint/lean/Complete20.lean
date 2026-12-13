import Case20
import ArcFrame20
import DialEnd
/-!
# Erdős 64 at girth twenty
By @janusnode. The conclusion is the existence of an ordinary simple cycle
of power-of-two length. No connectivity or order hypothesis is needed.
-/
open SimpleGraph
namespace Twenty

theorem cubic_transitive_twenty :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x, G.degree x=3) → (∀ x y, ∃ g : G ≃g G, g x=y) →
    (∀ m : ℕ, 3 ≤ m → m < 20 → ¬cycleGraph m ⊑ G) →
    (∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G) →
    cycleGraph 20 ⊑ G → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  rintro V G _ _ hd ht hg odd ⟨C⟩
  by_contra deny
  have no : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G :=
    fun k e h => deny ⟨k,e,h⟩
  have a : Arc G := remaining_arc hd ht hg odd C no
  have ex : ∃ c, Good G c := ⟨C,goodCopy C⟩
  obtain ⟨F,d,π,R,T,H,s,sur⟩ := arc_frame hd hg odd a ex (no 5 (by decide)) (no 6 (by decide))
  rcases Dial.arc_end hd hg odd ex s sur with h|h|h
  · exact no 5 (by decide) h
  · exact no 6 (by decide) h
  · exact no 7 (by decide) h

end Twenty
#print axioms Twenty.cubic_transitive_twenty
