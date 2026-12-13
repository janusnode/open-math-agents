import TurnAll
import TurnCoverage
import DartLift22
import DartMain22
open SimpleGraph
namespace TwentyTwo.Single
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem turns (T : Ports.ArcTrans G) (hd : ∀ x, G.degree x=3) (hg : Girth G)
    (hb : G.IsBipartite) (a : (cycleGraph 22).Copy G) (n : ¬Duo G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases n32 : cycleGraph 32 ⊑ G
  · exact ⟨5,by decide,n32⟩
  by_cases n64 : cycleGraph 64 ⊑ G
  · exact ⟨6,by decide,n64⟩
  by_cases n128 : cycleGraph 128 ⊑ G
  · exact ⟨7,by decide,n128⟩
  obtain ⟨f,h⟩ := tags T hd n
  have C := h.color T hd
  obtain ⟨F,π,R,U,H,s,S,transfer⟩ := C.lift T hd n
  obtain ⟨x,_⟩ := s (a 0)
  exact periodic_power T hd hg hb (goodCopy a) C (transfer
    (Dial.Turn.periodic Dial.Turn.exhaustive Dial.Turn.checked x S hg
      (Scope.odd_free hb) n32 n64 n128))

end TwentyTwo.Single
#print axioms TwentyTwo.Single.turns
