import OddFilteredEnumeration
import OddNecessaryPrunes
import OddShortLengthPrune
/-! The exact three separately necessary state filters used by the concrete
face-pattern streams. Positive paths need not be shortest. -/
namespace OddContact
open SimpleGraph Function

def allNecessaryPrune {U : Type*} [DecidableEq U]
    (neighbors : U → Finset U) (anchor : U) (lengths : U → U → Option ℕ)
    (state : PartialState U) : Bool :=
  degreePruneBool neighbors state.2 && parityPrune anchor lengths state &&
    shortLengthPrune lengths state

theorem allNecessaryPrune_sound {U V : Type*} [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3) (hbip : G.IsBipartite)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (neighbors : U → Finset U) (hneighbors : ∀ u v, v∈neighbors u → H.Adj u v)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (anchor : U) (f : H.Copy G) (E : (cycleGraph 12).Copy G) (h1 : E 1=f anchor)
    {contact : Fin 12 → Option U} (hc : ExactContacts f E contact)
    (S : Finset U) (m : Fin 12 → Option U) (hm : Fits contact S m) :
    allNecessaryPrune neighbors anchor lengths (S,m)=true := by
  simp only [allNecessaryPrune,Bool.and_eq_true]
  exact ⟨⟨degreePruneBool_sound hdeg neighbors hneighbors f E hc hm,
    parityPrune_sound hbip oracle ho lengths hl anchor f E h1 hc S m hm⟩,
    shortLengthPrune_sound hmin oracle ho lengths hl f E hc S m hm⟩

#print axioms allNecessaryPrune_sound
end OddContact
