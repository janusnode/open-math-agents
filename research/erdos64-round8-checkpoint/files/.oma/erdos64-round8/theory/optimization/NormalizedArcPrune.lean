import NormalizedAssignment
import ArcPruneLiteral
namespace FullTurnCertificate

def normalizedPrune {n : ℕ} (hn : n≤63)
    (lengths : Fin n → Fin n → Option ℕ) (state : PartialState (Fin n)) : Bool :=
  literalArcPrune lengths (state.1,normalizeAssignment hn state.2)

theorem normalizedPrune_eq {n : ℕ} (hn : n≤63)
    (lengths : Fin n → Fin n → Option ℕ) :
    normalizedPrune hn lengths=literalArcPrune lengths := by
  funext state
  simp only [normalizedPrune,normalizeAssignment_eq]

def normalizedDigitsPrune {n : ℕ} (hn : n≤63)
    (lengths : Fin n → Fin n → Option ℕ) (state : PartialState (Fin n)) : Bool :=
  literalArcPrune lengths (state.1,normalizeAssignmentDigits hn state.2)

theorem normalizedDigitsPrune_eq {n : ℕ} (hn : n≤63)
    (lengths : Fin n → Fin n → Option ℕ) :
    normalizedDigitsPrune hn lengths=literalArcPrune lengths := by
  funext state
  simp only [normalizedDigitsPrune,normalizeAssignmentDigits_eq]

#print axioms normalizedPrune_eq
#print axioms normalizedDigitsPrune_eq
end FullTurnCertificate
