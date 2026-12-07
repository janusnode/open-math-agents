import FullTurnLengthPrune
import BalancedLiteralLookup

/-! Four-bit scalar lengths keep literal input small. Values12..15 mean
unknown. Every positive output still needs the ordinary verified summary
premise or the checked local hop-rank equations. -/
namespace FullTurnCertificate

def packedLengthOracle {n : ℕ} (rows : LiteralLookup ℕ) (u v : Fin n) : Option ℕ :=
  let d := (rows.get u.val).shiftRight (4*v.val) % 16
  if d≤11 then some d else none

end FullTurnCertificate
