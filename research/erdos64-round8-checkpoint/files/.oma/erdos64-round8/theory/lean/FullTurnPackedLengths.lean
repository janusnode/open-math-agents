import FullTurnLengthPrune
import BalancedLiteralLookup
namespace FullTurnCertificate
def packedLengthOracle {n : ℕ} (rows : LiteralLookup ℕ) (u v : Fin n) : Option ℕ :=
  let d := (rows.get u.val).shiftRight (4*v.val) % 16
  if d≤11 then some d else none
end FullTurnCertificate
