import R8ArcPruneLiteralTheory
namespace FullTurnCertificate
def packedRanks {n : ℕ} (rows : Array ℕ) (u v : Fin n) : Option ℕ :=
  let d := ((rows[u.val]?).getD 0).shiftRight (4*v.val) % 16
  if d≤11 then some d else none
end FullTurnCertificate
