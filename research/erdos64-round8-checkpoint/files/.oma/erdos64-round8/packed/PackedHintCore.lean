import FullTurnEfficientHints
import FullTurnRawCatalog
import GenericHopOracleSound
import GenericHopRanks
import FullTurnLengthPrune
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def packedHop {n : ℕ} (rows : Array ℕ) (u v : Fin n) : Option (Fin n) :=
  let w := ((rows[u.val]?).getD 0).shiftRight (6*v.val) % 64
  if h : w<n then some ⟨w,h⟩ else none
def packedNeighbors {n : ℕ} (word : ℕ) (u : Fin n) : Finset (Fin n) :=
  (List.finRange 3).foldl (fun S j =>
    let v := word.shiftRight (6*(3*u.val+j.val)) % 64
    if h : v<n then insert ⟨v,h⟩ S else S) ∅
def packedRanks {n : ℕ} (rows : Array ℕ) (u v : Fin n) : Option ℕ :=
  let d := ((rows[u.val]?).getD 0).shiftRight (4*v.val) % 16
  if d≤11 then some d else none
end FullTurnCertificate
