import FullTurnMetricPrune
import FullTurnPatchData
import FullTurnEnumeration

/-! Compact untrusted old-neighbor and next-hop inputs.  Every use in pruning
requires separate positive-neighbor and OracleValid proofs. -/

namespace FullTurnCertificate
open SimpleGraph

def hintValues (text : String) : Array ℕ :=
  (text.toList.map (fun c => (decodeDigit c).getD 63)).toArray

def hintedHop {n : ℕ} (values : Array ℕ) (u v : Fin n) : Option (Fin n) :=
  let w := (values[u.val*n+v.val]?).getD 63
  if h : w<n then some ⟨w,h⟩ else none

def hintedNeighbors {n : ℕ} (values : Array ℕ) (u : Fin n) : Finset (Fin n) :=
  (List.finRange 3).foldl (fun S j =>
    let v := (values[3*u.val+j.val]?).getD 63
    if h : v<n then insert ⟨v,h⟩ S else S) ∅

def neighborHintsValid {U : Type*} (H : SimpleGraph U) (neighbors : U → Finset U) : Prop :=
  ∀ u v, v∈neighbors u → H.Adj u v

instance {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (neighbors : U → Finset U) : Decidable (neighborHintsValid H neighbors) := by
  unfold neighborHintsValid
  infer_instance

def rawHintNeighbors (p : RawPatchData) : Fin p.target.vertexCount → Finset (Fin p.target.vertexCount) :=
  hintedNeighbors (hintValues p.neighbors)

def rawHintOracle (p : RawPatchData) :
    Fin p.target.vertexCount → Fin p.target.vertexCount → Option (List (Fin p.target.vertexCount)) :=
  hintOracle (hintedHop (hintValues p.nextHop))

def rawPrune (p : RawPatchData) : PartialState (Fin p.target.vertexCount) → Bool :=
  extensionPruneBool (rawHintNeighbors p) (rawHintOracle p)

end FullTurnCertificate
