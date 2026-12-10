import OddNecessaryPrunes
/-! Positive paths encoded by next-hop rows. Each row packs one six-bit
natural label per target position. No decoder output is trusted: callers prove
positive path validity and its exact length, or check local potential facts. -/
namespace OddContact

def packedCell {n : ℕ} (codes : Fin n → ℕ) (u v : Fin n) : ℕ :=
  (codes u / 64^v.val)%64

def packedHop {n : ℕ} (hn : 0<n) (codes : Fin n → ℕ) (u v : Fin n) : Option (Fin n) :=
  some ⟨packedCell codes u v % n,Nat.mod_lt _ hn⟩

def packedTraceOracle {n : ℕ} (hn : 0<n) (codes : Fin n → ℕ)
    (u v : Fin n) : Option (List (Fin n)) :=
  traceOldPath (packedHop hn codes) v n u

end OddContact
