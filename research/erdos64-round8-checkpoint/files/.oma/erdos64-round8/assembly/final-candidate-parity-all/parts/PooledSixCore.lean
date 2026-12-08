import R8ArcPruneLiteralTheory
namespace FullTurnCertificate
def sixWord (pool : List (List ℕ)) (index : ℕ) : Option ℕ := do
  let block ← pool[index/16]?
  block[index%16]?
def unpackIds : ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ => []
  | count+1,bits,word => word%(2^bits)::unpackIds count bits (word.shiftRight bits)
end FullTurnCertificate
